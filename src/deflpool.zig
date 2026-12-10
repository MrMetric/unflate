//! Threads lent to work that can use more than one, and the two blocking
//! primitives that work needs.
//!
//! A caller with threads to spare (the CLI, once a worker has no file left)
//! lends them to the `Pool`; an owner with divisible work (the block searches
//! of one stream) offers a `Pool.Work` and wakes it while it has units to
//! hand out. Pool threads take units from any woken work, rotating among them.
//! `each` is such an owner for a loop whose iterations are independent (the
//! entries of a ZIP).
//!
//! Threads are created only when woken work finds no idle thread, never in
//! advance: every thread of this program carries about 0.95 MB of resident
//! thread-local storage, so a pool that is never needed must cost nothing.
//!
//! `std.Thread.Mutex` and `Condition` are not available without an `std.Io`
//! instance, which this program does not create; the primitives here call the
//! Linux futex directly. Other systems get a yield loop so the library still
//! builds there; it is not a tuned path.
//!
//! This file imports nothing from the project, so the optimizer can import it
//! without a cycle and its tests run alone: `zig test src/deflpool.zig`.
const std = @import("std");
const builtin = @import("builtin");
const linux = std.os.linux;
const assert = std.debug.assert;
const Atomic = std.atomic.Value;

const is_linux = builtin.os.tag == .linux;

/// Block while `*word == expected`. Returns on a wake, a change, a signal or
/// spuriously; callers re-check.
fn futexWait(word: *const Atomic(u32), expected: u32) void {
	if (is_linux) {
		_ = linux.futex_4arg(&word.raw, .{ .cmd = .WAIT, .private = true }, expected, null);
	} else {
		std.Thread.yield() catch {};
	}
}

fn futexWake(word: *const Atomic(u32), waiters: u32) void {
	if (is_linux) _ = linux.futex_3arg(&word.raw, .{ .cmd = .WAKE, .private = true }, waiters);
}

fn pause(ns: u64) void {
	if (is_linux) {
		const span: linux.timespec = .{ .sec = @intCast(ns / std.time.ns_per_s), .nsec = @intCast(ns % std.time.ns_per_s) };
		_ = linux.nanosleep(&span, null);
	} else {
		std.Thread.yield() catch {};
	}
}

pub const Mutex = struct {
	/// 0 unlocked, 1 locked, 2 locked and possibly waited on. `unlock` makes
	/// the wake syscall only from state 2; a thread that has slept sets 2 when
	/// it takes the lock, since it cannot know whether others still sleep.
	state: Atomic(u32) = .init(0),

	pub fn lock(m: *Mutex) void {
		const seen = m.state.cmpxchgStrong(0, 1, .acquire, .monotonic) orelse return;
		if (seen == 2) futexWait(&m.state, 2);
		while (m.state.swap(2, .acquire) != 0) futexWait(&m.state, 2);
	}

	pub fn unlock(m: *Mutex) void {
		const was = m.state.swap(0, .release);
		assert(was != 0);
		if (was == 2) futexWake(&m.state, 1);
	}
};

/// Waiters sleep on an epoch that `broadcast` advances. There is no `signal`:
/// waking one chosen waiter needs waiter accounting, and every waiter in this
/// file re-checks a predicate under the mutex anyway.
pub const Condition = struct {
	epoch: Atomic(u32) = .init(0),

	/// The caller holds `m`, and re-checks its predicate on return: wakeups
	/// may be spurious.
	pub fn wait(c: *Condition, m: *Mutex) void {
		// Read under the mutex, so a predicate change made after this unlock
		// also advances the epoch past the value the futex compares against.
		const epoch = c.epoch.load(.monotonic);
		m.unlock();
		while (c.epoch.load(.monotonic) == epoch) futexWait(&c.epoch, epoch);
		m.lock();
	}

	pub fn broadcast(c: *Condition) void {
		_ = c.epoch.fetchAdd(1, .monotonic);
		futexWake(&c.epoch, std.math.maxInt(i32));
	}
};

pub const Pool = struct {
	pub const Work = struct {
		/// Do one unit of this work if one can be handed out now. False: there is
		/// none until the owner calls `Pool.wake`. Called by pool threads, several at once.
		run: *const fn (*Work) bool,
		// The rest belongs to the pool and is read and written under its mutex.
		next: ?*Work = null,
		offered: bool = false,
		/// Nothing to hand out: pool threads skip this work until `wake`.
		dry: bool = true,
		/// Advanced by every `wake`. A thread whose `run` found nothing marks
		/// the work dry only if this is unchanged since it entered `run`;
		/// otherwise a unit added and woken while `run` was returning false
		/// would be stranded behind the late mark.
		generation: u32 = 0,
		/// Pool threads inside `run`.
		inside: usize = 0,
	};

	/// Polled by a pool thread before it takes work: true means hold off (the caller is short of memory).
	/// Called without the pool's mutex; it must not call into the pool.
	hold: ?*const fn () bool = null,

	mutex: Mutex = .{},
	/// Idle pool threads wait here for woken work or for `deinit`.
	ready: Condition = .{},
	/// `withdraw` waits here for runs of its work to return.
	left: Condition = .{},
	limit: Atomic(usize),
	threads: std.ArrayList(std.Thread) = .empty,
	/// Pool threads inside some `run`; the others are idle.
	running: usize = 0,
	works: ?*Work = null,
	/// The work last handed out; the next search starts after it.
	cursor: ?*Work = null,
	closing: bool = false,

	const hold_interval_ns = 20 * std.time.ns_per_ms;

	/// `limit`: threads the pool may create. A Pool must not move once work is offered.
	pub fn init(limit: usize) Pool {
		return .{ .limit = .init(limit) };
	}

	/// The pool may create `n` more threads (a caller's own thread has finished its other work).
	pub fn lend(pool: *Pool, n: usize) void {
		pool.mutex.lock();
		defer pool.mutex.unlock();
		pool.limit.store(pool.limit.load(.monotonic) + n, .monotonic);
		if (pool.next() != null) pool.supply();
	}

	/// The number of threads the pool may have. Zero means offering work is pointless for now.
	pub fn capacity(pool: *const Pool) usize {
		return pool.limit.load(.monotonic);
	}

	/// Register `work`. It starts dry (nothing to hand out) until `wake`.
	pub fn offer(pool: *Pool, work: *Work) void {
		pool.mutex.lock();
		defer pool.mutex.unlock();
		assert(!work.offered and work.inside == 0);
		work.* = .{ .run = work.run, .offered = true, .generation = work.generation };
		var link = &pool.works;
		while (link.*) |w| link = &w.next;
		link.* = work;
	}

	/// `work` has a unit to hand out. May be called from inside `work.run`.
	///
	/// One call creates at most one thread, so the pool grows by the units on
	/// offer and not by its limit: an owner wakes again each time a unit is
	/// taken while another is ready (its `run` is the natural place). Work
	/// with a single unit beyond the owner's own then costs a single thread.
	pub fn wake(pool: *Pool, work: *Work) void {
		pool.mutex.lock();
		defer pool.mutex.unlock();
		work.generation +%= 1;
		work.dry = false;
		if (work.offered) pool.supply();
	}

	/// Unregister `work`; return once no pool thread is inside `work.run`.
	/// No `run` starts after this returns. Deadlocks if called from inside
	/// `work.run` itself.
	pub fn withdraw(pool: *Pool, work: *Work) void {
		pool.mutex.lock();
		defer pool.mutex.unlock();
		assert(work.offered);
		var link = &pool.works;
		while (link.* != work) link = &link.*.?.next;
		link.* = work.next;
		if (pool.cursor == work) {
			pool.cursor = if (link == &pool.works) null else @fieldParentPtr("next", link);
		}
		work.next = null;
		work.offered = false;
		while (work.inside != 0) pool.left.wait(&pool.mutex);
	}

	/// Stop and join every thread. No work may be on offer.
	pub fn deinit(pool: *Pool) void {
		pool.mutex.lock();
		assert(pool.works == null);
		pool.closing = true;
		pool.ready.broadcast();
		pool.mutex.unlock();
		for (pool.threads.items) |thread| thread.join();
		pool.threads.deinit(std.heap.page_allocator);
		pool.* = undefined;
	}

	/// The offered work a thread would take next, without taking it.
	fn next(pool: *const Pool) ?*Work {
		const first = pool.works orelse return null;
		const start = if (pool.cursor) |c| c.next orelse first else first;
		var w = start;
		while (true) {
			if (!w.dry) return w;
			w = w.next orelse first;
			if (w == start) return null;
		}
	}

	/// Woken work is waiting: wake the idle threads, or create one if none is
	/// idle. A thread that cannot be created lowers the limit to the threads
	/// that exist.
	fn supply(pool: *Pool) void {
		const count = pool.threads.items.len;
		if (count > pool.running) return pool.ready.broadcast();
		if (count >= pool.limit.load(.monotonic)) return;
		pool.threads.ensureUnusedCapacity(std.heap.page_allocator, 1) catch
			return pool.limit.store(count, .monotonic);
		const thread = std.Thread.spawn(.{}, worker, .{pool}) catch
			return pool.limit.store(count, .monotonic);
		pool.threads.appendAssumeCapacity(thread);
	}

	fn worker(pool: *Pool) void {
		pool.mutex.lock();
		defer pool.mutex.unlock();
		while (!pool.closing) {
			if (pool.next() == null) {
				pool.ready.wait(&pool.mutex);
				continue;
			}
			if (pool.hold) |hold| {
				pool.mutex.unlock();
				const held = hold();
				if (held) pause(hold_interval_ns);
				pool.mutex.lock();
				if (held) continue;
			}
			const work = pool.next() orelse continue;
			pool.cursor = work;
			const generation = work.generation;
			work.inside += 1;
			pool.running += 1;
			pool.mutex.unlock();
			const did = work.run(work);
			pool.mutex.lock();
			pool.running -= 1;
			work.inside -= 1;
			if (!did and work.generation == generation) work.dry = true;
			if (!work.offered and work.inside == 0) pool.left.broadcast();
		}
	}
};

/// Call `body(context, i)` once for every i below `count`, on the calling
/// thread and on any thread `pool` lends; return when all calls have returned.
/// Calls may run concurrently and in any order; `body` cannot fail, so a
/// caller records errors in its own per-index state.
///
/// Without a pool, with fewer than two indices, or while the pool's capacity
/// is zero, this is a plain loop on the calling thread: nothing is offered and
/// no thread is created. Capacity that arrives during the loop (a lend from
/// another thread) is noticed at the next index the caller claims.
pub fn each(pool: ?*Pool, count: usize, context: *anyopaque, body: *const fn (*anyopaque, usize) void) void {
	var job: Each = .{ .pool = pool, .count = count, .context = context, .body = body };
	while (true) {
		const i = job.next.fetchAdd(1, .monotonic);
		if (i >= count) break;
		if (i + 1 < count) {
			if (job.offered) {
				pool.?.wake(&job.work);
			} else if (pool) |p| if (p.capacity() != 0) {
				p.offer(&job.work);
				job.offered = true;
				p.wake(&job.work);
			};
		}
		body(context, i);
	}
	// `job` lives on this stack: no pool thread may still be inside `run`.
	if (job.offered) pool.?.withdraw(&job.work);
}

const Each = struct {
	work: Pool.Work = .{ .run = run },
	pool: ?*Pool,
	count: usize,
	context: *anyopaque,
	body: *const fn (*anyopaque, usize) void,
	/// The next index to claim; claims past `count` find nothing.
	next: Atomic(usize) = .init(0),
	/// Read and written only by the calling thread.
	offered: bool = false,

	/// Claim an index; another one left unclaimed is another unit on offer.
	fn run(work: *Pool.Work) bool {
		const job: *Each = @fieldParentPtr("work", work);
		const i = job.next.fetchAdd(1, .monotonic);
		if (i >= job.count) return false;
		if (i + 1 < job.count) job.pool.?.wake(work);
		job.body(job.context, i);
		return true;
	}
};

// Tests. The threaded ones use Linux clocks and sleeps and skip elsewhere.

const testing = std.testing;

fn now() u64 {
	var t: linux.timespec = undefined;
	assert(linux.errno(linux.clock_gettime(.MONOTONIC, &t)) == .SUCCESS);
	return @as(u64, @intCast(t.sec)) * std.time.ns_per_s + @as(u64, @intCast(t.nsec));
}

/// Panics unless stopped within `seconds`: a deadlock fails loudly instead of
/// hanging the test binary.
const Watchdog = struct {
	armed: Atomic(bool) = .init(true),
	thread: std.Thread = undefined,

	fn start(dog: *Watchdog, name: []const u8, seconds: u64) !void {
		dog.thread = try std.Thread.spawn(.{}, watch, .{ dog, name, now() + seconds * std.time.ns_per_s });
	}

	fn watch(dog: *Watchdog, name: []const u8, deadline: u64) void {
		while (dog.armed.load(.monotonic)) {
			if (now() > deadline) std.debug.panic("watchdog: \"{s}\" made no progress before its deadline", .{name});
			pause(10 * std.time.ns_per_ms);
		}
	}

	fn stop(dog: *Watchdog) void {
		dog.armed.store(false, .monotonic);
		dog.thread.join();
	}
};

fn waitFor(value: *const Atomic(usize), target: usize, seconds: u64) !void {
	const deadline = now() + seconds * std.time.ns_per_s;
	while (value.load(.acquire) < target) {
		if (now() > deadline) return error.Timeout;
		pause(50 * std.time.ns_per_us);
	}
}

/// Test work: `avail` units, each claimed by one `run`.
const Units = struct {
	work: Pool.Work = .{ .run = run },
	avail: Atomic(usize) = .init(0),
	/// `run` calls, whether or not they found a unit.
	calls: Atomic(usize) = .init(0),
	done: Atomic(usize) = .init(0),
	/// Runs in progress.
	active: Atomic(usize) = .init(0),
	/// Indexed by the claimed `avail` value minus one; counts runs of each unit.
	hits: []Atomic(u8) = &.{},
	unit_ns: u64 = 0,
	/// How long a `run` that finds nothing takes to return false.
	empty_ns: u64 = 0,
	/// Set to wake once more for each unit taken while others remain, as an
	/// owner that wants every lent thread does.
	pool: ?*Pool = null,

	fn run(work: *Pool.Work) bool {
		const u: *Units = @fieldParentPtr("work", work);
		_ = u.calls.fetchAdd(1, .monotonic);
		var a = u.avail.load(.monotonic);
		while (true) {
			if (a == 0) {
				if (u.empty_ns != 0) pause(u.empty_ns);
				return false;
			}
			a = u.avail.cmpxchgWeak(a, a - 1, .acquire, .monotonic) orelse break;
		}
		if (u.pool) |pool| if (a > 1) pool.wake(work);
		_ = u.active.fetchAdd(1, .monotonic);
		if (a - 1 < u.hits.len) _ = u.hits[a - 1].fetchAdd(1, .monotonic);
		if (u.unit_ns != 0) pause(u.unit_ns);
		_ = u.active.fetchSub(1, .monotonic);
		_ = u.done.fetchAdd(1, .release);
		return true;
	}
};

/// Test body for `each`: counts the runs of each index and where they ran.
const Indices = struct {
	hits: []Atomic(u8),
	caller: std.Thread.Id,
	/// Calls that ran on a thread other than `caller`.
	elsewhere: Atomic(usize) = .init(0),
	/// Calls that have returned.
	done: Atomic(usize) = .init(0),
	/// How long a call takes on the calling thread and on any other.
	caller_ns: u64 = 0,
	other_ns: u64 = 0,

	fn body(context: *anyopaque, i: usize) void {
		const x: *Indices = @ptrCast(@alignCast(context));
		_ = x.hits[i].fetchAdd(1, .monotonic);
		const here = std.Thread.getCurrentId() == x.caller;
		if (!here) _ = x.elsewhere.fetchAdd(1, .monotonic);
		const ns = if (here) x.caller_ns else x.other_ns;
		if (ns != 0) pause(ns);
		_ = x.done.fetchAdd(1, .release);
	}
};

test "each: every index runs once; no thread without capacity or a second index" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("each", 120);
	defer dog.stop();
	var hits: [1000]Atomic(u8) = undefined;
	for ([_]usize{ 0, 1, 2, 1000 }) |count| {
		for ([_]?usize{ null, 0, 1, 4 }) |limit| {
			for (hits[0..count]) |*h| h.* = .init(0);
			const unit_ns: u64 = if (count > 2) 20 * std.time.ns_per_us else std.time.ns_per_ms;
			var x: Indices = .{ .hits = hits[0..count], .caller = std.Thread.getCurrentId(), .caller_ns = unit_ns, .other_ns = unit_ns };
			var pool: Pool = .init(limit orelse 0);
			each(if (limit == null) null else &pool, count, &x, Indices.body);
			for (hits[0..count]) |h| try testing.expectEqual(@as(u8, 1), h.load(.monotonic));
			try testing.expectEqual(count, x.done.load(.monotonic));
			// One thread per wake at most, and a claim wakes only while another index is unclaimed.
			const threads = pool.threads.items.len;
			try testing.expect(threads <= (limit orelse 0) and threads + 1 <= @max(count, 1));
			if (limit == null or limit == 0 or count < 2) try testing.expectEqual(@as(usize, 0), x.elsewhere.load(.monotonic));
			try testing.expectEqual(@as(?*Pool.Work, null), pool.works);
			pool.deinit();
		}
	}
}

test "each: threads lent during the loop join it" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("each lend", 60);
	defer dog.stop();
	const count = 400;
	var hits: [count]Atomic(u8) = @splat(.init(0));
	var x: Indices = .{ .hits = &hits, .caller = std.Thread.getCurrentId(), .caller_ns = std.time.ns_per_ms, .other_ns = std.time.ns_per_ms };
	var pool: Pool = .init(0);
	const Lender = struct {
		fn lend(p: *Pool, done: *const Atomic(usize)) void {
			waitFor(done, 20, 30) catch return;
			p.lend(2);
		}
	};
	const lender = try std.Thread.spawn(.{}, Lender.lend, .{ &pool, &x.done });
	each(&pool, count, &x, Indices.body);
	lender.join();
	for (hits) |h| try testing.expectEqual(@as(u8, 1), h.load(.monotonic));
	try testing.expectEqual(@as(usize, 2), pool.capacity());
	try testing.expect(x.elsewhere.load(.monotonic) >= 1);
	try testing.expect(pool.threads.items.len >= 1 and pool.threads.items.len <= 2);
	pool.deinit();
}

test "each: returns only after every call has returned" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("each wait", 60);
	defer dog.stop();
	// The caller's calls are short and the pool's long: the caller runs out
	// of indices while pool threads are still inside theirs.
	const count = 16;
	for (0..5) |_| {
		var hits: [count]Atomic(u8) = @splat(.init(0));
		var x: Indices = .{ .hits = &hits, .caller = std.Thread.getCurrentId(), .caller_ns = std.time.ns_per_ms, .other_ns = 40 * std.time.ns_per_ms };
		var pool: Pool = .init(4);
		each(&pool, count, &x, Indices.body);
		try testing.expectEqual(@as(usize, count), x.done.load(.acquire));
		try testing.expect(x.elsewhere.load(.monotonic) >= 1);
		for (hits) |h| try testing.expectEqual(@as(u8, 1), h.load(.monotonic));
		pool.deinit();
	}
}

test "mutex: increments under the lock are exact" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("mutex", 60);
	defer dog.stop();
	const Shared = struct {
		mutex: Mutex = .{},
		total: u64 = 0,
		fn add(s: *@This(), n: usize) void {
			for (0..n) |_| {
				s.mutex.lock();
				s.total += 1;
				s.mutex.unlock();
			}
		}
	};
	var shared: Shared = .{};
	var threads: [8]std.Thread = undefined;
	for (&threads) |*t| t.* = try std.Thread.spawn(.{}, Shared.add, .{ &shared, 200_000 });
	for (threads) |t| t.join();
	try testing.expectEqual(@as(u64, 8 * 200_000), shared.total);
	try testing.expectEqual(@as(u32, 0), shared.mutex.state.load(.monotonic));
}

test "condition: producer/consumer hand-off loses no wakeup" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("condition", 60);
	defer dog.stop();
	const rounds = 50_000;
	const Slot = struct {
		mutex: Mutex = .{},
		changed: Condition = .{},
		value: ?u32 = null,
		wrong: bool = false,
		fn produce(s: *@This()) void {
			for (0..rounds) |i| {
				s.mutex.lock();
				while (s.value != null) s.changed.wait(&s.mutex);
				s.value = @intCast(i);
				s.changed.broadcast();
				s.mutex.unlock();
			}
		}
		fn consume(s: *@This()) void {
			for (0..rounds) |i| {
				s.mutex.lock();
				while (s.value == null) s.changed.wait(&s.mutex);
				if (s.value.? != i) s.wrong = true;
				s.value = null;
				s.changed.broadcast();
				s.mutex.unlock();
			}
		}
	};
	var slot: Slot = .{};
	const producer = try std.Thread.spawn(.{}, Slot.produce, .{&slot});
	const consumer = try std.Thread.spawn(.{}, Slot.consume, .{&slot});
	producer.join();
	consumer.join();
	try testing.expect(!slot.wrong);
	try testing.expectEqual(@as(?u32, null), slot.value);
}

test "pool: every unit runs once; threads follow wakes, up to the limit" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("claims", 60);
	defer dog.stop();
	const n = 200;
	var hits: [n]Atomic(u8) = @splat(.init(0));
	var units: Units = .{ .hits = &hits, .unit_ns = std.time.ns_per_ms };
	units.avail.store(n, .monotonic);
	var pool: Pool = .init(4);
	units.pool = &pool;
	pool.offer(&units.work);
	pool.wake(&units.work);
	try waitFor(&units.done, n, 30);
	pool.withdraw(&units.work);
	try testing.expectEqual(@as(usize, 4), pool.threads.items.len);
	for (hits) |h| try testing.expectEqual(@as(u8, 1), h.load(.monotonic));
	try testing.expectEqual(@as(usize, n), units.done.load(.monotonic));
	// Woken once and never again, the same work stays on the threads it has.
	var single: Units = .{ .unit_ns = std.time.ns_per_ms };
	single.avail.store(50, .monotonic);
	var narrow: Pool = .init(4);
	narrow.offer(&single.work);
	narrow.wake(&single.work);
	try waitFor(&single.done, 50, 30);
	narrow.withdraw(&single.work);
	try testing.expectEqual(@as(usize, 1), narrow.threads.items.len);
	narrow.deinit();
	pool.deinit();
}

test "pool: no thread before woken work, none past the limit until lent" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("laziness", 60);
	defer dog.stop();
	{
		var units: Units = .{};
		units.avail.store(10, .monotonic);
		var pool: Pool = .init(8);
		pool.offer(&units.work);
		pause(20 * std.time.ns_per_ms);
		try testing.expectEqual(@as(usize, 0), pool.threads.items.len);
		pool.withdraw(&units.work);
		pool.deinit();
		try testing.expectEqual(@as(usize, 0), units.calls.load(.monotonic));
	}
	{
		var units: Units = .{};
		units.avail.store(10, .monotonic);
		var pool: Pool = .init(0);
		try testing.expectEqual(@as(usize, 0), pool.capacity());
		pool.offer(&units.work);
		pool.wake(&units.work);
		pause(20 * std.time.ns_per_ms);
		try testing.expectEqual(@as(usize, 0), pool.threads.items.len);
		try testing.expectEqual(@as(usize, 0), units.calls.load(.monotonic));
		pool.lend(2);
		try testing.expectEqual(@as(usize, 2), pool.capacity());
		try waitFor(&units.done, 10, 30);
		pool.withdraw(&units.work);
		try testing.expect(pool.threads.items.len >= 1 and pool.threads.items.len <= 2);
		pool.deinit();
	}
}

test "pool: a unit woken while run is returning false is not stranded" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("lost wake", 120);
	defer dog.stop();
	// One thread makes the race the only way for a unit to be taken: no
	// second thread is created to rescue a stranded one. The slow empty
	// return widens the window between `run` finding nothing and the pool
	// relocking.
	for ([_]usize{ 1, 3 }) |limit| {
		var units: Units = .{ .empty_ns = 200 * std.time.ns_per_us };
		var pool: Pool = .init(limit);
		pool.offer(&units.work);
		for (0..2000) |i| {
			_ = units.avail.fetchAdd(1, .release);
			pool.wake(&units.work);
			waitFor(&units.done, i + 1, 2) catch return error.LostWake;
		}
		pool.withdraw(&units.work);
		pool.deinit();
	}
}

test "pool: withdraw waits for an in-flight run and no run starts after it" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("withdraw", 60);
	defer dog.stop();
	var units: Units = .{ .unit_ns = 50 * std.time.ns_per_ms };
	units.avail.store(100, .monotonic);
	var pool: Pool = .init(2);
	pool.offer(&units.work);
	pool.wake(&units.work);
	while (units.active.load(.monotonic) == 0) pause(100 * std.time.ns_per_us);
	pool.withdraw(&units.work);
	try testing.expectEqual(@as(usize, 0), units.active.load(.monotonic));
	const calls = units.calls.load(.monotonic);
	pause(150 * std.time.ns_per_ms);
	try testing.expectEqual(calls, units.calls.load(.monotonic));
	pool.deinit();
}

var test_held: Atomic(bool) = .init(false);

fn testHold() bool {
	return test_held.load(.monotonic);
}

test "pool: hold stops units from starting and does not delay deinit" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("hold", 60);
	defer dog.stop();
	test_held.store(true, .monotonic);
	defer test_held.store(false, .monotonic);
	var units: Units = .{};
	units.avail.store(50, .monotonic);
	var pool: Pool = .init(2);
	pool.hold = testHold;
	pool.offer(&units.work);
	pool.wake(&units.work);
	pause(100 * std.time.ns_per_ms);
	try testing.expectEqual(@as(usize, 0), units.calls.load(.monotonic));
	test_held.store(false, .monotonic);
	try waitFor(&units.done, 50, 30);
	// Held again with units to hand out: threads sit in the hold loop.
	test_held.store(true, .monotonic);
	pause(50 * std.time.ns_per_ms);
	const calls = units.calls.load(.monotonic);
	units.avail.store(50, .monotonic);
	pool.wake(&units.work);
	pause(100 * std.time.ns_per_ms);
	try testing.expectEqual(calls, units.calls.load(.monotonic));
	pool.withdraw(&units.work);
	const start = now();
	pool.deinit();
	try testing.expect(now() - start < 200 * std.time.ns_per_ms);
}

test "pool: two works on offer both make progress" {
	if (!is_linux) return error.SkipZigTest;
	var dog: Watchdog = .{};
	try dog.start("fairness", 60);
	defer dog.stop();
	// One thread: it alternates only if it rotates; taking the first woken
	// work every time would finish `a` before touching `b`.
	var a: Units = .{};
	var b: Units = .{};
	a.avail.store(100_000, .monotonic);
	b.avail.store(100_000, .monotonic);
	// Both are woken before the thread exists, so neither has a head start.
	var pool: Pool = .init(0);
	pool.offer(&a.work);
	pool.offer(&b.work);
	pool.wake(&a.work);
	pool.wake(&b.work);
	pool.lend(1);
	while (a.done.load(.monotonic) + b.done.load(.monotonic) < 2000) pause(100 * std.time.ns_per_us);
	// The thread keeps running between these loads; strict alternation
	// would keep them within a few units of each other.
	const da = a.done.load(.monotonic);
	const db = b.done.load(.monotonic);
	pool.withdraw(&a.work);
	pool.withdraw(&b.work);
	pool.deinit();
	try testing.expect(da >= 500 and db >= 500);
}

test "pool: withdrawing the work last handed out keeps the rotation" {
	var a: Units = .{};
	var b: Units = .{};
	var c: Units = .{};
	var pool: Pool = .init(0);
	pool.offer(&a.work);
	pool.offer(&b.work);
	pool.offer(&c.work);
	for ([_]*Units{ &a, &b, &c }) |u| pool.wake(&u.work);
	pool.cursor = &b.work;
	pool.withdraw(&b.work);
	try testing.expectEqual(@as(?*Pool.Work, &a.work), pool.cursor);
	try testing.expectEqual(@as(?*Pool.Work, &c.work), pool.next());
	pool.cursor = &a.work;
	pool.withdraw(&a.work);
	try testing.expectEqual(@as(?*Pool.Work, null), pool.cursor);
	try testing.expectEqual(@as(?*Pool.Work, &c.work), pool.next());
	pool.withdraw(&c.work);
	try testing.expectEqual(@as(?*Pool.Work, null), pool.next());
	pool.deinit();
}
