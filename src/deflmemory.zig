//! Process memory budget for the Linux CLI.
//!
//! The kernel rarely refuses an allocation: with overcommit a process that
//! takes too much is killed, along with whatever it had found. So the budget
//! is kept in two ways, neither of which waits for a failure.
//!
//! Before it starts, each block search reserves what it is expected to need
//! (`deflopt.MemoryPressure.reserve`); reservations total at most the budget,
//! except that one search may always run. This bounds the searches running
//! at once, which the sampled signal below cannot: it rises only after memory
//! is taken, and a search cannot be stopped once begun.
//!
//! The process's resident size and the system's available memory are
//! sampled, and `signal.high` is raised while either is past its bound. Block
//! searches stop their extended work on that signal and return their best
//! checked result (`deflopt.Options.memory_pressure`); batch workers wait
//! before opening another file.
//!
//! There is no monitor thread: whoever reads the signal takes the sample when
//! one is due. A thread of its own would cost each run a copy of the
//! optimizer's thread-local memo tables.
const std = @import("std");
const linux = std.os.linux;
const deflopt = @import("deflopt.zig");

pub const Limit = union(enum) {
	/// Half of the memory available when the process starts.
	auto,
	bytes: usize,
	unlimited,
};

/// The smallest budget `auto` selects, so one file can always be worked on.
const min_auto = 64 << 20;
const interval_ns = 20 * std.time.ns_per_ms;

fn readSmall(path: [*:0]const u8, buf: []u8) ?[]const u8 {
	const rc = linux.openat(linux.AT.FDCWD, path, .{ .ACCMODE = .RDONLY, .CLOEXEC = true }, 0);
	if (linux.errno(rc) != .SUCCESS) return null;
	const fd: i32 = @intCast(rc);
	defer _ = linux.close(fd);
	var len: usize = 0;
	while (len < buf.len) {
		const n = linux.read(fd, buf.ptr + len, buf.len - len);
		if (linux.errno(n) != .SUCCESS) return null;
		if (n == 0) break;
		len += n;
	}
	return buf[0..len];
}

fn leadingInt(text: []const u8) ?usize {
	const trimmed = std.mem.trimStart(u8, text, " \t");
	var end: usize = 0;
	while (end < trimmed.len and std.ascii.isDigit(trimmed[end])) end += 1;
	return std.fmt.parseInt(usize, trimmed[0..end], 10) catch null;
}

/// `MemAvailable` of /proc/meminfo, in bytes.
pub fn parseAvailable(meminfo: []const u8) ?usize {
	var lines = std.mem.splitScalar(u8, meminfo, '\n');
	while (lines.next()) |line| {
		const key = "MemAvailable:";
		if (!std.mem.startsWith(u8, line, key)) continue;
		return (leadingInt(line[key.len..]) orelse return null) *| 1024;
	}
	return null;
}

/// The cgroup v2 path of /proc/self/cgroup, or null under v1 and hybrids.
pub fn parseCgroup(text: []const u8) ?[]const u8 {
	var lines = std.mem.splitScalar(u8, text, '\n');
	while (lines.next()) |line| {
		if (std.mem.startsWith(u8, line, "0::/")) return line[3..];
	}
	return null;
}

fn cgroupValue(buf: *[512]u8, group: []const u8, file: []const u8) ?usize {
	const path = std.fmt.bufPrint(buf, "/sys/fs/cgroup{s}/{s}\x00", .{ group, file }) catch return null;
	var content: [64]u8 = undefined;
	return leadingInt(readSmall(@ptrCast(path.ptr), &content) orelse return null);
}

/// Bytes this process's cgroup, or any ancestor, still allows it. A level
/// without a limit reads "max" and does not constrain.
fn cgroupHeadroom() ?usize {
	var text: [1024]u8 = undefined;
	var group = parseCgroup(readSmall("/proc/self/cgroup", &text) orelse return null) orelse return null;
	var headroom: ?usize = null;
	var path: [512]u8 = undefined;
	while (true) {
		if (cgroupValue(&path, group, "memory.max")) |max| {
			const current = cgroupValue(&path, group, "memory.current") orelse 0;
			headroom = @min(headroom orelse max -| current, max -| current);
		}
		if (group.len <= 1) return headroom;
		group = group[0 .. std.mem.lastIndexOfScalar(u8, group, '/') orelse 0];
	}
}

/// Memory the process could take without being killed, as far as the system
/// reports it: what is available machine-wide, capped by cgroup limits.
pub fn available() ?usize {
	var text: [4096]u8 = undefined;
	const system = parseAvailable(readSmall("/proc/meminfo", &text) orelse return null) orelse return null;
	return @min(system, cgroupHeadroom() orelse system);
}

/// Resident bytes of this process.
pub fn resident() ?usize {
	var text: [128]u8 = undefined;
	const statm = readSmall("/proc/self/statm", &text) orelse return null;
	const second = std.mem.indexOfScalar(u8, statm, ' ') orelse return null;
	return (leadingInt(statm[second..]) orelse return null) *| std.heap.pageSize();
}

pub const Governor = struct {
	/// Resident bytes the process is to stay under.
	budget: usize,
	/// Available bytes the system is to keep, whoever is using the rest.
	reserve: usize,
	signal: deflopt.MemoryPressure = .{},
	/// Files being worked on.
	active: std.atomic.Value(usize) = .init(0),
	/// Monotonic nanoseconds before which no new sample is taken.
	next_sample: std.atomic.Value(u64) = .init(0),

	/// Null when no limit is wanted or the system does not report memory.
	/// `jobs` sizes the share of the budget below which a search ignores the
	/// signal, so the searches together overshoot by an eighth at most.
	pub fn init(limit: Limit, jobs: usize) ?Governor {
		const free = available() orelse return null;
		const budget = switch (limit) {
			.unlimited => return null,
			.bytes => |bytes| bytes,
			.auto => @max(free / 2, min_auto),
		};
		var governor: Governor = .{ .budget = budget, .reserve = @min(free, budget) / 8 };
		governor.signal.exempt = std.math.clamp(budget / (8 * @max(jobs, 1)), 1 << 20, 256 << 20);
		governor.signal.refresh = refresh;
		governor.signal.limit = budget;
		return governor;
	}

	/// Sample once. The signal clears an eighth below the budget, so a
	/// process hovering at it does not flap.
	pub fn sample(self: *Governor) void {
		const held = resident() orelse return;
		const free = available() orelse return;
		const high = self.signal.high.load(.monotonic);
		const bound = if (high) self.budget - self.budget / 8 else self.budget;
		self.signal.high.store(held > bound or free < self.reserve, .monotonic);
	}

	/// Sample if the last one is older than the interval. Any number of
	/// threads may call this; one of them takes the sample.
	pub fn sampleIfDue(self: *Governor) void {
		var now: linux.timespec = undefined;
		if (linux.errno(linux.clock_gettime(.MONOTONIC, &now)) != .SUCCESS) return;
		const ns = @as(u64, @intCast(now.sec)) * std.time.ns_per_s + @as(u64, @intCast(now.nsec));
		const due = self.next_sample.load(.monotonic);
		if (ns < due) return;
		if (self.next_sample.cmpxchgStrong(due, ns + interval_ns, .monotonic, .monotonic) != null) return;
		self.sample();
	}

	/// `MemoryPressure.refresh` for a signal that is a governor's.
	fn refresh(signal: *deflopt.MemoryPressure) void {
		const self: *Governor = @fieldParentPtr("signal", signal);
		self.sampleIfDue();
	}

	/// Wait until a new file may be opened: at once when memory is not short,
	/// and otherwise once no other file is in progress, so the batch keeps
	/// moving at one file at a time however long the shortage lasts.
	pub fn admit(self: *Governor) void {
		const pause: linux.timespec = .{ .sec = 0, .nsec = interval_ns };
		while (true) {
			const working = self.active.load(.monotonic);
			if (!self.signal.isHigh() or working == 0) {
				if (self.active.cmpxchgWeak(working, working + 1, .monotonic, .monotonic) == null) return;
				continue;
			}
			_ = linux.nanosleep(&pause, null);
		}
	}

	pub fn release(self: *Governor) void {
		_ = self.active.fetchSub(1, .monotonic);
	}
};

test "meminfo and cgroup parsing" {
	const meminfo = "MemTotal:       131800064 kB\nMemFree:         2164736 kB\nMemAvailable:   82051072 kB\nBuffers:  1 kB\n";
	try std.testing.expectEqual(@as(?usize, 82051072 * 1024), parseAvailable(meminfo));
	try std.testing.expectEqual(@as(?usize, null), parseAvailable("MemTotal: 1 kB\n"));
	try std.testing.expectEqualStrings("/user.slice/a.scope", parseCgroup("0::/user.slice/a.scope\n").?);
	try std.testing.expectEqualStrings("/", parseCgroup("0::/\n").?);
	try std.testing.expect(parseCgroup("12:memory:/x\n1:name=systemd:/y\n") == null);
	try std.testing.expectEqual(@as(?usize, 123), leadingInt("  123 kB"));
	try std.testing.expectEqual(@as(?usize, null), leadingInt("max\n"));
}

test "the governor signals over budget and admits one file under pressure" {
	// A budget below what the test process already holds is over at once.
	var governor: Governor = .{ .budget = 1, .reserve = 0 };
	try std.testing.expect(resident().? > 1);
	governor.sample();
	try std.testing.expect(governor.signal.high.load(.monotonic));
	governor.admit(); // Nothing else is in progress.
	try std.testing.expectEqual(@as(usize, 1), governor.active.load(.monotonic));
	governor.release();
	// A budget above it clears the signal.
	governor.budget = std.math.maxInt(usize);
	governor.sample();
	try std.testing.expect(!governor.signal.high.load(.monotonic));
	// Short of system memory, whatever this process holds.
	governor.reserve = std.math.maxInt(usize);
	governor.sample();
	try std.testing.expect(governor.signal.high.load(.monotonic));
	// Reading the signal refreshes it when a sample is due, and not before.
	governor.reserve = 0;
	governor.signal.refresh = Governor.refresh;
	try std.testing.expect(!governor.signal.isHigh());
	governor.reserve = std.math.maxInt(usize);
	try std.testing.expect(!governor.signal.isHigh());
	governor.next_sample.store(0, .monotonic);
	try std.testing.expect(governor.signal.isHigh());
}
