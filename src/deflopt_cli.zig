//! Linux CLI for raw DEFLATE, gzip, PNG and ZIP optimization.
//!
//! FILE arguments are rewritten in place with a durable sibling backup, and
//! only if they are still the files that were read.
//! -r walks directories and selects files by signature. -i/-o selects pair
//! mode; without files, stdin and stdout carry a binary stream.
//!
//! I/O uses Linux syscalls. The work queue and counters use atomics.
//! A memory governor (deflmemory.zig) keeps the process inside a budget.
//! Optimizer invariant failures abort.

const std = @import("std");
const Args = @import("cli_args.zig").Args;
const linux = std.os.linux;
const deflopt = @import("deflopt.zig");
const containers = @import("containers.zig");
const memory = @import("deflmemory.zig");

const BAK_SUFFIX = ".unflate-bak";
const AT_FDCWD = linux.AT.FDCWD;

// ── syscall helpers ─────────────────────────────────────────────────────────

fn sysErr(rc: usize) !usize {
	const errno = linux.errno(rc);
	if (errno != .SUCCESS) {
		inline for (comptime std.meta.fieldNames(linux.E)) |name| {
			if (errno == @field(linux.E, name)) return @field(anyerror, name);
		}
		return error.UnknownErrno;
	}
	return rc;
}

fn sysOpen(pz: [*:0]const u8, flags: linux.O, mode: linux.mode_t) !i32 {
	return @intCast(try sysErr(linux.openat(AT_FDCWD, pz, flags, mode)));
}

fn writeAllFd(fd: i32, bytes: []const u8) !void {
	var off: usize = 0;
	while (off < bytes.len) {
		off += try sysErr(linux.write(fd, bytes.ptr + off, bytes.len - off));
	}
}

/// Print status text in one write, so lines of several threads do not mix.
/// Text beyond the buffer (it can name a path) is formatted on the heap; only
/// without memory for that is it cut, and it still ends its line.
fn fdPrint(fd: i32, comptime fmt: []const u8, args: anytype) void {
	const cut = "...\n";
	var buf: [4096]u8 = undefined;
	var w: std.Io.Writer = .fixed(buf[0 .. buf.len - cut.len]);
	if (w.print(fmt, args)) |_| {
		return writeAllFd(fd, w.buffered()) catch {};
	} else |_| {}
	const alloc = std.heap.page_allocator;
	if (std.fmt.allocPrint(alloc, fmt, args)) |whole| {
		defer alloc.free(whole);
		writeAllFd(fd, whole) catch {};
	} else |_| {
		const end = w.buffered().len;
		@memcpy(buf[end..][0..cut.len], cut);
		writeAllFd(fd, buf[0 .. end + cut.len]) catch {};
	}
}

/// A file's bytes and its state from before they were read.
const Contents = struct { data: []u8, stx: linux.Statx };

fn readWholeFile(alloc: std.mem.Allocator, pz: [*:0]const u8) !Contents {
	const fd = try sysOpen(pz, .{ .ACCMODE = .RDONLY, .CLOEXEC = true }, 0);
	defer _ = linux.close(fd);
	// Before the read, which bumps atime; a write during it then shows as a change.
	const stx = try statxFd(fd);
	return .{ .data = try readAllFd(alloc, fd), .stx = stx };
}

fn readAllFd(alloc: std.mem.Allocator, fd: i32) ![]u8 {
	var data: std.ArrayList(u8) = .empty;
	var chunk: [1 << 16]u8 = undefined;
	while (true) {
		const n = try sysErr(linux.read(fd, &chunk, chunk.len));
		if (n == 0) break;
		try data.appendSlice(alloc, chunk[0..n]);
	}
	return data.items;
}

fn statxAt(pz: [*:0]const u8) !linux.Statx {
	return statx(AT_FDCWD, pz, 0);
}

fn statxFd(fd: i32) !linux.Statx {
	return statx(fd, "", linux.AT.EMPTY_PATH);
}

fn statx(dir: i32, pz: [*:0]const u8, flags: u32) !linux.Statx {
	var stx: linux.Statx = undefined;
	_ = try sysErr(linux.statx(dir, pz, flags, .{
		.TYPE = true,
		.MODE = true,
		.UID = true,
		.GID = true,
		.SIZE = true,
		.ATIME = true,
		.MTIME = true,
		.CTIME = true,
		.INO = true,
	}, &stx));
	return stx;
}

fn sameFile(a: linux.Statx, b: linux.Statx) bool {
	return a.dev_major == b.dev_major and a.dev_minor == b.dev_minor and a.ino == b.ino;
}

/// Refuse a file that is not the one `was` describes or has changed since.
/// The change time covers writes that keep the size and set mtime back.
fn expectUnchanged(was: linux.Statx, now: linux.Statx) error{FileChanged}!void {
	const same = sameFile(was, now) and was.size == now.size and
		std.meta.eql(was.mtime, now.mtime) and std.meta.eql(was.ctime, now.ctime);
	if (!same) return error.FileChanged;
}

fn pathZ(alloc: std.mem.Allocator, path: []const u8) ![:0]const u8 {
	return alloc.dupeSentinel(u8, path, 0);
}

fn isatty(fd: i32) bool {
	_ = std.posix.tcgetattr(fd) catch return false;
	return true;
}

// ── format detection ─────────────────────────

const Kind = containers.Format;
var format_override: ?Kind = null;
var options: containers.Options = .{}; // Set before workers start; read-only thereafter.
var report_format = false;

fn selectFormat(data: []const u8) ?Kind {
	const detected = detect(data);
	if (report_format) fdPrint(2, "format: {s}\n", .{if (detected) |k| @tagName(k) else "unknown"});
	return format_override orelse detected;
}

const detect = containers.detect;
fn sniffHead(head: []const u8) bool { return containers.sniff(head) != null; }

var explore_stats_wanted: bool = false;
/// Whether to report what the run reserved at most: with `--explore-stats`
/// under a budget the user named. It is no per-input counter and depends on
/// the schedule, so a run under the default budget prints what one without
/// a budget does.
var reservations_wanted: bool = false;
/// Set before any optimization and never moved: searches hold its signal.
var governor: ?memory.Governor = null;
var memory_stops: std.atomic.Value(usize) = .init(0);

fn optimizeBytes(alloc: std.mem.Allocator, kind: Kind, data: []const u8, source: []const u8) ![]const u8 {
	var stats: deflopt.ExploreStats = .{};
	var local = options;
	local.stream.stats = &stats;
	defer {
		_ = memory_stops.fetchAdd(stats.memory_stops, .monotonic);
		if (explore_stats_wanted) printExploreStats(source, stats);
	}
	return containers.optimize(alloc, kind, data, local);
}

/// Threads a stream's block searches may borrow: those of `-j` that have no
/// file to work on. Never deinitialized: when the process exits no work is on
/// offer, and idle threads end with it.
var helpers: deflopt.pool.Pool = .init(0);

/// Pool threads start no search while the governor reports memory short.
fn holdHelpers() bool {
	return if (governor) |*running| running.signal.isHigh() else false;
}

/// `threads`: those that can be searching at once, which share the exemption.
fn startGovernor(limit: memory.Limit, threads: usize) void {
	governor = memory.Governor.init(limit, threads);
	if (governor) |*running| {
		reservations_wanted = explore_stats_wanted and limit == .bytes;
		options.stream.memory_pressure = &running.signal;
	} else if (limit == .bytes) {
		fdPrint(2, "warning: --memory has no effect: the system does not report its available memory\n", .{});
	}
}

/// Say when searches were cut short: the output is valid and no larger than
/// the input, but a rerun with more memory could be smaller.
fn finish(code: u8) noreturn {
	if (reservations_wanted) fdPrint(2, "memory-stats peak_reserved_bytes={d}\n", .{governor.?.signal.most_reserved});
	const stops = memory_stops.load(.monotonic);
	if (stops != 0) {
		if (options.stream.search_memory) |limit|
			fdPrint(2, "memory: {d} block search(es) stopped early (--search-memory {d})\n", .{ stops, limit >> 20 })
		else if (governor) |running|
			fdPrint(2, "memory: {d} block search(es) stopped early (--memory budget {d} MiB)\n", .{ stops, running.budget >> 20 });
	}
	std.process.exit(code);
}

fn errorText(e: anyerror) []const u8 {
	return switch (e) {
		error.FileChanged => "changed while being optimized; left as it is",
		error.UnsafePngChunk => "UnsafePngChunk: rewriting IDAT requires --discard-unsafe-chunks (removes metadata)",
		error.UnknownCriticalPngChunk => "UnknownCriticalPngChunk: cannot safely interpret this PNG",
		else => @errorName(e),
	};
}

// ── in-place write ───────────────────

fn copyXattr(alloc: std.mem.Allocator, source: i32, backup: i32, name: [*:0]const u8) !void {
	var empty: [0]u8 = .{};
	const size = try sysErr(linux.fgetxattr(source, name, &empty, 0));
	const value = try alloc.alloc(u8, size);
	defer alloc.free(value);
	const n = try sysErr(linux.fgetxattr(source, name, value.ptr, value.len));
	if (n > value.len) return error.MetadataChanged;
	_ = try sysErr(linux.fsetxattr(backup, name, value.ptr, n, 0));
}

fn copyXattrs(alloc: std.mem.Allocator, source: i32, backup: i32) !void {
	var empty: [0]u8 = .{};
	const rc = linux.flistxattr(source, &empty, 0);
	if (linux.errno(rc) == .OPNOTSUPP) return;
	const names = try alloc.alloc(u8, try sysErr(rc));
	defer alloc.free(names);
	const n = try sysErr(linux.flistxattr(source, names.ptr, names.len));
	if (n > names.len) return error.MetadataChanged;
	// Drop any ACL inherited from the directory; it need not exist on source.
	const removed = linux.fremovexattr(@intCast(backup), "system.posix_acl_access");
	if (linux.errno(removed) != .NODATA and linux.errno(removed) != .OPNOTSUPP)
		_ = try sysErr(removed);
	// Set the source ACL last: it may remove our permission to set other xattrs.
	var acl: ?[*:0]const u8 = null;
	var it = std.mem.splitScalar(u8, names[0..n], 0);
	while (it.next()) |name| {
		if (name.len == 0) continue;
		const namez: [*:0]const u8 = @ptrCast(name.ptr);
		if (std.mem.eql(u8, name, "system.posix_acl_access")) {
			acl = namez;
		} else try copyXattr(alloc, source, backup, namez);
	}
	if (acl) |name| try copyXattr(alloc, source, backup, name);
}

/// Rewrite the existing inode, preserving its identity. Exclusively create
/// and fsync a sibling backup with copied metadata before truncation.
/// `stx` is the file's state when `original` was read: a file that differs
/// from it holds someone's later write and is refused, before the backup is
/// made and again on the descriptor about to be truncated.
/// Remove new backups if anything up to the truncation fails; retain recovery data
/// if rewriting and in-process repair both fail. An existing backup always
/// refuses the operation. The rewritten inode itself is not fsynced.
fn writeInplace(alloc: std.mem.Allocator, path: []const u8, data: []const u8, original: []const u8, stx: linux.Statx) !void {
	const pz = try pathZ(alloc, path);
	const bakz = try std.mem.concatWithSentinel(alloc, u8, &.{ path, BAK_SUFFIX }, 0);
	const times = [2]linux.timespec{
		.{ .sec = stx.atime.sec, .nsec = stx.atime.nsec },
		.{ .sec = stx.mtime.sec, .nsec = stx.mtime.nsec },
	};
	try expectUnchanged(stx, try statxAt(pz));
	var backup_created = false;
	var rewrite_started = false;
	errdefer if (backup_created and !rewrite_started) {
		_ = linux.unlinkat(AT_FDCWD, bakz, 0);
	};
	{
		const bfd = try sysOpen(bakz, .{ .ACCMODE = .WRONLY, .CREAT = true, .EXCL = true, .CLOEXEC = true }, 0o600);
		backup_created = true;
		defer _ = linux.close(bfd);
		// A restrictive umask/default ACL must not prevent metadata copying.
		_ = try sysErr(linux.fchmod(bfd, 0o600));
		try writeAllFd(bfd, original);
		const bst = try statxFd(bfd);
		if (bst.uid != stx.uid or bst.gid != stx.gid)
			_ = try sysErr(linux.fchown(bfd, stx.uid, stx.gid));
		const source = try sysOpen(pz, .{ .ACCMODE = .RDONLY, .CLOEXEC = true }, 0);
		defer _ = linux.close(source);
		try copyXattrs(alloc, source, bfd);
		_ = try sysErr(linux.fchmod(bfd, stx.mode & 0o7777));
		_ = try sysErr(linux.futimens(bfd, &times));
		_ = try sysErr(linux.fsync(bfd));
	}
	{
		// Make the backup's dirent durable before touching the target.
		const dirz = try alloc.dupeSentinel(u8, std.fs.path.dirname(path) orelse ".", 0);
		const dfd = try sysOpen(dirz, .{ .ACCMODE = .RDONLY, .CLOEXEC = true }, 0);
		defer _ = linux.close(dfd);
		_ = try sysErr(linux.fsync(dfd));
	}
	const fd = try sysOpen(pz, .{ .ACCMODE = .WRONLY, .CLOEXEC = true }, 0);
	defer _ = linux.close(fd);
	try expectUnchanged(stx, try statxFd(fd));
	try truncate(fd);
	rewrite_started = true; // Failures now require repair.
	if (writeAllFd(fd, data)) |_| {
		_ = linux.futimens(fd, &times);
		_ = linux.unlinkat(AT_FDCWD, bakz, 0);
		return;
	} else |_| {}
	// Write failed (ENOSPC/EIO/...): repair in place from the bytes we hold.
	// If that fails too, KEEP the backup.
	truncate(fd) catch return error.WriteFailed;
	writeAllFd(fd, original) catch return error.WriteFailed;
	_ = linux.futimens(fd, &times);
	_ = linux.unlinkat(AT_FDCWD, bakz, 0); // repaired; backup served its purpose
	return error.WriteFailed;
}

/// Empty the file and write from its start. The seek comes first: if either
/// call fails, the file still holds everything it held.
fn truncate(fd: i32) !void {
	_ = try sysErr(linux.lseek(fd, 0, linux.SEEK.SET));
	_ = try sysErr(linux.ftruncate(fd, 0));
}

// ── per-file processing ─────────────────────────────────────────────────────

const Status = enum { opt, repaired, nogain, skip, err };

/// What a result is worth against its input.
const Worth = enum { gain, repair, nothing };

/// A result is written for a byte gain, or when asked to write regardless.
/// One equal-sized result is written too: the input has a zlib stream with
/// matches beyond its declared window, which libpng refuses to decode, and
/// the result does not. Builds of this program before the window was raised
/// to hold the output's farthest match wrote such files, so leaving one as
/// "already optimal" would leave it broken; correcting it costs no bytes.
fn worth(kind: Kind, data: []const u8, out: []const u8) Worth {
	if (options.allow_growth or out.len < data.len) return .gain;
	if (out.len == data.len and out.ptr != data.ptr and
		containers.understatesWindow(kind, data) and !containers.understatesWindow(kind, out)) return .repair;
	return .nothing;
}

const Result = struct {
	status: Status,
	insize: usize = 0,
	outsize: usize = 0,
	msg: []const u8 = "",
};

fn processOne(alloc: std.mem.Allocator, path: []const u8) Result {
	const pz = pathZ(alloc, path) catch return .{ .status = .err, .msg = "OutOfMemory" };
	const input = readWholeFile(alloc, pz) catch |e|
		return .{ .status = .err, .msg = @errorName(e) };
	const data = input.data;
	const kind = selectFormat(data) orelse
		return .{ .status = .skip, .insize = data.len, .outsize = data.len, .msg = "not PNG/gzip/zip" };
	const out = optimizeBytes(alloc, kind, data, path) catch |e|
		return .{ .status = .err, .msg = errorText(e) };
	const value = worth(kind, data, out);
	if (value == .nothing)
		return .{ .status = .nogain, .insize = data.len, .outsize = data.len, .msg = @tagName(kind) };
	writeInplace(alloc, path, out, data, input.stx) catch |e|
		return .{ .status = .err, .msg = errorText(e) };
	return .{ .status = if (value == .repair) .repaired else .opt, .insize = data.len, .outsize = out.len, .msg = @tagName(kind) };
}

// ── target collection ───────────────────────────

fn usageExit(comptime fmt: []const u8, args: anytype) noreturn {
	fdPrint(2, fmt ++ "\n", args);
	std.process.exit(1);
}

fn lessStr(_: void, a: []const u8, b: []const u8) bool {
	return std.mem.order(u8, a, b) == .lt;
}

const DT_UNKNOWN = 0;
const DT_DIR = 4;
const DT_REG = 8;
const DT_LNK = 10;

const ERROR_LINE = "{s}: ERROR  {s}\n";
/// Path, size, format; the caller ends the line (`worth` has the rule).
const REPAIRED_LINE = "{s}: repaired a zlib header that declared too small a window ({d} B unchanged, {s})";

/// Report a path the walk could not examine, and count it.
fn unreadable(count: *usize, path: []const u8, e: anyerror) void {
	fdPrint(1, ERROR_LINE, .{ path, @errorName(e) });
	count.* += 1;
}

/// Walk with one open directory descriptor. Follow symlinks to regular
/// files, but do not descend into symlinked directories. What cannot be read
/// is reported and counted in `unread`, and the walk goes on.
fn walkDir(alloc: std.mem.Allocator, dir_path: []const u8, files: *std.ArrayList([]const u8), unread: *usize) !void {
	var pending: std.ArrayList([]const u8) = .empty;
	defer pending.deinit(alloc);
	try pending.append(alloc, dir_path);
	var buf: [16384]u8 = undefined;
	while (pending.pop()) |dir| {
		const dz = try pathZ(alloc, dir);
		const fd = sysOpen(dz, .{ .ACCMODE = .RDONLY, .DIRECTORY = true, .CLOEXEC = true }, 0) catch |e| {
			unreadable(unread, dir, e);
			continue;
		};
		defer _ = linux.close(fd);
		while (true) {
			const n = sysErr(linux.getdents64(fd, &buf, buf.len)) catch |e| {
				unreadable(unread, dir, e);
				break;
			};
			if (n == 0) break;
			var off: usize = 0;
			while (off < n) {
				const ent: *align(1) linux.dirent64 = @ptrCast(&buf[off]);
				const name = std.mem.span(@as([*:0]u8, @ptrCast(&ent.name)));
				const etype = ent.type;
				off += ent.reclen;
				if (std.mem.eql(u8, name, ".") or std.mem.eql(u8, name, "..")) continue;
				const full = try std.fs.path.join(alloc, &.{ dir, name });
				switch (etype) {
					DT_DIR => try pending.append(alloc, full),
					DT_REG => try files.append(alloc, full),
					DT_LNK, DT_UNKNOWN => {
						const stx = statxAt(try pathZ(alloc, full)) catch |e| {
							// A symlink to nothing, or in a circle, names no file.
							if (e != error.NOENT and e != error.LOOP) unreadable(unread, full, e);
							continue;
						};
						if (stx.mode & linux.S.IFMT == linux.S.IFREG)
							try files.append(alloc, full)
						else if (etype == DT_UNKNOWN and stx.mode & linux.S.IFMT == linux.S.IFDIR)
							try pending.append(alloc, full);
					},
					else => {},
				}
			}
		}
	}
}

const InoKey = struct { dev_major: u32, dev_minor: u32, ino: u64 };

fn collectTargets(
	alloc: std.mem.Allocator,
	names: []const []const u8,
	recursive: bool,
	targets: *std.ArrayList([]const u8),
	sniffed_out: *usize,
	unread: *usize,
) !void {
	// Deduplicate hard links and repeated paths by (device, inode).
	var seen = std.AutoHashMap(InoKey, void).init(alloc);
	for (names) |name| {
		const nz = try pathZ(alloc, name);
		const stx = statxAt(nz) catch |e| usageExit("error: {s}: {s}", .{ name, @errorName(e) });
		if (stx.mode & linux.S.IFMT == linux.S.IFDIR) {
			if (!recursive) usageExit("error: {s} is a directory (use -r to recurse)", .{name});
			var files: std.ArrayList([]const u8) = .empty;
			try walkDir(alloc, name, &files, unread);
			std.mem.sort([]const u8, files.items, {}, lessStr); // Stable processing order.
			for (files.items) |p| {
				if (std.mem.endsWith(u8, p, BAK_SUFFIX)) {
					// A leftover crash backup is recovery data, never an optimization target.
					sniffed_out.* += 1;
					continue;
				}
				var head: [8]u8 = undefined;
				const fdr = sysOpen(try pathZ(alloc, p), .{ .ACCMODE = .RDONLY, .CLOEXEC = true }, 0) catch |e| {
					unreadable(unread, p, e);
					continue;
				};
				defer _ = linux.close(fdr);
				const hn = sysErr(linux.read(fdr, &head, head.len)) catch |e| {
					unreadable(unread, p, e);
					continue;
				};
				if (format_override != null or sniffHead(head[0..hn])) {
					try addTarget(alloc, &seen, targets, p);
				} else {
					sniffed_out.* += 1;
				}
			}
		} else {
			try addTarget(alloc, &seen, targets, name);
		}
	}
}

fn addTarget(
	alloc: std.mem.Allocator,
	seen: *std.AutoHashMap(InoKey, void),
	targets: *std.ArrayList([]const u8),
	path: []const u8,
) !void {
	const stx = statxAt(try pathZ(alloc, path)) catch {
		try targets.append(alloc, path); // let processOne report the error
		return;
	};
	const gop = try seen.getOrPut(.{ .dev_major = stx.dev_major, .dev_minor = stx.dev_minor, .ino = stx.ino });
	if (!gop.found_existing) try targets.append(alloc, path);
}

// ── batch runner ──────────────────────────────────────

const BatchCtx = struct {
	targets: []const []const u8,
	verbose: bool,
	next: std.atomic.Value(usize) = .init(0),
	n_opt: std.atomic.Value(usize) = .init(0),
	n_repaired: std.atomic.Value(usize) = .init(0),
	n_nogain: std.atomic.Value(usize) = .init(0),
	n_skip: std.atomic.Value(usize) = .init(0),
	n_err: std.atomic.Value(usize) = .init(0),
	saved: std.atomic.Value(i64) = .init(0),
};

fn report(ctx: *BatchCtx, path: []const u8, r: Result) void {
	switch (r.status) {
		.opt => {
			_ = ctx.n_opt.fetchAdd(1, .monotonic);
			_ = ctx.saved.fetchAdd(@as(i64, @intCast(r.insize)) - @as(i64, @intCast(r.outsize)), .monotonic);
			fdPrint(1, "{s}: {d} B -> {d} B (saved {d} B, {s})\n", .{ path, r.insize, r.outsize, @as(i64, @intCast(r.insize)) - @as(i64, @intCast(r.outsize)), r.msg });
		},
		.repaired => {
			_ = ctx.n_repaired.fetchAdd(1, .monotonic);
			fdPrint(1, REPAIRED_LINE ++ "\n", .{ path, r.insize, r.msg });
		},
		.err => {
			_ = ctx.n_err.fetchAdd(1, .monotonic);
			fdPrint(1, ERROR_LINE, .{ path, r.msg });
		},
		.nogain => {
			_ = ctx.n_nogain.fetchAdd(1, .monotonic);
			if (ctx.verbose) fdPrint(1, "{s}: already optimal\n", .{path});
		},
		.skip => {
			_ = ctx.n_skip.fetchAdd(1, .monotonic);
			if (ctx.verbose) fdPrint(1, "{s}: skipped: {s}\n", .{ path, r.msg });
		},
	}
}

fn batchWorker(ctx: *BatchCtx) void {
	// No file is left for this thread: other files' blocks may have it.
	defer helpers.lend(1);
	var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer arena.deinit();
	while (true) {
		const i = ctx.next.fetchAdd(1, .monotonic);
		if (i >= ctx.targets.len) return;
		const path = ctx.targets[i];
		if (governor) |*running| running.admit();
		const r = processOne(arena.allocator(), path);
		if (governor) |*running| running.release();
		report(ctx, path, r);
		_ = arena.reset(.{ .retain_with_limit = 8 << 20 });
	}
}

/// `sniffed_out` and `unread`: files the directory walk already skipped and
/// paths it already reported, for the summary.
fn runBatch(alloc: std.mem.Allocator, targets: []const []const u8, jobs: usize, verbose: bool, sniffed_out: usize, unread: usize) u8 {
	var ctx: BatchCtx = .{ .targets = targets, .verbose = verbose, .n_err = .init(unread) };
	const nthreads = @min(@max(jobs, 1), targets.len);
	helpers.lend(@max(jobs, 1) - nthreads);
	if (nthreads <= 1) {
		batchWorker(&ctx);
	} else spawn: {
		const threads = alloc.alloc(std.Thread, nthreads) catch {
			batchWorker(&ctx);
			break :spawn;
		};
		var spawned: usize = 0;
		for (threads) |*t| {
			t.* = std.Thread.spawn(.{}, batchWorker, .{&ctx}) catch break;
			spawned += 1;
		}
		if (spawned == 0) batchWorker(&ctx);
		for (threads[0..spawned]) |t| t.join();
	}
	const skipped = ctx.n_skip.load(.monotonic) + sniffed_out;
	// Repairs are rare, and the line is the same without them.
	var repaired_buf: [40]u8 = undefined;
	const n_repaired = ctx.n_repaired.load(.monotonic);
	const repaired = if (n_repaired == 0) "" else
		std.fmt.bufPrint(&repaired_buf, " | {d} repaired", .{n_repaired}) catch unreachable;
	fdPrint(1, "{d} file(s) | {d} optimized (saved {d} B){s} | {d} already optimal | {d} skipped | {d} error(s)\n", .{
		targets.len,               ctx.n_opt.load(.monotonic), ctx.saved.load(.monotonic), repaired,
		ctx.n_nogain.load(.monotonic), skipped,               ctx.n_err.load(.monotonic),
	});
	return if (ctx.n_err.load(.monotonic) > 0) 1 else 0;
}

// ── pair mode ──────────────────────────────────────────

fn runPair(alloc: std.mem.Allocator, in_path: []const u8, out_path: []const u8, overwrite: bool) u8 {
	const oz = pathZ(alloc, out_path) catch usageExit("error: out of memory", .{});
	const iz = pathZ(alloc, in_path) catch usageExit("error: out of memory", .{});
	var stream = false;
	var existing: ?linux.Statx = null;
	if (statxAt(oz)) |ost| {
		const kind = ost.mode & linux.S.IFMT;
		stream = kind == linux.S.IFCHR or kind == linux.S.IFIFO;
		if (kind == linux.S.IFDIR) usageExit("error: output path is a directory", .{});
		if (!stream) {
			// Pair mode writes without a backup, so its input cannot be its output.
			if (statxAt(iz)) |source| {
				if (sameFile(source, ost))
					usageExit("error: {s} is the input file itself; to rewrite it in place: unflate {s}", .{ out_path, in_path });
			} else |_| {} // Reading it reports the error.
			if (!overwrite) usageExit("error: output path exists (pass -y to overwrite)", .{});
			existing = ost;
		}
	} else |_| {}
	const input = readWholeFile(alloc, iz) catch |e| usageExit("error: cannot read {s}: {s}", .{ in_path, @errorName(e) });
	const data = input.data;
	const ist = input.stx;
	const kind = selectFormat(data) orelse usageExit("error: {s}: not PNG/gzip/zip", .{in_path});
	const out = optimizeBytes(alloc, kind, data, in_path) catch |e|
		usageExit("error: {s}: {s}", .{ in_path, errorText(e) });
	const value = worth(kind, data, out);
	if (value == .nothing and !stream) {
		fdPrint(1, "{s}: already optimal ({d} B, {s}) — no output written\n", .{ in_path, data.len, @tagName(kind) });
		return 0;
	}
	{
		// A path that was free is taken exclusively: whatever appeared there
		// during the search is not ours to overwrite. It stays private until
		// it has the input's mode.
		const create = !stream and existing == null;
		const fd = sysOpen(oz, .{ .ACCMODE = .WRONLY, .CREAT = create, .EXCL = create, .CLOEXEC = true }, 0o600) catch |e|
			usageExit("error: cannot write {s}: {s}", .{ out_path, @errorName(e) });
		defer _ = linux.close(fd);
		if (existing) |ost| {
			const now = statxFd(fd) catch |e| usageExit("error: cannot write {s}: {s}", .{ out_path, @errorName(e) });
			expectUnchanged(ost, now) catch |e| usageExit("error: {s}: {s}", .{ out_path, errorText(e) });
			truncate(fd) catch |e| usageExit("error: cannot write {s}: {s}", .{ out_path, @errorName(e) });
		}
		writeAllFd(fd, out) catch |e| {
			if (create) _ = linux.unlinkat(AT_FDCWD, oz, 0);
			usageExit("error: writing {s}: {s}", .{ out_path, @errorName(e) });
		};
		if (!stream) {
			_ = sysErr(linux.fchmod(fd, ist.mode & 0o7777)) catch |e|
				usageExit("error: {s} is complete, but setting its mode failed: {s}", .{ out_path, @errorName(e) });
			const times = [2]linux.timespec{
				.{ .sec = ist.atime.sec, .nsec = ist.atime.nsec },
				.{ .sec = ist.mtime.sec, .nsec = ist.mtime.nsec },
			};
			_ = linux.futimens(fd, &times);
		}
	}
	if (value == .repair) {
		fdPrint(1, REPAIRED_LINE ++ " -> {s}\n", .{ in_path, data.len, @tagName(kind), out_path });
	} else fdPrint(1, "{s}: {d} B -> {d} B (saved {d} B, {s}) -> {s}\n", .{ in_path, data.len, out.len, @as(i64, @intCast(data.len)) - @as(i64, @intCast(out.len)), @tagName(kind), out_path });
	return 0;
}

fn printExploreStats(source: []const u8, s: deflopt.ExploreStats) void {
	fdPrint(2, "explore-stats reads={d}/{d}/{d} hits={d}/{d}/{d} confirms={d} confirm_gains={d} rounds={d} full_ties={d} agree_single={d} disagree_single={d} agree_assemble={d} disagree_assemble={d} frontier_steps={d} frontier_states={d} frontier_limited={d} frontier_exhausted={d} peak_search_bytes={d} memory_stops={d} fixed_parse_records={d} uniform_dist_records={d} fixed_as_dynamic_records={d} multi_start_literal={d} multi_start_fixed={d} input={s}\n", .{
		s.reads[0], s.reads[1], s.reads[2], s.hits[0], s.hits[1], s.hits[2], s.confirms, s.confirm_gains, s.rounds, s.full_ties,
		s.agree[1], s.disagree[1], s.agree[2], s.disagree[2], s.frontier_steps, s.frontier_states, s.frontier_limited, s.frontier_exhausted, s.peak_search_bytes, s.memory_stops, s.fixed_parse_records, s.uniform_dist_records, s.fixed_as_dynamic_records, s.multi_start_literal, s.multi_start_fixed, source,
	});
}

// ── filter mode ─────────────────────────────────────────────────────────────

fn runFilter(alloc: std.mem.Allocator) u8 {
	const data = readAllFd(alloc, 0) catch |e| usageExit("error: reading stdin: {s}", .{@errorName(e)});
	const kind = selectFormat(data) orelse usageExit("error: stdin is not PNG/gzip/zip", .{});
	const out = optimizeBytes(alloc, kind, data, "<stdin>") catch |e|
		usageExit("error: {s}", .{errorText(e)});
	writeAllFd(1, out) catch |e| usageExit("error: writing stdout: {s}", .{@errorName(e)});
	return 0;
}

// ── main / arg parsing ──────────────────────────────────────────────────────

const HELP =
	\\usage: unflate [-r] [-j N] [-v] FILE|DIR...
	\\       unflate -i IN -o OUT [-y]
	\\       unflate < IN > OUT
	\\
	\\Losslessly shrink DEFLATE streams in PNG/gzip/zip files using
	\\re-encoding and bounded reparsing. Files are rewritten in place
	\\(into the inode, crash backup alongside) and left untouched when there
	\\is no byte gain, unless --allow-growth is specified.
	\\
	\\  -r, --recursive   recurse into directory arguments
	\\  -i, --input IN    explicit input (pair mode, with -o)
	\\  -o, --output OUT  explicit output (pair mode, with -i)
	\\  -y                overwrite an existing output file (pair mode)
	\\  -j, --jobs N      threads (default: half the cores): each works on a file, and
	\\                    those without a file help with other files' blocks
	\\  -v, --verbose     also print already-optimal and skipped files
	\\  --format TYPE     auto (default), deflate, gzip, png or zip
	\\  --allow-growth    write results even without byte savings (default: off)
	\\  --discard-unsafe-chunks  omit unknown unsafe PNG chunks when needed (default: off)
	\\  --zip-store / --no-zip-store  store a ZIP entry without compression when that
	\\                    is smaller than its best DEFLATE stream (default: off)
	\\  --report-format   report automatically detected type on stderr
	\\  --fast            skip LZ77 reparsing and block splitting; retain tree/token
	\\                    re-encoding
	\\  --slow            add boundary search, multi-start and 64 extra steps per
	\\                    starting point; combines with --fast for boundary search
	\\                    without reparsing
	\\  --boundary-search / --no-boundary-search  enable / disable
	\\  --multi-start / --no-multi-start  also search each block from all literals
	\\                    and from its best fixed-code parse, keep the smallest
	\\                    (up to 3x the time; default: off, on with --slow/--god)
	\\  --split / --no-split  cut each block where its symbols change and give the
	\\                    pieces codes of their own, searching each again
	\\                    (default: on; off with --fast unless asked for)
	\\  --cut-worth N     take a cut only when it saves one bit in N of the bits
	\\                    it sends back to the search (default: 128; 0: any gain)
	\\  --god             boundary search, multi-start and reparse/feedback continuations
	\\                    until exhaustion or until memory runs short: its memory
	\\                    grows with the work done
	\\  --padding WHERE   zero-pad literal tables on every evaluated candidate
	\\                    (candidates, default) or once on each block's result
	\\                    (record): faster on blocks with few length symbols;
	\\                    a few bits smaller on some inputs, larger on others
	\\  --search-budget N extra continuation steps (default: 0; --slow: 64)
	\\                    0 disables extra exploration; later options override earlier ones
	\\  --search-memory M stop a block's extra exploration once its search state exceeds
	\\                    M MiB (default: unlimited); applies per worker thread
	\\  --memory M        aim to keep the whole process near M MiB: block searches
	\\                    start only while their expected memory fits (one always may);
	\\                    when it is over, or the system runs short, extra
	\\                    exploration stops with its best result and new files
	\\                    wait (default: auto, half of the memory available at
	\\                    start; 0: no limit)
	\\  --boundary-slack N  bytes a block's codebooks may reach beyond it (default: 16384)
	\\  --min-dist-codes N  distance codewords every rebuilt tree must carry:
	\\                    2 (default) complete trees, readable by every decoder
	\\                    1 single 1-bit code allowed (zlib >= 1.2.2)
	\\                    0 max-optimal; Windows Explorer rejects some outputs
	\\  --explore-read G  candidate evaluation: full|single|assemble (default: full)
	\\  --feedback-read G completion evaluation (default: as --explore-read)
	\\  --feedback-order O completion order: creation|assembled|mixed (default: creation)
	\\  --cheap-contexts  use single-pass results to seed further searches (default: off)
	\\  --confirm-margin N  fully evaluate candidates within N bits of the best (default: 0)
	\\  --confirm-winner  fully evaluate each reparse round winner (default: off)
	\\  --explore-stats   print per-input evaluation counters to stderr (default: off)
	\\  --measure-agreement  compare cheaper evaluations against full (default: off)
	\\  --check-offset-free  repeat offset-free block searches at every other bit
	\\                    offset and abort on any difference (default: off)
	\\  --version         print native build identity and exit
	\\  -h, --help        this help
	\\  --                treat remaining arguments as filenames
	\\
	\\Value options also accept --name=value, -jN, -iIN and -oOUT.
	\\
;

// Translate the shared cursor's missing-value error into this CLI's usage exit.
fn option(args: *Args, long: []const u8, short: []const u8) ?[]const u8 {
	return args.option(long, short) catch usageExit("error: {s} needs a value", .{
		if (short.len != 0) short else long,
	});
}

pub fn main(init: std.process.Init.Minimal) !void {
	// A reader that goes away must not end the process while a file is half
	// rewritten: writes to it fail with EPIPE instead.
	std.posix.sigaction(.PIPE, &.{ .handler = .{ .handler = linux.SIG.IGN }, .mask = std.posix.sigemptyset(), .flags = 0 }, null);

	var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer arena.deinit();
	const alloc = arena.allocator();

	var args = Args{ .argv = init.args.vector[1..] };

	var files: std.ArrayList([]const u8) = .empty;
	var recursive = false;
	var in_path: ?[]const u8 = null;
	var out_path: ?[]const u8 = null;
	var overwrite = false;
	var verbose = false;
	var jobs: usize = @max(1, (std.Thread.getCpuCount() catch 2) / 2);
	var memory_limit: memory.Limit = .auto;

	while (args.next()) |arg| {
		if (args.flag("-r") or args.flag("--recursive")) {
			recursive = true;
		} else if (args.flag("-y")) {
			overwrite = true;
		} else if (args.flag("-v") or args.flag("--verbose")) {
			verbose = true;
		} else if (args.flag("--allow-growth")) {
			options.allow_growth = true;
		} else if (args.flag("--discard-unsafe-chunks")) {
			options.discard_unsafe_chunks = true;
		} else if (args.flag("--zip-store")) {
			options.zip_store = true;
		} else if (args.flag("--no-zip-store")) {
			options.zip_store = false;
		} else if (args.flag("--report-format")) {
			report_format = true;
		} else if (option(&args, "--format", "")) |value| {
			format_override = if (std.mem.eql(u8, value, "auto")) null else
				std.meta.stringToEnum(Kind, value) orelse usageExit("error: --format expects auto|deflate|gzip|png|zip", .{});
		} else if (args.flag("--fast")) {
			options.stream.reparse = false;
		} else if (args.flag("--slow") or args.flag("--god")) {
			options.stream.search_budget = if (args.flag("--god")) null else deflopt.SLOW_SEARCH_BUDGET;
			options.stream.boundary_search = true;
			options.stream.multi_start = true;
		} else if (option(&args, "--search-budget", "")) |value| {
			options.stream.search_budget = std.fmt.parseInt(usize, value, 10) catch
				usageExit("error: --search-budget expects a non-negative integer, got {s}", .{value});
		} else if (option(&args, "--search-memory", "")) |value| {
			options.stream.search_memory = (std.fmt.parseInt(usize, value, 10) catch
				usageExit("error: --search-memory expects a non-negative integer (MiB), got {s}", .{value})) *| (1 << 20);
		} else if (option(&args, "--memory", "")) |value| {
			memory_limit = if (std.mem.eql(u8, value, "auto")) .auto else limit: {
				const mebibytes = std.fmt.parseInt(usize, value, 10) catch
					usageExit("error: --memory expects auto or a non-negative integer (MiB), got {s}", .{value});
				break :limit if (mebibytes == 0) .unlimited else .{ .bytes = mebibytes *| (1 << 20) };
			};
		} else if (args.flag("--boundary-search")) {
			options.stream.boundary_search = true;
		} else if (args.flag("--no-boundary-search")) {
			options.stream.boundary_search = false;
		} else if (args.flag("--split")) {
			options.stream.split = true;
		} else if (args.flag("--no-split")) {
			options.stream.split = false;
		} else if (option(&args, "--cut-worth", "")) |value| {
			options.stream.cut_worth = std.fmt.parseInt(u32, value, 10) catch
				usageExit("error: --cut-worth expects a non-negative integer, got {s}", .{value});
		} else if (args.flag("--multi-start")) {
			options.stream.multi_start = true;
		} else if (args.flag("--no-multi-start")) {
			options.stream.multi_start = false;
		} else if (option(&args, "--boundary-slack", "")) |value| {
			options.stream.boundary_slack = std.fmt.parseInt(u32, value, 10) catch
				usageExit("error: --boundary-slack expects a non-negative integer, got {s}", .{value});
		} else if (option(&args, "--padding", "")) |value| {
			options.stream.padding = std.meta.stringToEnum(deflopt.Padding, value) orelse
				usageExit("error: --padding expects candidates|record, got {s}", .{value});
		} else if (option(&args, "--min-dist-codes", "")) |value| {
			options.stream.min_dist_codes = std.fmt.parseInt(u8, value, 10) catch 255;
			if (options.stream.min_dist_codes > 2) usageExit("error: --min-dist-codes expects 0, 1 or 2, got {s}", .{value});
		} else if (option(&args, "--explore-read", "")) |value| {
			options.stream.explore_read.grade = std.meta.stringToEnum(deflopt.ExploreRead.Grade, value) orelse
				usageExit("error: --explore-read expects full|single|assemble, got {s}", .{value});
		} else if (option(&args, "--feedback-read", "")) |value| {
			options.stream.explore_read.feedback_grade = std.meta.stringToEnum(deflopt.ExploreRead.Grade, value) orelse
				usageExit("error: --feedback-read expects full|single|assemble, got {s}", .{value});
		} else if (option(&args, "--feedback-order", "")) |value| {
			options.stream.feedback_policy.order = std.meta.stringToEnum(deflopt.FeedbackOrder, value) orelse
				usageExit("error: --feedback-order expects creation|assembled|mixed, got {s}", .{value});
		} else if (args.flag("--cheap-contexts")) {
			options.stream.feedback_policy.cheap_contexts = true;
		} else if (option(&args, "--confirm-margin", "")) |value| {
			options.stream.explore_read.margin = std.fmt.parseInt(i64, value, 10) catch
				usageExit("error: --confirm-margin expects an integer, got {s}", .{value});
		} else if (args.flag("--confirm-winner")) {
			options.stream.explore_read.winner_always = true;
		} else if (args.flag("--explore-stats")) {
			explore_stats_wanted = true;
		} else if (args.flag("--measure-agreement")) {
			explore_stats_wanted = true;
			options.stream.explore_read.measure_agreement = true;
		} else if (args.flag("--check-offset-free")) {
			options.stream.check_offset_free = true;
		} else if (args.flag("--version")) {
			fdPrint(1, "{s}", .{@import("deflversion.zig").text});
			return;
		} else if (args.flag("-h") or args.flag("--help")) {
			writeAllFd(1, HELP) catch {};
			return;
		} else if (option(&args, "--input", "-i")) |value| {
			in_path = value;
		} else if (option(&args, "--output", "-o")) |value| {
			out_path = value;
		} else if (option(&args, "--jobs", "-j")) |value| {
			jobs = std.fmt.parseInt(usize, value, 10) catch
				usageExit("error: -j expects a number, got {s}", .{value});
		} else if (args.options and arg.len > 1 and arg[0] == '-') {
			usageExit("error: unknown option: {s}", .{arg});
		} else {
			try files.append(alloc, arg);
		}
	}

	// The process never searches on more threads than this.
	const threads = @max(jobs, 1);
	helpers.hold = holdHelpers;
	options.stream.helpers = &helpers;

	if (in_path != null or out_path != null) {
		if (in_path == null or out_path == null)
			usageExit("error: -i and -o must be used together", .{});
		if (files.items.len > 0)
			usageExit("error: positional files cannot be combined with -i/-o", .{});
		startGovernor(memory_limit, threads);
		helpers.lend(threads - 1);
		finish(runPair(alloc, in_path.?, out_path.?, overwrite));
	}

	if (files.items.len == 0) {
		if (isatty(0)) {
			writeAllFd(1, HELP) catch {};
			std.process.exit(1);
		}
		startGovernor(memory_limit, threads);
		helpers.lend(threads - 1);
		finish(runFilter(alloc));
	}

	var targets: std.ArrayList([]const u8) = .empty;
	var sniffed_out: usize = 0;
	var unread: usize = 0;
	try collectTargets(alloc, files.items, recursive, &targets, &sniffed_out, &unread);
	startGovernor(memory_limit, threads);
	finish(runBatch(alloc, targets.items, jobs, verbose, sniffed_out, unread));
}
