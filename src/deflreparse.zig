//! Shared bounded LZ77 reparse primitives. The caller owns search/acceptance policy.
const std = @import("std");
const encoding = @import("deflencoding.zig");
const deflasm = @import("deflasm.zig");
const ir = @import("deflir.zig");
const common = @import("deflcommon.zig");
const A = std.mem.Allocator;
const Token = deflasm.Token;
fn ensure(ok: bool) void {
	if (!ok) @panic("reparse invariant violated");
}
pub const Edge = ir.Edge;
pub const Edges = ir.Graph;
fn matchLengthFrom(raw: []const u8, src: usize, pos: usize, limit: usize, known: usize) u16 {
	var n = known;
	// Both operands stay inside `raw`: n + 32 <= limit <= raw.len - pos and src < pos.
	const W = 32;
	while (n + W <= limit) : (n += W) {
		const a: @Vector(W, u8) = raw[src + n ..][0..W].*;
		const b: @Vector(W, u8) = raw[pos + n ..][0..W].*;
		const differing: u32 = @bitCast(a != b);
		if (differing != 0) return @intCast(n + @ctz(differing));
	}
	while (n + 8 <= limit) : (n += 8) {
		const different = std.mem.readInt(u64, raw[src + n ..][0..8], .little) ^ std.mem.readInt(u64, raw[pos + n ..][0..8], .little);
		if (different != 0) return @intCast(n + @ctz(different) / 8);
	}
	while (n < limit and raw[src + n] == raw[pos + n]) : (n += 1) {}
	return @intCast(n);
}
fn matchLength(raw: []const u8, src: usize, pos: usize, limit: usize) u16 {
	return matchLengthFrom(raw, src, pos, limit, 3);
}
/// The match length of `src` at `i` when it can exceed `old`, else zero.
/// An improving source must match the first eight bytes and the last eight
/// of the known prefix, including the first byte beyond it. Both checks are
/// required; the head first rejects short matches with one load. `head` is
/// those eight bytes at `i`, read only where a source can need them:
/// old >= 8 implies limit > 8.
inline fn improvement(joined: []const u8, src: usize, i: usize, limit: usize, head: u64, old: usize) usize {
	if (old >= 8) {
		if (std.mem.readInt(u64, joined[src..][0..8], .little) != head) return 0;
		const tail = old - 7;
		if (std.mem.readInt(u64, joined[src + tail ..][0..8], .little) != std.mem.readInt(u64, joined[i + tail ..][0..8], .little)) return 0;
		return matchLengthFrom(joined, src, i, limit, 8);
	}
	if (old >= 3 and joined[src + old] != joined[i + old]) return 0;
	return matchLengthFrom(joined, src, i, limit, 3);
}
/// Offer `src` to its distance class. True when the class then holds a match
/// of `limit` bytes, which no older source in the class can improve.
/// `carried` is the distance of a best the class started from, or zero: a
/// source nearer than that one wins a tie with it, so it only has to reach
/// its length.
inline fn offer(joined: []const u8, src: usize, i: usize, limit: usize, head: u64, best: *Edge, carried: *usize) bool {
	const d = i - src;
	const old: usize = @as(usize, best.length) - @intFromBool(d < carried.*);
	if (old == limit) return true;
	const n = improvement(joined, src, i, limit, head, old);
	if (n > old) {
		best.* = .{ .distance = @intCast(d), .length = @intCast(n) };
		carried.* = 0;
	}
	return n == limit;
}
// Prefix occurrences are grouped in position order. This exposes the same
// nearest 1024/window-limited source set as the reference hash chain, while
// allowing a saturated distance class to skip its remaining occurrences.
fn lowerPosition(positions: []const u32, from: usize, until: usize, value: usize) usize {
	var lo = from;
	var hi = until;
	while (lo < hi) {
		const mid = lo + (hi - lo) / 2;
		if (positions[mid] < value) lo = mid + 1 else hi = mid;
	}
	return lo;
}
fn prefix(raw: []const u8, i: usize) u32 {
	return @as(u32, raw[i]) | (@as(u32, raw[i + 1]) << 8) | (@as(u32, raw[i + 2]) << 16);
}
pub fn candidates(a: A, raw: []const u8) !Edges {
	return candidatesWithHistory(a, raw, &.{});
}

/// Three-byte-prefix occurrences grouped in position order, with the cursor
/// of each group advanced past the history so a block position's eligible
/// sources are exactly the occurrences before it.
const PrefixIndex = struct {
	const Group = struct { start: usize = 0, count: usize = 0, cursor: usize = 0 };
	joined: []const u8,
	count: usize,
	positions: []u32,
	/// The byte before each occurrence, in the order of `positions`; zero for
	/// position 0, which has none.
	left: []u8,
	groups: std.AutoHashMapUnmanaged(u32, Group),

	fn build(sa: A, program: ir.Program) !PrefixIndex {
		const joined = program.bytes;
		const count = joined.len - @min(joined.len, 2);
		const positions = try sa.alloc(u32, count);
		const left = try sa.alloc(u8, count);
		var groups: std.AutoHashMapUnmanaged(u32, Group) = .empty;
		for (0..count) |i| {
			const entry = try groups.getOrPut(sa, prefix(joined, i));
			if (!entry.found_existing) entry.value_ptr.* = .{};
			entry.value_ptr.count += 1;
		}
		var start: usize = 0;
		var group_it = groups.valueIterator();
		while (group_it.next()) |group| {
			group.start = start;
			start += group.count;
		}
		ensure(start == count);
		for (0..count) |i| {
			const group = groups.getPtr(prefix(joined, i)).?;
			positions[group.start + group.cursor] = @intCast(i);
			left[group.start + group.cursor] = if (i == 0) 0 else joined[i - 1];
			group.cursor += 1;
		}
		group_it = groups.valueIterator();
		while (group_it.next()) |group| group.cursor = 0;
		// Include sources whose three-byte prefix straddles the block boundary;
		// overlapping DEFLATE copies may legally read their own produced bytes.
		for (0..@min(program.history, count)) |i| groups.getPtr(prefix(joined, i)).?.cursor += 1;
		return .{ .joined = joined, .count = count, .positions = positions, .left = left, .groups = groups };
	}

	const Range = struct { lower: usize, rank: usize, cut: bool };

	/// Eligible source indices for position `i`: the nearest `cap` prefix
	/// occurrences, then those inside the 32768-byte window. Advances the cursor.
	fn eligible(self: *PrefixIndex, i: usize, raw_len: usize) Range {
		const group = self.groups.getPtr(prefix(self.joined, i)).?;
		const rank = group.start + group.cursor;
		const cap = if (raw_len > 3000) @min(group.cursor, 1024) else group.cursor;
		var lower = rank - cap;
		const window_start = i - @min(i, common.WINDOW_SIZE);
		const cut = lower > group.start and self.positions[lower - 1] >= window_start;
		if (lower < rank and self.positions[lower] < window_start) lower = lowerPosition(self.positions, lower, rank, window_start);
		group.cursor += 1;
		return .{ .lower = lower, .rank = rank, .cut = cut };
	}
};

pub fn candidatesWithHistory(a: A, raw: []const u8, prior: []const u8) !Edges {
	return candidatesForProgram(a, try ir.Program.init(a, raw, prior));
}

pub fn candidatesForProgram(a: A, program: ir.Program) !Edges {
	return build(a, program, false);
}

/// The same graph in exactly-sized allocations of its own, for a caller that
/// holds it for a whole block search and accounts for its memory. The edge list
/// is handed over rather than copied: on a 495 KB repetitive block the copy was
/// a transient 34 MB on top of the list, and an arena rounds a request that
/// size up by half again. Release with `freeOwned`.
pub fn candidatesOwned(program: ir.Program) !Edges {
	return build(std.heap.page_allocator, program, true);
}

pub fn freeOwned(edges: Edges) void {
	std.heap.page_allocator.free(edges.offsets);
	std.heap.page_allocator.free(edges.items);
	std.heap.page_allocator.free(edges.classes);
}

pub fn ownedBytes(edges: Edges) usize {
	return edges.offsets.len * @sizeOf(u32) + edges.items.len * @sizeOf(Edge) + edges.classes.len * @sizeOf(Edges.Classes);
}

fn classEnd(class: usize) usize {
	return @as(usize, common.DIST_BASE[class]) + (@as(usize, 1) << common.DIST_EXTRA[class]) - 1;
}

/// The nearest longest eligible source of position `i` per distance symbol,
/// by visiting every source in `range`, nearest first.
fn walk(index: *const PrefixIndex, i: usize, range: PrefixIndex.Range, limit: usize, best: *[30]Edge) void {
	const joined = index.joined;
	const positions = index.positions;
	const head: u64 = if (limit >= 8) std.mem.readInt(u64, joined[i..][0..8], .little) else 0;
	// Sources arrive nearest first, so the distance symbol only grows.
	var dc: usize = 0;
	var class_end: usize = 1;
	var j = range.rank;
	while (j > range.lower) {
		j -= 1;
		const src: usize = positions[j];
		const d = i - src;
		while (d > class_end) {
			dc += 1;
			class_end = classEnd(dc);
		}
		std.debug.assert(common.distCodeTable[d].code == dc);
		const old: usize = best[dc].length;
		ensure(old < limit); // Saturated classes are skipped as a unit.
		const n = improvement(joined, src, i, limit, head, old);
		if (n > old) best[dc] = .{ .distance = @intCast(d), .length = @intCast(n) };
		if (n == limit) {
			// No older source in this distance-symbol interval can
			// improve its nearest longest edge. The eligible prefix
			// count/cap was fixed above, so skipping cannot extend it.
			j = if (i <= class_end) range.lower else lowerPosition(positions, range.lower, j, i - class_end);
		}
	}
}

/// What one position's answer says about the next position's.
///
/// Let `p = i - 1`, and take a source `s` of `i` whose preceding byte equals
/// the byte before `i`. Then `s - 1` matched at `p` at the same distance,
/// hence in the same distance class, and `s` matches at `i` exactly one byte
/// less than `s - 1` did at `p`. If `s - 1` was an eligible source of `p`,
/// the class's answer at `p`, distance `d` and length `n`, bounds it:
///
/// - `s - 1` nearer than `d` matched fewer than `n` bytes, since the answer
///   is the nearest of the longest;
/// - `s - 1` farther than `d` matched at most `n` bytes, unless `n` was
///   capped at `p`'s limit: a capped class is not compared past its answer.
///
/// The source at distance `d` itself matches `n - 1` bytes at `i` (more when
/// `n` was capped, which one comparison settles). So when it is eligible at
/// `i` and at least three bytes long, it is the class's best so far and no
/// such `s` displaces it: the nearer ones are shorter, the farther ones no
/// longer, and a tie goes to the nearer source. The class starts from that
/// carried answer and visits only the sources this does not cover:
///
/// - *fresh* ones, whose preceding byte differs from the byte before `i`;
/// - those whose predecessor was older than `p`'s oldest eligible source (the
///   prefix cap counts occurrences of a different prefix at `p`);
/// - when `n` was capped and the carried match no longer fills the limit,
///   those from the carried source on.
///
/// Covered sources are passed over by comparing their preceding bytes, which
/// `PrefixIndex.left` holds contiguously, a vector at a time. On flat and
/// periodic image data nearly every source is covered, and a class whose
/// answer persists costs a few vector compares instead of a visit per source.
/// The result is the same as `walk`'s at every position: the differential
/// against `candidatesReference` and the brute-force tests below hold both.
const Carry = struct {
	const none = std.math.maxInt(usize);
	/// Fewer eligible sources than this take the plain walk. The carried walk
	/// costs more per visited source, and a position with few sources has few
	/// to pass over. The choice does not change the answer. Measured: 128, 256
	/// and 512 are within 1% of each other in total over a 19-image panel;
	/// 512 is the one that leaves non-repetitive image data no slower than the
	/// plain walk alone.
	const crowded = 512;

	/// The previous position's answer, its length limit, its oldest eligible
	/// source, and the classes whose answer is at least four bytes long.
	best: [30]Edge = @splat(.{ .distance = 0, .length = 0 }),
	limit: usize = 0,
	oldest: usize = none,
	classes: u32 = 0,

	fn walk(self: *const Carry, index: *const PrefixIndex, i: usize, range: PrefixIndex.Range, limit: usize, best: *[30]Edge) void {
		const joined = index.joined;
		const positions = index.positions;
		const left = index.left;
		const oldest: usize = positions[range.lower];
		// Per class: the carried answer's distance until a nearer source
		// replaces it, and the first position its coverage reaches.
		var carried: [30]usize = @splat(0);
		var covered_from: [30]usize = @splat(none);
		var classes = if (self.oldest == none) 0 else self.classes;
		while (classes != 0) : (classes &= classes - 1) {
			const class = @ctz(classes);
			const previous = self.best[class];
			const src = i - previous.distance;
			if (src < oldest) continue;
			var n: usize = previous.length - 1;
			var from = self.oldest + 1;
			if (previous.length == self.limit) {
				n = matchLengthFrom(joined, src, i, limit, @min(n, limit));
				if (n < limit) from = @max(from, src + 1);
			}
			best[class] = .{ .distance = previous.distance, .length = @intCast(n) };
			carried[class] = previous.distance;
			covered_from[class] = from;
		}
		const head: u64 = if (limit >= 8) std.mem.readInt(u64, joined[i..][0..8], .little) else 0;
		const before: u8 = joined[i - 1];
		// Sources arrive nearest first, so the distance symbol only grows.
		var dc: usize = 0;
		var class_end: usize = 1;
		var j = range.rank;
		visit: while (j > range.lower) {
			const nearest: usize = positions[j - 1];
			while (i - nearest > class_end) {
				dc += 1;
				class_end = classEnd(dc);
			}
			std.debug.assert(common.distCodeTable[i - nearest].code == dc);
			if (nearest < covered_from[dc]) {
				j -= 1;
				if (offer(joined, nearest, i, limit, head, &best[dc], &carried[dc]))
					j = if (i <= class_end) range.lower else lowerPosition(positions, range.lower, j, i - class_end);
				continue;
			}
			// Sources from `bound` on are in this class and covered. Positions
			// ascend, so a chunk is covered when its oldest source is.
			const bound = @max(covered_from[dc], i -| class_end);
			inline for (.{ 32, 8, 1 }) |W| {
				const Lanes = switch (W) {
					32 => u32,
					8 => u8,
					else => u1,
				};
				while (j - range.lower >= W and positions[j - W] >= bound) {
					const lefts: @Vector(W, u8) = left[j - W ..][0..W].*;
					var fresh: Lanes = @bitCast(lefts != @as(@Vector(W, u8), @splat(before)));
					j -= W;
					while (fresh != 0) {
						const lane = W - 1 - @as(usize, @clz(fresh));
						fresh &= ~(@as(Lanes, 1) << @intCast(lane));
						if (offer(joined, positions[j + lane], i, limit, head, &best[dc], &carried[dc])) {
							j = if (i <= class_end) range.lower else lowerPosition(positions, range.lower, j + lane, i - class_end);
							continue :visit;
						}
					}
				}
			}
		}
	}
};

/// Not inlined, and aligned, so that the matcher's placement is fixed: see `parse`.
noinline fn build(a: A, program: ir.Program, owned: bool) align(64) !Edges {
	const raw = program.raw();
	const prior = program.prior();
	ensure(prior.len <= common.WINDOW_SIZE);
	ensure(raw.len <= std.math.maxInt(u32) - prior.len);
	var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer scratch.deinit();
	const sa = scratch.allocator();
	var index = try PrefixIndex.build(sa, program);
	const offsets = try a.alloc(u32, raw.len + 1);
	errdefer if (owned) a.free(offsets);
	const classes = try a.alloc(Edges.Classes, raw.len);
	errdefer if (owned) a.free(classes);
	@memset(classes, .{ .present = 0, .full = 0 });
	var items: std.ArrayList(Edge) = .empty;
	defer items.deinit(std.heap.page_allocator);
	var cut: usize = 0;
	var carry: Carry = .{};
	for (0..raw.len) |pos| {
		const i = prior.len + pos;
		offsets[pos] = @intCast(items.items.len);
		if (i >= index.count) continue;
		const range = index.eligible(i, raw.len);
		if (range.cut) cut += 1;
		var best: [30]Edge = @splat(.{ .distance = 0, .length = 0 });
		const limit = @min(@as(usize, common.MAX_MATCH_LENGTH), raw.len - pos);
		if (range.rank - range.lower < Carry.crowded)
			walk(&index, i, range, limit, &best)
		else
			carry.walk(&index, i, range, limit, &best);
		// Distance-symbol intervals are disjoint and ordered, so this is
		// already the reference's ascending-distance DP tie order.
		carry.classes = 0;
		for (best, 0..) |edge, class| {
			if (edge.length == 0) continue;
			try items.append(std.heap.page_allocator, edge);
			const bit = @as(u32, 1) << @intCast(class);
			if (edge.length >= 4) carry.classes |= bit;
			classes[pos].present |= bit;
			if (edge.length == limit) classes[pos].full |= bit;
		}
		carry.best = best;
		carry.limit = limit;
		carry.oldest = if (range.lower < range.rank) index.positions[range.lower] else Carry.none;
	}
	// At most thirty edges per position and a 32-bit position count.
	offsets[raw.len] = @intCast(items.items.len);
	const edges = if (owned) try items.toOwnedSlice(std.heap.page_allocator) else try a.dupe(Edge, items.items);
	return .{ .program = program, .offsets = offsets, .items = edges, .cut_positions = cut, .classes = classes };
}

/// The previous production matcher, retained as the differential oracle: a
/// table lookup for every source's distance symbol, word-wise extension, and
/// the class record's length carried to the next position as a lower bound.
fn candidatesReference(a: A, raw: []const u8, prior: []const u8) !Edges {
	ensure(prior.len <= common.WINDOW_SIZE);
	ensure(raw.len <= std.math.maxInt(u32) - prior.len);
	var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer scratch.deinit();
	const sa = scratch.allocator();
	const program = try ir.Program.init(a, raw, prior);
	var index = try PrefixIndex.build(sa, program);
	const joined = index.joined;
	const positions = index.positions;
	const offsets = try a.alloc(u32, raw.len + 1);
	var items: std.ArrayList(Edge) = .empty;
	defer items.deinit(std.heap.page_allocator);
	var cut: usize = 0;
	var previous: [30]Edge = @splat(.{ .distance = 0, .length = 0 });
	for (0..raw.len) |pos| {
		const i = prior.len + pos;
		offsets[pos] = @intCast(items.items.len);
		if (i >= index.count) continue;
		const range = index.eligible(i, raw.len);
		if (range.cut) cut += 1;
		var best: [30]Edge = @splat(.{ .distance = 0, .length = 0 });
		const limit = @min(@as(usize, common.MAX_MATCH_LENGTH), raw.len - pos);
		var j = range.rank;
		while (j > range.lower) {
			j -= 1;
			const src: usize = positions[j];
			const d: u16 = @intCast(i - src);
			const dc = common.distCodeTable[d];
			const old = best[dc.code].length;
			ensure(old < limit);
			if (old >= 8) {
				const tail = old - 7;
				if (std.mem.readInt(u64, joined[src + tail ..][0..8], .little) != std.mem.readInt(u64, joined[i + tail ..][0..8], .little)) continue;
				if (std.mem.readInt(u64, joined[src..][0..8], .little) != std.mem.readInt(u64, joined[i..][0..8], .little)) continue;
			} else if (old >= 3 and joined[src + old] != joined[i + old]) continue;
			const prev = previous[dc.code];
			const known = if (prev.distance == d) @max(@as(usize, 3), prev.length - 1) else 3;
			ensure(known <= limit);
			const n = matchLengthFrom(joined, src, i, limit, known);
			if (n > old) best[dc.code] = .{ .distance = d, .length = n };
			if (n == limit) {
				const end: usize = common.DIST_BASE[dc.code] + (@as(usize, 1) << @intCast(dc.extra)) - 1;
				j = if (i <= end) range.lower else lowerPosition(positions, range.lower, j, i - end);
			}
		}
		for (best) |edge| if (edge.length != 0) try items.append(std.heap.page_allocator, edge);
		previous = best;
	}
	offsets[raw.len] = @intCast(items.items.len);
	return .{ .program = program, .offsets = offsets, .items = try a.dupe(Edge, items.items), .cut_positions = cut };
}

test "class tracking, vector extension and carried answers reproduce the reference matcher" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	var prng = std.Random.DefaultPrng.init(0x6d61746368);
	const random = prng.random();
	const buf = try std.testing.allocator.alloc(u8, common.WINDOW_SIZE + 24001);
	defer std.testing.allocator.free(buf);
	for (0..160) |trial| {
		_ = arena.reset(.retain_capacity);
		const a = arena.allocator();
		// Small alphabets, periodic structure and long runs saturate the
		// 1024-occurrence cap and every distance class; sparse mutations
		// place match ends at every vector-lane offset.
		const n = if (trial % 4 == 0) 2000 + random.intRangeAtMost(usize, 0, 1500) else 3001 + random.intRangeAtMost(usize, 0, if (trial % 8 == 1) 21000 else 9000);
		const prior_len = switch (trial % 5) {
			0 => 0,
			1 => random.intRangeAtMost(usize, 1, 40),
			2 => common.WINDOW_SIZE,
			else => random.intRangeAtMost(usize, 0, 5000),
		};
		const data = buf[0 .. prior_len + n];
		const alphabet = random.intRangeAtMost(u8, 1, 4);
		const period = random.intRangeAtMost(usize, 1, 300);
		// Carried answers depend on the byte before each source, on answers
		// that persist from one position to the next, and on the previous
		// position's eligibility bound: vary how often a match starts fresh.
		const rarity = ([_]u32{ 400, 400, 12, 60, 3000 })[trial / 8 % 5];
		switch (trial / 40) {
			// Periodic over a small alphabet.
			0 => for (data, 0..) |*v, k| {
				v.* = @intCast((k % period) % alphabet + if (random.intRangeAtMost(u32, 0, rarity) == 0) @as(usize, 7) else 0);
			},
			// Image rows: a filter byte, then flat stretches that mostly repeat the row above.
			1 => {
				const row = random.intRangeAtMost(usize, 5, 700);
				for (data, 0..) |*v, k| {
					const above: u8 = if (k >= row) data[k - row] else 0;
					v.* = if (k % row == 0) random.intRangeAtMost(u8, 0, 4) else if (random.intRangeAtMost(u32, 0, rarity) == 0) random.intRangeAtMost(u8, 0, 2) else above;
				}
			},
			// Unstructured over a small alphabet: nearly every source starts fresh.
			2 => for (data) |*v| {
				v.* = random.intRangeAtMost(u8, 0, alphabet);
			},
			// Copies of earlier stretches at random distances, with noise.
			else => {
				var k: usize = 0;
				while (k < data.len) {
					const span = @min(data.len - k, random.intRangeAtMost(usize, 1, 600));
					const back = random.intRangeAtMost(usize, 1, @max(k, 1));
					for (data[k..][0..span], 0..) |*v, m| {
						v.* = if (k == 0 or random.intRangeAtMost(u32, 0, rarity) == 0) random.intRangeAtMost(u8, 0, alphabet) else data[k + m - back];
					}
					k += span;
				}
			},
		}
		if (trial % 3 == 0) @memset(data[data.len / 3 .. data.len / 2], 0);
		const prior = data[0..prior_len];
		const raw = data[prior_len..];
		const expected = try candidatesReference(a, raw, prior);
		const actual = try candidatesWithHistory(a, raw, prior);
		try std.testing.expectEqualSlices(u32, expected.offsets, actual.offsets);
		try std.testing.expectEqualSlices(Edge, expected.items, actual.items);
		try std.testing.expectEqual(expected.cut_positions, actual.cut_positions);
	}
}

test "history matcher includes boundary-straddling prefixes and overlapping sources" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	for ([_][]const u8{ "a", "ab", "xyabab", "abcde", "aaaaaaaa" }) |prior| {
		for ([_][]const u8{ "", "a", "ab", "abababababa", "aaaaaaaaaaaa", "abcdeabcde" }) |raw| {
			const joined = try std.mem.concat(a, u8, &.{ prior, raw });
			const got = try candidatesWithHistory(a, raw, prior);
			for (0..raw.len) |pos| {
				const i = prior.len + pos;
				var expected: [30]Edge = @splat(.{ .distance = 0, .length = 0 });
				for (1..@min(i, common.WINDOW_SIZE) + 1) |distance| {
					var n: usize = 0;
					while (n < common.MAX_MATCH_LENGTH and pos + n < raw.len and joined[i - distance + n] == joined[i + n]) n += 1;
					const sym = common.distCodeTable[distance].code;
					if (n >= 3 and n > expected[sym].length) expected[sym] = .{ .distance = @intCast(distance), .length = @intCast(n) };
				}
				var count: usize = 0;
				for (expected) |e| if (e.length != 0) { count += 1; };
				const actual = got.items[got.offsets[pos]..got.offsets[pos + 1]];
				try std.testing.expectEqual(count, actual.len);
				for (actual) |e| try std.testing.expectEqualDeep(expected[common.distCodeTable[e.distance].code], e);
			}
		}
	}
}

test "history matcher reaches distance 32768 and drops it as the window advances" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const prior = try a.alloc(u8, common.WINDOW_SIZE);
	@memset(prior, 0);
	@memcpy(prior[0..4], "abca");
	const got = try candidatesWithHistory(a, "abca", prior);
	try std.testing.expectEqual(1, got.offsets[1]);
	try std.testing.expectEqualDeep(Edge{ .distance = common.WINDOW_SIZE, .length = 4 }, got.items[0]);
	// At offset one the same source is too far away; the shifted source
	// (prior[1]) is still exactly 32768 bytes behind and matches three bytes.
	try std.testing.expectEqual(2, got.offsets[2]);
	try std.testing.expectEqualDeep(Edge{ .distance = common.WINDOW_SIZE, .length = 3 }, got.items[1]);
	const expired = try candidatesWithHistory(a, "xabca", prior);
	try std.testing.expectEqual(@as(usize, 0), expired.items.len);
}

fn header(builder: encoding.Builder, scratch: *std.heap.ArenaAllocator, ll: []const u8, d: []const u8) !i64 {
	defer _ = scratch.reset(.retain_capacity);
	const a = scratch.allocator();
	const lt = encoding.trim(ll, common.EOB + 1);
	const dt = encoding.trim(d, 1);
	var any = false;
	for (dt) |l| {
		any = any or l != 0;
	}
	return if (any) (try builder.header(a, lt, dt, .search)).header_bits else (try builder.empty(a, lt, .full)).built.header_bits;
}
pub const Prices = struct { ll: [286]f64, dist: [30]f64 };
pub fn prices(builder: encoding.Builder, a: A, h: deflasm.Huff, c: encoding.Counts, scale: f64, literal_bytes: [256]bool) !Prices {
	var ll_buf: [288]u8 = @splat(0);
	var d_buf: [32]u8 = @splat(0);
	const ll = ll_buf[0..if (h.is_fixed) @as(usize, 288) else 286];
	const d = d_buf[0..if (h.is_fixed) @as(usize, 32) else 30];
	if (h.is_fixed) {
		@memcpy(ll, &common.fixed_ll_lengths);
		@memcpy(d, &common.fixed_dist_lengths);
	} else {
		@memcpy(ll[0..h.ll_lengths.len], h.ll_lengths);
		@memcpy(d[0..h.dist_lengths.len], h.dist_lengths);
	}
	var scratch = std.heap.ArenaAllocator.init(a);
	defer scratch.deinit();
	const le = @max(std.mem.max(u8, ll), 1);
	const de = if (std.mem.max(u8, d) == 0) 5 else std.mem.max(u8, d);
	var p: Prices = undefined;
	if (scale == 0) {
		for (ll[0..286], &p.ll) |v, *price| price.* = @floatFromInt(if (v == 0) le else v);
		for (d[0..30], &p.dist) |v, *price| price.* = @floatFromInt(if (v == 0) de else v);
		return p;
	}
	const base = try header(builder, &scratch, ll, d);
	for (0..286) |sym| {
		if (sym == common.EOB or (sym < common.EOB and !literal_bytes[sym] and ll[sym] == 0)) {
			p.ll[sym] = @floatFromInt(if (ll[sym] == 0) le else ll[sym]);
			continue;
		}
		const saved = ll[sym];
		ll[sym] = if (saved == 0) le else 0;
		const hc = try header(builder, &scratch, ll, d);
		ll[sym] = saved;
		const delta: f64 = @floatFromInt(if (saved == 0) hc - base else base - hc);
		p.ll[sym] = @as(f64, @floatFromInt(if (saved == 0) le else saved)) + scale * delta / @as(f64, @floatFromInt(@max(c.ll[sym], 1)));
	}
	for (0..30) |sym| {
		const saved = d[sym];
		d[sym] = if (saved == 0) de else 0;
		const hc = try header(builder, &scratch, ll, d);
		d[sym] = saved;
		const delta: f64 = @floatFromInt(if (saved == 0) hc - base else base - hc);
		p.dist[sym] = @as(f64, @floatFromInt(if (saved == 0) de else saved)) + scale * delta / @as(f64, @floatFromInt(@max(c.dist[sym], 1)));
	}
	return p;
}
pub const Parse = struct { tokens: []Token, predicted: f64 };
/// Aligned to a cache line on purpose, as is `build`. The loops inlined into
/// these two functions are most of the time on large blocks, and their speed
/// depends on where they fall in a cache line: the same instructions ran 8%
/// slower with this function at 48 mod 64 instead of 16, and any edit elsewhere
/// in the program can move it. Pinning both makes that placement the same in
/// every build. It does not make large-block timings reproducible to better
/// than about 2% between builds; what else moves them was not found.
pub fn parse(a: A, edges: Edges, p: Prices) align(64) !Parse {
	const raw = edges.program.raw();
	// Finite external scales may overflow the derived prices or path costs.
	for (p.ll) |price| if (!std.math.isFinite(price)) return error.NonFiniteCost;
	for (p.dist) |price| if (!std.math.isFinite(price)) return error.NonFiniteCost;
	// The winning edge into each position, split so the relaxation can blend
	// lanes; a literal is length 1 at distance 0.
	const back_len = try a.alloc(u16, raw.len + 1);
	const back_dist = try a.alloc(u16, raw.len + 1);
	const total: f64 = if (integerPrices(p, raw.len)) |exact|
		@floatFromInt(try relax(i32, 16, a, edges, &exact.ll, &exact.dist, back_len, back_dist))
	else
		try relax(f64, 8, a, edges, &p.ll, &p.dist, back_len, back_dist);
	const predicted = total + p.ll[common.EOB];
	if (!std.math.isFinite(predicted)) return error.NonFiniteCost;
	var ts: std.ArrayList(Token) = .empty;
	var i = raw.len;
	while (i != 0) {
		const length = back_len[i];
		const distance = back_dist[i];
		ensure(length > 0 and length <= i);
		try ts.append(a, if (distance == 0) .{ .lit = raw[i - 1] } else .{ .match = .{ .length = length, .distance = distance } });
		i -= length;
	}
	std.mem.reverse(Token, ts.items);
	return .{ .tokens = ts.items, .predicted = predicted };
}

const IntegerPrices = struct { ll: [286]i32, dist: [30]i32 };

/// Small whole-number prices, such as the code lengths every production round
/// uses, as integers. A path cost is then a sum of whole numbers far below
/// 2^53, which `f64` adds and compares without rounding: the integer
/// relaxation takes the same branches and leaves the same back pointers.
/// Null when a price has a fraction or a path cost could leave `i32`.
fn integerPrices(p: Prices, raw_len: usize) ?IntegerPrices {
	const bound = 255;
	// One token adds at most two prices and eighteen extra bits in magnitude,
	// and a path has at most one token per byte.
	if (raw_len >= (1 << 30) / (2 * bound + 18)) return null;
	var exact: IntegerPrices = undefined;
	for (p.ll, &exact.ll) |price, *whole| {
		if (!(@abs(price) <= bound) or price != @trunc(price)) return null;
		whole.* = @intFromFloat(price);
	}
	for (p.dist, &exact.dist) |price, *whole| {
		if (!(@abs(price) <= bound) or price != @trunc(price)) return null;
		whole.* = @intFromFloat(price);
	}
	return exact;
}

/// Shortest path over the match graph, `W` lengths at a time. Returns the
/// cost of reaching the end of the block.
fn relax(comptime Cost: type, comptime W: usize, a: A, edges: Edges, ll: *const [286]Cost, dist: *const [30]Cost, back_len: []u16, back_dist: []u16) !Cost {
	const raw = edges.program.raw();
	const float = Cost == f64;
	const costs = try a.alloc(Cost, raw.len + 1);
	@memset(costs, if (float) std.math.inf(f64) else std.math.maxInt(Cost));
	costs[0] = 0;
	var lp: [259]Cost = @splat(0);
	for (3..259) |n| lp[n] = ll[common.lenCodeTable[n].code] + @as(Cost, common.lenCodeTable[n].extra);
	const Frontier = struct { base: Cost, length: u16 };
	// The edges of one position that are not dominated so far.
	const Position = struct {
		costs: []Cost,
		back_len: []u16,
		back_dist: []u16,
		lp: *const [259]Cost,
		i: usize,
		frontier: [30]Frontier = undefined,
		used: usize = 0,

		inline fn offer(self: *@This(), base: Cost, e: Edge) void {
			var covered: usize = 2;
			for (self.frontier[0..self.used]) |old| {
				if (old.base <= base) covered = @max(covered, old.length);
			}
			// Sources are visited in the original nearest-first tie order.
			// IEEE addition is monotone: old.base <= base also implies
			// old.base + lp[n] <= base + lp[n]. The earlier source already
			// offered this whole prefix; a tie must continue to retain it.
			if (covered >= e.length) return;
			var keep: usize = 0;
			for (self.frontier[0..self.used]) |old| {
				if (base <= old.base and e.length >= old.length) continue;
				self.frontier[keep] = old;
				keep += 1;
			}
			ensure(keep < self.frontier.len);
			self.frontier[keep] = .{ .base = base, .length = e.length };
			self.used = keep + 1;
			// Each length relaxes its own target, so lanes are independent and
			// the strict comparison keeps the scalar loop's first-winner ties.
			const i = self.i;
			var n: usize = covered + 1;
			const end: usize = @as(usize, e.length) + 1;
			const lane_offsets: @Vector(W, u16) = std.simd.iota(u16, W);
			const base_v: @Vector(W, Cost) = @splat(base);
			const dist_v: @Vector(W, u16) = @splat(e.distance);
			while (n + W <= end) : (n += W) {
				const cost_v = base_v + @as(@Vector(W, Cost), self.lp[n..][0..W].*);
				const cur_v: @Vector(W, Cost) = self.costs[i + n ..][0..W].*;
				const better = cost_v < cur_v;
				if (@reduce(.Or, better)) {
					self.costs[i + n ..][0..W].* = @select(Cost, better, cost_v, cur_v);
					const len_v = @as(@Vector(W, u16), @splat(@intCast(n))) + lane_offsets;
					self.back_len[i + n ..][0..W].* = @select(u16, better, len_v, self.back_len[i + n ..][0..W].*);
					self.back_dist[i + n ..][0..W].* = @select(u16, better, dist_v, self.back_dist[i + n ..][0..W].*);
				}
			}
			while (n < end) : (n += 1) {
				const cost = base + self.lp[n];
				if (cost < self.costs[i + n]) {
					self.costs[i + n] = cost;
					self.back_len[i + n] = @intCast(n);
					self.back_dist[i + n] = e.distance;
				}
			}
		}
	};
	// With whole-number costs, an edge that is as long as its position allows
	// settles most of the others without looking at them. Among such "full"
	// edges take the cheapest distance symbol, the nearest on a tie. Every
	// other edge here is no longer than it, so an edge that costs more can
	// never hold a target against it, and one that costs the same and comes
	// later never wins the tie. What can still matter is that edge and the
	// shorter ones that cost less, or cost the same and come first:
	// `matters[c]` holds their symbols for a cheapest full symbol `c`.
	const summarized = !float and edges.classes.len != 0;
	var price: [30]Cost = undefined;
	var matters: [30]u32 = @splat(0);
	if (summarized) {
		for (&price, 0..) |*value, class| value.* = dist[class] + @as(Cost, common.DIST_EXTRA[class]);
		for (&matters, 0..) |*mask, class| {
			for (price, 0..) |other, c| {
				if (other < price[class] or (other == price[class] and c < class)) mask.* |= @as(u32, 1) << @intCast(c);
			}
		}
	}
	var seen_full: u32 = 0;
	var cheapest: u5 = 0;
	for (raw, 0..) |b, i| {
		const ci = costs[i];
		if (float and !std.math.isFinite(ci)) return error.NonFiniteCost;
		const lit = ci + ll[b];
		if (lit < costs[i + 1]) {
			costs[i + 1] = lit;
			back_len[i + 1] = 1;
			back_dist[i + 1] = 0;
		}
		var position: Position = .{ .costs = costs, .back_len = back_len, .back_dist = back_dist, .lp = &lp, .i = i };
		const classes: Edges.Classes = if (summarized) edges.classes[i] else .{ .present = 0, .full = 0 };
		if (classes.full == 0) {
			for (edges.at(i)) |e| {
				const dc = common.distCodeTable[e.distance];
				position.offer(ci + dist[dc.code] + @as(Cost, dc.extra), e);
			}
			continue;
		}
		if (classes.full != seen_full) {
			// Runs of positions share their full symbols.
			seen_full = classes.full;
			var rest = classes.full;
			cheapest = @intCast(@ctz(rest));
			while (rest != 0) : (rest &= rest - 1) {
				const class: u5 = @intCast(@ctz(rest));
				if (price[class] < price[cheapest]) cheapest = class;
			}
		}
		const first = edges.offsets[i];
		// No full symbol is among them: none costs less than the cheapest,
		// and the cheapest is the first at its cost.
		std.debug.assert(classes.full & matters[cheapest] == 0);
		var todo = (classes.present & matters[cheapest]) | (@as(u32, 1) << cheapest);
		while (todo != 0) : (todo &= todo - 1) {
			const class: u5 = @intCast(@ctz(todo));
			const e = edges.items[first + @popCount(classes.present & ((@as(u32, 1) << class) - 1))];
			std.debug.assert(common.distCodeTable[e.distance].code == class);
			position.offer(ci + price[class], e);
		}
	}
	return costs[raw.len];
}
test "match edges preserve nearest longest sources and overlapping copies" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const raw = "ababababcdababababcdzzabababa";
	const got = try candidates(a, raw);
	for (0..raw.len) |i| {
		var expected: [30]Edge = @splat(.{ .distance = 0, .length = 0 });
		for (1..i + 1) |distance| {
			var length: usize = 0;
			while (length < common.MAX_MATCH_LENGTH and i + length < raw.len and raw[i - distance + length] == raw[i + length]) length += 1;
			const ds = common.distCodeTable[distance].code;
			if (length >= 3 and length > expected[ds].length) expected[ds] = .{ .distance = @intCast(distance), .length = @intCast(length) };
		}
		var n: usize = 0;
		for (expected) |edge| if (edge.length > 0) {
			n += 1;
		};
		const actual = got.items[got.offsets[i]..got.offsets[i + 1]];
		try std.testing.expectEqual(n, actual.len);
		for (actual) |edge| try std.testing.expectEqualDeep(expected[common.distCodeTable[edge.distance].code], edge);
	}
}
test "large matcher keeps nearest 1024 prefix occurrences" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const raw = try a.alloc(u8, 3001);
	@memset(raw, 'x');
	const got = try candidates(a, raw);
	try std.testing.expect(got.cut_positions > 0);
	for (1..raw.len - 2) |i| {
		const es = got.items[got.offsets[i]..got.offsets[i + 1]];
		var expected: usize = 0;
		for (common.DIST_BASE) |base| if (base <= @min(i, 1024)) {
			expected += 1;
		};
		try std.testing.expectEqual(expected, es.len);
		for (es, 0..) |e, j| {
			try std.testing.expectEqual(common.DIST_BASE[j], e.distance);
			try std.testing.expectEqual(@min(common.MAX_MATCH_LENGTH, raw.len - i), e.length);
		}
	}
}

test "indexed sources keep the prefix cap and 32768-byte window independent" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const raw = try a.alloc(u8, 40000);
	for (raw, 0..) |*v, i| v.* = @intCast(i % 37);
	const got = try candidates(a, raw);
	// 32768/37 < 1024: there are more old occurrences, but they must not
	// count as a chain-cap cutoff after falling out of the window.
	try std.testing.expectEqual(@as(usize, 0), got.cut_positions);
	for ([_]usize{ common.MAX_MATCH_LENGTH, 3000, 32767, common.WINDOW_SIZE, 32769, 39740, 39996 }) |pos| {
		var expected: [30]Edge = @splat(.{ .distance = 0, .length = 0 });
		var visited: usize = 0;
		for (1..@min(pos, common.WINDOW_SIZE) + 1) |distance| {
			var n: usize = 0;
			while (n < common.MAX_MATCH_LENGTH and pos + n < raw.len and raw[pos - distance + n] == raw[pos + n]) n += 1;
			if (n < 3) continue;
			if (visited == 1024) break;
			visited += 1;
			const sym = common.distCodeTable[distance].code;
			if (n > expected[sym].length) expected[sym] = .{ .distance = @intCast(distance), .length = @intCast(n) };
		}
		const actual = got.items[got.offsets[pos]..got.offsets[pos + 1]];
		var count: usize = 0;
		for (expected) |e| if (e.length != 0) { count += 1; };
		try std.testing.expectEqual(count, actual.len);
		for (actual) |e| try std.testing.expectEqualDeep(expected[common.distCodeTable[e.distance].code], e);
	}
}

test "word match extension agrees with byte comparison including overlap and tails" {
	var raw: [600]u8 = undefined;
	for (&raw, 0..) |*v, i| v.* = @intCast(i % 7);
	for (3..259) |limit| {
		for (3..limit + 1) |mismatch| {
			const pos = 280;
			const saved = raw[pos + mismatch];
			raw[pos + mismatch] = 255;
			try std.testing.expectEqual(@as(u16, @intCast(@min(limit, mismatch))), matchLength(&raw, 0, pos, limit));
			raw[pos + mismatch] = saved;
		}
		// A source inside the match's output range is legal for repeated data.
		try std.testing.expectEqual(@as(u16, @intCast(limit)), matchLength(&raw, 0, 7, limit));
	}
}

test "vector relaxation matches the scalar DP on saturated runs" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var prng = std.Random.DefaultPrng.init(0x72656c6178);
	const random = prng.random();
	const raw = try a.alloc(u8, 3000);
	for (0..12) |trial| {
		// Long equal runs give every position 258-length edges in many
		// distance classes, so the eight-wide path and its tails both run.
		for (raw, 0..) |*v, k| v.* = if (trial % 2 == 0) 0 else @intCast((k / (300 + trial)) % 3);
		if (trial >= 6) for (0..trial) |_| {
			raw[random.intRangeAtMost(usize, 0, raw.len - 1)] = 9;
		};
		const es = try candidates(a, raw);
		var p: Prices = undefined;
		for (&p.ll) |*v| v.* = @floatFromInt(random.intRangeAtMost(u32, 1, 15));
		for (&p.dist) |*v| v.* = @floatFromInt(random.intRangeAtMost(u32, 1, 15));
		const expected = try parseReference(a, raw, es, p);
		const actual = try parse(a, es, p);
		try std.testing.expectEqual(expected.predicted, actual.predicted);
		try std.testing.expectEqualDeep(expected.tokens, actual.tokens);
	}
}

test "integer relaxation matches the scalar DP across data shapes and prices" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	var prng = std.Random.DefaultPrng.init(0x7072756e65);
	const random = prng.random();
	var raw: [6000]u8 = undefined;
	for (0..96) |trial| {
		_ = arena.reset(.retain_capacity);
		const a = arena.allocator();
		const n = random.intRangeAtMost(usize, 600, raw.len);
		const data = raw[0..n];
		// Long matches that persist from one position to the next are where
		// the previous position's offers decide most of this one's.
		switch (trial % 4) {
			0 => {
				const row = random.intRangeAtMost(usize, 3, 400);
				for (data, 0..) |*v, k| {
					const above: u8 = if (k >= row) data[k - row] else 0;
					v.* = if (k % row == 0) random.intRangeAtMost(u8, 0, 3) else if (random.intRangeAtMost(u32, 0, 40) == 0) random.intRangeAtMost(u8, 0, 2) else above;
				}
			},
			1 => for (data, 0..) |*v, k| {
				v.* = @intCast((k / random.intRangeAtMost(usize, 1, 300)) % 3);
			},
			2 => {
				const period = random.intRangeAtMost(usize, 1, 90);
				for (data, 0..) |*v, k| v.* = @intCast((k % period) % 5 + if (random.intRangeAtMost(u32, 0, 200) == 0) @as(usize, 9) else 0);
			},
			else => for (data) |*v| {
				v.* = random.intRangeAtMost(u8, 0, 2);
			},
		}
		const es = try candidates(a, data);
		var p: Prices = undefined;
		// Code-length-like, flat, wide with negatives, and long lengths cheap.
		const kind = trial / 4 % 4;
		for (&p.ll, 0..) |*v, sym| v.* = @floatFromInt(switch (kind) {
			0 => random.intRangeAtMost(i32, 1, 15),
			1 => 8,
			2 => random.intRangeAtMost(i32, -20, 60),
			else => if (sym > 270) random.intRangeAtMost(i32, 1, 3) else random.intRangeAtMost(i32, 6, 15),
		});
		for (&p.dist) |*v| v.* = @floatFromInt(switch (kind) {
			0 => random.intRangeAtMost(i32, 1, 15),
			1 => 5,
			2 => random.intRangeAtMost(i32, -10, 40),
			else => random.intRangeAtMost(i32, 1, 9),
		});
		try std.testing.expect(integerPrices(p, data.len) != null);
		const expected = try parseReference(a, data, es, p);
		const actual = try parse(a, es, p);
		try std.testing.expectEqual(expected.predicted, actual.predicted);
		try std.testing.expectEqualDeep(expected.tokens, actual.tokens);
	}
}

test "integer relaxation matches the scalar DP on arbitrary graphs, with and without class masks" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	var prng = std.Random.DefaultPrng.init(0x6772617068);
	const random = prng.random();
	for (0..300) |trial| {
		_ = arena.reset(.retain_capacity);
		const a = arena.allocator();
		// The DP reads only the graph, so edges need not be real matches.
		// Unlike the matcher's graphs these put full edges next to positions
		// with none and give any symbol any length; symbols still ascend, one
		// edge each, which is what the class masks describe.
		const raw = try a.alloc(u8, random.intRangeAtMost(usize, 40, 700));
		random.bytes(raw);
		const offsets = try a.alloc(u32, raw.len + 1);
		const classes = try a.alloc(Edges.Classes, raw.len);
		@memset(classes, .{ .present = 0, .full = 0 });
		var items: std.ArrayList(Edge) = .empty;
		const density = random.intRangeAtMost(u32, 0, 6);
		const fullness = random.intRangeAtMost(u32, 0, 3);
		for (0..raw.len) |i| {
			offsets[i] = @intCast(items.items.len);
			const limit = @min(@as(usize, common.MAX_MATCH_LENGTH), raw.len - i);
			if (limit < 3 or random.intRangeAtMost(u32, 0, density) == 0) continue;
			for (0..30) |class| {
				const low: usize = common.DIST_BASE[class];
				if (low > i or random.intRangeAtMost(u32, 0, 3) != 0) continue;
				const length = if (random.intRangeAtMost(u32, 0, fullness) == 0) limit else random.intRangeAtMost(usize, 3, limit);
				try items.append(a, .{ .distance = @intCast(random.intRangeAtMost(usize, low, @min(i, classEnd(class)))), .length = @intCast(length) });
				classes[i].present |= @as(u32, 1) << @intCast(class);
				if (length == limit) classes[i].full |= @as(u32, 1) << @intCast(class);
			}
		}
		offsets[raw.len] = @intCast(items.items.len);
		const program = try ir.Program.init(a, raw, &.{});
		var p: Prices = undefined;
		// Few distinct prices make ties between symbols common.
		const spread = ([_]i32{ 0, 1, 15, 60 })[trial % 4];
		for (&p.ll) |*v| v.* = @floatFromInt(random.intRangeAtMost(i32, if (trial % 8 >= 4) -spread else 1, spread + 1));
		for (&p.dist) |*v| v.* = @floatFromInt(random.intRangeAtMost(i32, if (trial % 8 >= 4) -spread else 1, spread + 1));
		try std.testing.expect(integerPrices(p, raw.len) != null);
		const plain: Edges = .{ .program = program, .offsets = offsets, .items = items.items, .cut_positions = 0 };
		var masked = plain;
		masked.classes = classes;
		const expected = try parseReference(a, raw, plain, p);
		for ([_]Edges{ plain, masked }) |es| {
			const actual = try parse(a, es, p);
			try std.testing.expectEqual(expected.predicted, actual.predicted);
			try std.testing.expectEqualDeep(expected.tokens, actual.tokens);
		}
	}
}

test "the matcher's class masks describe its edges" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var raw: [5000]u8 = undefined;
	for (&raw, 0..) |*v, k| v.* = @intCast((k % 97) % 5 + if (k % 211 == 0) @as(usize, 3) else 0);
	const es = try candidates(a, &raw);
	try std.testing.expectEqual(raw.len, es.classes.len);
	var full: usize = 0;
	for (es.classes, 0..) |classes, pos| {
		const limit = @min(@as(usize, common.MAX_MATCH_LENGTH), raw.len - pos);
		var present: u32 = 0;
		var filled: u32 = 0;
		var previous: usize = 0;
		for (es.at(pos), 0..) |e, at| {
			const class = common.distCodeTable[e.distance].code;
			try std.testing.expect(at == 0 or class > previous);
			previous = class;
			present |= @as(u32, 1) << @intCast(class);
			if (e.length == limit) filled |= @as(u32, 1) << @intCast(class);
		}
		try std.testing.expectEqual(present, classes.present);
		try std.testing.expectEqual(filled, classes.full);
		full += @popCount(filled);
	}
	try std.testing.expect(full > 1000);
}

test "integer relaxation is taken only for small whole-number prices" {
	var whole: Prices = undefined;
	for (&whole.ll, 0..) |*v, i| v.* = @floatFromInt(@as(i64, @intCast(i % 16)) - 2);
	for (&whole.dist, 0..) |*v, i| v.* = @floatFromInt(i % 14);
	const exact = integerPrices(whole, 1 << 20).?;
	for (whole.ll, exact.ll) |price, value| try std.testing.expectEqual(price, @as(f64, @floatFromInt(value)));
	for (whole.dist, exact.dist) |price, value| try std.testing.expectEqual(price, @as(f64, @floatFromInt(value)));
	// Path costs must stay inside i32 for every block length offered.
	try std.testing.expect(integerPrices(whole, (1 << 30) / (2 * 255 + 18)) == null);
	for ([_]f64{ 0.5, -0.25, 1e-13, 256, -256, 1e300 }) |odd| {
		var p = whole;
		p.ll[17] = odd;
		try std.testing.expect(integerPrices(p, 1000) == null);
		p = whole;
		p.dist[29] = odd;
		try std.testing.expect(integerPrices(p, 1000) == null);
	}
}

test "dominated DP intervals retain scalar updates and floating-point ties" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var raw: [420]u8 = undefined;
	for (&raw, 0..) |*v, i| v.* = @intCast((i % 51) % 7 + if (i % 59 == 0) @as(usize, 1) else 0);
	const es = try candidates(a, &raw);
	for (0..100) |trial| {
		var p: Prices = undefined;
		// Include negative prices, near-equal floats, decreasing distance
		// prices, and exactly equal costs; these must not reorder ties.
		// Every third trial has whole-number prices, negative ones among
		// them, and takes the integer relaxation.
		const jitter: f64 = ([_]f64{ 1e-13, 0.125, 0 })[trial % 3];
		try std.testing.expectEqual(trial % 3 == 2, integerPrices(p_probe: {
			var probe: Prices = undefined;
			for (&probe.ll, 0..) |*v, i| v.* = @as(f64, @floatFromInt(@as(i64, @intCast((i * 11 + trial) % 19)) - 3)) + jitter * @as(f64, @floatFromInt(i % 4));
			for (&probe.dist, 0..) |*v, i| v.* = @as(f64, @floatFromInt(@as(i64, @intCast((30 - i + trial * 3) % 15)) - 4)) + jitter * @as(f64, @floatFromInt(i % 3));
			break :p_probe probe;
		}, raw.len) != null);
		for (&p.ll, 0..) |*v, i| v.* = @as(f64, @floatFromInt(@as(i64, @intCast((i * 11 + trial) % 19)) - 3)) + jitter * @as(f64, @floatFromInt(i % 4));
		for (&p.dist, 0..) |*v, i| v.* = @as(f64, @floatFromInt(@as(i64, @intCast((30 - i + trial * 3) % 15)) - 4)) + jitter * @as(f64, @floatFromInt(i % 3));
		const expected = try parseReference(a, &raw, es, p);
		const actual = try parse(a, es, p);
		try std.testing.expectEqual(expected.predicted, actual.predicted);
		try std.testing.expectEqualDeep(expected.tokens, actual.tokens);
	}
}

fn parseReference(a: A, raw: []const u8, edges: Edges, p: Prices) !Parse {
	// Finite external scales may overflow the derived prices or path costs.
	for (p.ll) |price| if (!std.math.isFinite(price)) return error.NonFiniteCost;
	for (p.dist) |price| if (!std.math.isFinite(price)) return error.NonFiniteCost;
	const costs = try a.alloc(f64, raw.len + 1);
	@memset(costs, std.math.inf(f64));
	costs[0] = 0;
	const back = try a.alloc(Edge, raw.len + 1);
	var lp: [259]f64 = @splat(0);
	for (3..259) |n| lp[n] = p.ll[common.lenCodeTable[n].code] + @as(f64, @floatFromInt(common.lenCodeTable[n].extra));
	for (raw, 0..) |b, i| {
		const ci = costs[i];
		if (!std.math.isFinite(ci)) return error.NonFiniteCost;
		const lit = ci + p.ll[b];
		if (lit < costs[i + 1]) {
			costs[i + 1] = lit;
			back[i + 1] = .{ .length = 1, .distance = 0 };
		}
		for (edges.at(i)) |e| {
			const dc = common.distCodeTable[e.distance];
			const base = ci + p.dist[dc.code] + @as(f64, @floatFromInt(dc.extra));
			for (3..@as(usize, e.length) + 1) |n| {
				const cost = base + lp[n];
				if (cost < costs[i + n]) {
					costs[i + n] = cost;
					back[i + n] = .{ .length = @intCast(n), .distance = e.distance };
				}
			}
		}
	}
	const predicted = costs[raw.len] + p.ll[common.EOB];
	if (!std.math.isFinite(predicted)) return error.NonFiniteCost;
	var ts: std.ArrayList(Token) = .empty;
	var i = raw.len;
	while (i != 0) {
		const e = back[i];
		ensure(e.length > 0 and e.length <= i);
		try ts.append(a, if (e.distance == 0) .{ .lit = raw[i - 1] } else .{ .match = .{ .length = e.length, .distance = e.distance } });
		i -= e.length;
	}
	std.mem.reverse(Token, ts.items);
	return .{ .tokens = ts.items, .predicted = predicted };
}
