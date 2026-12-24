//! Raw DEFLATE re-encoding, bounded LZ77 reparsing and decoded-content verification.
//! Container framing and file policy live in the format modules.

const std = @import("std");
const builtin = @import("builtin");
const Crc32 = std.hash.crc.@"CRC-32/ISO-HDLC";
const common = @import("deflcommon.zig");
const deflasm = @import("deflasm.zig");
const reparse = @import("deflreparse.zig");
const ir = @import("deflir.zig");
const feedback = @import("deflfeedback.zig");
const encoding = @import("deflencoding.zig");
const freqToLengths = encoding.freqToLengths;
const dynBlockCost = encoding.bitCost;
const storedRegionCost = encoding.storedRegionCost;
const MAX_CL_SEQ = encoding.MAX_CL_SEQ;
const clHeaderBits = encoding.clHeaderBits;
const trim = encoding.trim;
const boundary = @import("deflboundary.zig");
pub const pool = @import("deflpool.zig");

const Block = deflasm.Block;
const Huff = deflasm.Huff;
const Token = deflasm.Token;
const ClEntry = deflasm.ClEntry;
const lenCodeTable = common.lenCodeTable;
const distCodeTable = common.distCodeTable;
const HCLEN_ORDER = common.HCLEN_ORDER;

// ── cost models ─────────────────────

const TIE_THRESHOLD: i64 = 5;
const MAX_NEAR_TIES: usize = 8;

/// Bound retained scratch capacity so one pathological block does not pin
/// memory for the rest of a file. Excess capacity is released at the next reset.
const SCRATCH_RETAIN_LIMIT: usize = 8 << 20;
/// The same for each arena a thread keeps between searches under a memory
/// budget. What it keeps is outside every reservation until its next search,
/// whose reservation has at least 12 MiB for it.
const IDLE_RETAIN_LIMIT: usize = 2 << 20;
const SCRATCH_RESET: std.heap.ArenaAllocator.ResetMode = .{ .retain_with_limit = SCRATCH_RETAIN_LIMIT };

/// Scratch for cost-only header builds in the leaf routines that reset it
/// after every build (`optDynamic`, `polishLengthsFromFreqs`,
/// `paddedHeaderOf`). One arena per thread, kept for the thread's life: an
/// arena made and destroyed per call was a mmap, a munmap and fresh page
/// faults each time, several per evaluated configuration (305,000 pairs and
/// 3.3 s of system time in a 29 s run on kennedy.xls after ECT). The users do
/// not nest; `acquire` panics if that changes, since a nested user's reset
/// would free the outer one's data. A thread that exits does not return what
/// its arena retains (at most `retain`): acceptable for the CLI's workers,
/// which live as long as the process, and something to revisit before the
/// library is called from short-lived threads.
const LeafScratch = struct {
	const retain: std.heap.ArenaAllocator.ResetMode = .{ .retain_with_limit = 256 << 10 };
	threadlocal var arena: std.heap.ArenaAllocator = .init(std.heap.page_allocator);
	threadlocal var busy: bool = false;

	fn acquire() *std.heap.ArenaAllocator {
		if (busy) @panic("leaf scratch users nested");
		busy = true;
		return &arena;
	}

	fn release() void {
		_ = arena.reset(retain);
		busy = false;
	}
};

const fixed_ll_bits = common.fixed_ll_lengths;

test "distance floor: built trees carry the configured codewords, inherited ones pass through" {
	var p: Polisher = .{};
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();

	// Only the single-symbol case changes; the filler takes the
	// lowest absent index and the used symbol is forced to one bit.
	var d: [30]u8 = @splat(0);
	d[5] = 3;
	encoding.applyFloor(&d, p.floor);
	try std.testing.expectEqual(@as(u8, 1), d[0]);
	try std.testing.expectEqual(@as(u8, 1), d[5]);
	try std.testing.expectEqual(@as(usize, 2), countNonzero(&d));
	d = @splat(0);
	d[0] = 1;
	encoding.applyFloor(&d, p.floor);
	try std.testing.expectEqual(@as(u8, 1), d[1]);
	d = @splat(0);
	d[3] = 1;
	d[7] = 1;
	encoding.applyFloor(&d, p.floor);
	try std.testing.expectEqual(@as(usize, 2), countNonzero(&d));
	try std.testing.expectEqual(@as(u8, 0), d[0]);
	d = @splat(0);
	encoding.applyFloor(&d, p.floor);
	try std.testing.expectEqual(@as(usize, 0), countNonzero(&d));
	for ([_]u8{ 0, 1 }) |level| {
		p.floor = level;
		d = @splat(0);
		d[5] = 1;
		encoding.applyFloor(&d, p.floor);
		try std.testing.expectEqual(@as(usize, 1), countNonzero(&d));
	}

	// Candidate sets per level and rebuilt trees.
	var lits: [48]Token = undefined;
	for (&lits, 0..) |*t, i| t.* = .{ .lit = @intCast(0x40 + i % 16) };
	var single: [52]Token = undefined;
	@memcpy(single[0..48], &lits);
	// Distance 5 is code 4: the level-2 filler at index 0 precedes a zero run,
	// so revoking it merges the run and pays (a trailing dead code's trim is
	// invisible to the structural screen).
	for (single[48..]) |*t| t.* = .{ .match = .{ .length = 3, .distance = 5 } };
	for ([_]u8{ 0, 1, 2 }) |level| {
		p.floor = level;
		const cands = encoding.emptyDistCandidates(p.floor);
		try std.testing.expectEqual(@as(usize, if (level == 0) 2 else 1), cands.len);
		for (cands) |c| try std.testing.expect(countNonzero(c) >= level);
		const m = (try p.encoder().complete(a, &lits, true, .{})).body.huff;
		try std.testing.expect(countNonzero(m.dist_lengths) >= level);
		try std.testing.expectEqual(@as(usize, if (level == 2) 2 else 1), m.dist_lengths.len);
		const s = (try p.encoder().complete(a, &single, true, .{})).body.huff;
		try std.testing.expectEqual(@as(usize, if (level == 2) 2 else 1), countNonzero(s.dist_lengths));
		try std.testing.expectEqual(@as(u8, 1), s.dist_lengths[4]);
		try std.testing.expectEqual(@as(u8, if (level == 2) 1 else 0), s.dist_lengths[0]);
		// The floor is a property of what we build, never of what we read.
		try std.testing.expect(satisfiesDistFloor(.{ .is_last = true, .body = .{ .huff = s } }, .{ .is_last = true, .body = .{ .stored = "x" } }, level));
	}
	p.floor = 2;
	const hazard = (try p.encoder().complete(a, &single, true, .{})).body.huff;
	var lone = [_]u8{1};
	var inherited = hazard;
	inherited.dist_lengths = &lone;
	const inherited_block: Block = .{ .is_last = true, .body = .{ .huff = inherited } };
	try std.testing.expect(!satisfiesDistFloor(inherited_block, .{ .is_last = true, .body = .{ .stored = "x" } }, 2));
	try std.testing.expect(satisfiesDistFloor(inherited_block, inherited_block, 2));
	try std.testing.expect(satisfiesDistFloor(.{ .is_last = true, .body = .{ .stored = "x" } }, inherited_block, 2));
	try std.testing.expect(satisfiesDistFloor(fixedHuffBlock(&single, true), inherited_block, 2));

	// The filler is a dead code. Under the floor the revoke is gated
	// and the polish keeps two codewords; without it the revoke pays.
	const floored = try polishLengths(p, a, hazard);
	if (floored) |r| try std.testing.expect(countNonzero(r.dist) >= 2);
	p.floor = 0;
	const revoked = (try polishLengths(p, a, hazard)).?;
	try std.testing.expectEqual(@as(usize, 1), countNonzero(revoked.dist));

	// Trailing zero lengths (HDIST padding) do not change the code, so a
	// re-padded input tree is still inherited; a moved codeword is not.
	var d_padded_empty = [_]u8{ 0, 0 };
	var d_empty = [_]u8{0};
	var d_padded_lone = [_]u8{ 0, 0, 1, 0, 0 };
	var d_lone_at_2 = [_]u8{ 0, 0, 1 };
	var d_lone_at_1 = [_]u8{ 0, 1 };
	var padded_empty = inherited;
	padded_empty.dist_lengths = &d_padded_empty;
	var empty = inherited;
	empty.dist_lengths = &d_empty;
	var padded_lone = inherited;
	padded_lone.dist_lengths = &d_padded_lone;
	var lone_at_2 = inherited;
	lone_at_2.dist_lengths = &d_lone_at_2;
	var lone_at_1 = inherited;
	lone_at_1.dist_lengths = &d_lone_at_1;
	const block = struct {
		fn of(h: Huff) Block {
			return .{ .is_last = true, .body = .{ .huff = h } };
		}
	}.of;
	try std.testing.expect(satisfiesDistFloor(block(empty), block(padded_empty), 2));
	try std.testing.expect(satisfiesDistFloor(block(padded_empty), block(empty), 2));
	try std.testing.expect(satisfiesDistFloor(block(lone_at_2), block(padded_lone), 2));
	try std.testing.expect(!satisfiesDistFloor(block(lone_at_1), block(padded_lone), 2));
	try std.testing.expect(!satisfiesDistFloor(block(empty), block(lone_at_2), 1));
}

test "distance floor: a re-padded inherited empty tree is the floor-free answer" {
	// Fuzz-minimized: one dynamic block of literals whose
	// empty distance tree is sent with HDIST 2. Without reparsing, the
	// searches keep the empty tree at HDIST 1, which is the input's own code
	// and therefore inherited: the result must equal the floor-free one.
	const input = [_]u8{
		0x05, 0xc1, 0xd1, 0x09, 0x80, 0x40, 0x0c, 0x44, 0xc1, 0x56, 0x5e, 0x01,
		0x62, 0x1f, 0x96, 0x71, 0x62, 0xce, 0xcb, 0xc7, 0x11, 0x70, 0x17, 0xd2,
		0xbe, 0x30, 0xc9, 0x30, 0x30, 0xb9, 0x30, 0x30, 0x30, 0x30, 0x30, 0x4d,
		0x3a, 0xd4, 0x3e, 0xf9, 0x01,
	};
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();

	for ([_]bool{ false, true }) |reparse_on| {
		const free = try optimizeDeflateBytes(.{ .reparse = reparse_on, .min_dist_codes = 0 }, a, &input);
		const floored = try optimizeDeflateBytes(.{ .reparse = reparse_on, .min_dist_codes = 2 }, a, &input);
		try std.testing.expect(inflateEql(&input, floored));
		try std.testing.expectEqualSlices(u8, free, floored);
	}
}

fn countNonzero(lengths: []const u8) usize {
	var n: usize = 0;
	for (lengths) |l| {
		if (l != 0) n += 1;
	}
	return n;
}

test "optimizer memo: tree polish counts, nulls, ownership and mode" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var memo = try OptimizerMemo.init(std.testing.allocator, 1);
	defer memo.deinit();

	var p: Polisher = .{};
	var tokens: [64]Token = @splat(.{ .lit = 65 });
	tokens[0] = .{ .lit = 66 };
	// Deliberately give the rare literal the shortest code.
	var seed_ll: [common.EOB + 1]u8 = @splat(0);
	seed_ll[65] = 2;
	seed_ll[66] = 1;
	seed_ll[common.EOB] = 2;
	var seed_dist = [_]u8{1};
	var saw_result = false;
	for ([_]bool{ false, true }) |t24| {
		p.extra_seeds = t24;

		for (1..4) |n| {
			var h = fixedHuffBlock(tokens[0 .. n * 20], true).body.huff;
			h.ll_lengths = &seed_ll;
			h.dist_lengths = &seed_dist;
			const expected = try polishLengths(p, a, h);
			p.memo = &memo;
			const misses = memo.polish_misses;
			const first = try polishLengths(p, a, h);
			try std.testing.expectEqual(misses + 1, memo.polish_misses);
			try std.testing.expectEqualDeep(expected, first);
			if (first) |r| {
				saw_result = true;
				r.ll[0] +%= 1;
			}
			const hits = memo.polish_hits;
			try std.testing.expectEqualDeep(expected, try polishLengths(p, a, h));
			try std.testing.expectEqual(hits + 1, memo.polish_hits);
			// Reordering literals preserves the memoized subproblem.
			std.mem.swap(Token, &tokens[0], &tokens[1]);
			try std.testing.expectEqualDeep(expected, try polishLengths(p, a, h));
			try std.testing.expectEqual(hits + 2, memo.polish_hits);
			std.mem.swap(Token, &tokens[0], &tokens[1]);
			p.memo = null;
		}
	}
	try std.testing.expect(saw_result);
	p.extra_seeds = false;
	// A minimal two-symbol tree has no profitable polish. Null is reusable.
	var ll: [common.EOB + 1]u8 = @splat(0);
	ll[65] = 1;
	ll[common.EOB] = 1;
	var dist = [_]u8{1};
	var h = fixedHuffBlock(tokens[1..2], true).body.huff;
	h.ll_lengths = &ll;
	h.dist_lengths = &dist;
	p.memo = &memo;
	try std.testing.expectEqual(@as(?PolishResult, null), try polishLengths(p, a, h));
	const hits = memo.polish_hits;
	try std.testing.expectEqual(@as(?PolishResult, null), try polishLengths(p, a, h));
	try std.testing.expectEqual(hits + 1, memo.polish_hits);
	const misses = memo.polish_misses;
	p.extra_seeds = true;

	_ = try polishLengths(p, a, h);
	try std.testing.expectEqual(misses + 1, memo.polish_misses);
}

const ClModel = encoding.Header;

/// Optional research override. Null selects the bounded production policy;
/// a session with zero evaluations selects the reparse search without
/// completion feedback.
pub const FeedbackSession = feedback.Session;
// ── Exploration read grade ───────────────

/// Grade of the read that the reparse walk and feedback controller apply to
/// each exploration candidate. `full` is production: the fast portfolio closed
/// under restart (`optimizeBlockFast`). `single` is one classic configuration
/// pass. `assemble` is the materialized block's own exact cost, no polishing.
/// A candidate whose cheap cost is within `margin` bits of the record, or
/// the walk's round winner when `winner_always`, is re-read at full grade
/// before comparison. That read closes the fast portfolio, not the full
/// production reparse/feedback search. Default: production.
pub const ExploreRead = struct {
	pub const Grade = enum(u8) { full = 0, single = 1, assemble = 2 };
	grade: Grade = .full,
	/// Grade for the feedback controller's completions; null follows `grade`.
	feedback_grade: ?Grade = null,
	margin: i64 = 0,
	winner_always: bool = false,
	/// Under `full`, also read each walk variant at the cheaper grades and
	/// count whether they rank the round's two variants the same way.
	measure_agreement: bool = false,
};
pub const ExploreStats = struct {
	frontier_steps: usize = 0, frontier_states: usize = 0,
	frontier_limited: usize = 0, frontier_exhausted: usize = 0,
	/// Largest `BlockSearch.retained` of any one block: a maximum, not a sum.
	peak_search_bytes: usize = 0,
	/// Block searches whose extended work ended at `Options.search_memory`
	/// or on `Options.memory_pressure`.
	memory_stops: usize = 0,
	/// Block searches whose fixed-code parse (`BlockSearch.fixedParse`)
	/// became the record.
	fixed_parse_records: usize = 0,
	/// Records made by `BlockSearch.uniformDistance`.
	uniform_dist_records: usize = 0,
	/// Records made by `BlockSearch.fixedAsDynamic`.
	fixed_as_dynamic_records: usize = 0,
	/// Blocks whose `Options.multi_start` result came from the all-literal
	/// start, and from the fixed-parse start.
	multi_start_literal: usize = 0,
	multi_start_fixed: usize = 0,
	reads: [3]usize = .{ 0, 0, 0 },
	hits: [3]usize = .{ 0, 0, 0 },
	confirms: usize = 0,
	confirm_gains: usize = 0,
	rounds: usize = 0,
	full_ties: usize = 0,
	agree: [3]usize = .{ 0, 0, 0 },
	disagree: [3]usize = .{ 0, 0, 0 },

	/// Add the counters of searches that ran elsewhere, as if they had run on
	/// this accumulator: sums, except the peak, which is a maximum.
	pub fn merge(self: *ExploreStats, other: ExploreStats) void {
		const info = @typeInfo(ExploreStats).@"struct";
		inline for (info.field_names, info.field_types) |name, field_type| {
			const mine = &@field(self, name);
			const theirs = @field(other, name);
			if (comptime std.mem.eql(u8, name, "peak_search_bytes")) {
				mine.* = @max(mine.*, theirs);
			} else if (field_type == usize) {
				mine.* += theirs;
			} else for (mine, theirs) |*m, t| {
				m.* += t;
			}
		}
	}
};
pub const FeedbackOrder = feedback.Order;
/// Completion ordering and admission policy; defaults bound the production search.
pub const FeedbackPolicy = struct { order: FeedbackOrder = .creation, cheap_contexts: bool = false };
/// Exact tree, sweep, token-portfolio and encoded-read memos for related streams.
/// Direct-mapped slots bound storage and compare the full key after hashing;
/// collisions affect speed only. Results are copied to the caller's allocator.
/// A caller-owned memo may be reused across calls, but not concurrently.
pub const OptimizerMemo = struct {
	const SweepKind = enum(u8) { section, structural };
	const SweepSlot = struct {
		valid: bool = false,
		len: u16 = 0,
		kind: SweepKind = .section,
		grant_cap: usize = 0,
		min_codes: usize = 0,
		lengths: [288]u8 = undefined,
		freqs: [288]u32 = undefined,
		prices: [19]i64 = undefined,
		output: [288]u8 = undefined,
		result: PolishPassResult = undefined,

		fn replay(self: *const SweepSlot, kind: SweepKind, seq: []u8, freqs: []const u32, prices: *const [19]i64, grant_cap: usize, min_codes: usize) ?PolishPassResult {
			if (!self.valid or self.len != seq.len or self.kind != kind or self.grant_cap != grant_cap or self.min_codes != min_codes or
				!std.mem.eql(u8, self.lengths[0..self.len], seq) or
				!std.mem.eql(u32, self.freqs[0..self.len], freqs) or
				!std.mem.eql(i64, &self.prices, prices)) return null;
			@memcpy(seq, self.output[0..self.len]);
			return self.result;
		}

		fn save(self: *SweepSlot, kind: SweepKind, input: []const u8, freqs: []const u32, prices: *const [19]i64, grant_cap: usize, min_codes: usize, output: []const u8, result: PolishPassResult) void {
			std.debug.assert(input.len == output.len and input.len == freqs.len);
			self.* = .{ .valid = true, .len = @intCast(input.len), .kind = kind, .grant_cap = grant_cap, .min_codes = min_codes,
				.prices = prices.*, .result = result };
			@memcpy(self.lengths[0..input.len], input);
			@memcpy(self.freqs[0..input.len], freqs);
			@memcpy(self.output[0..output.len], output);
		}
	};
	const StreamSlot = struct {
		arena: std.heap.ArenaAllocator,
		valid: bool = false,
		flags: u8 = 0,
		key: []const u64 = &.{},
		raw: []const u8 = &.{},
		portfolio: StreamPortfolio = undefined,
	};
	const PolishSlot = struct {
		valid: bool = false,
		ll_len: u16 = 0,
		dist_len: u16 = 0,
		t24: bool = false,
		floor: u8 = 0,
		lengths: [320]u8 = undefined,
		freqs: [320]u32 = undefined,
		result_ll_len: u16 = 0, // zero denotes a cached null result
		result_dist_len: u16 = 0,
		result: [320]u8 = undefined,
	};
	allocator: std.mem.Allocator,
	encoding: encoding.Memo,
	polish_slots: encoding.LazySlots(PolishSlot),
	stream_slots: []StreamSlot,
	sweep_slots: encoding.LazySlots(SweepSlot),
	projection: [3]ProjectionMemo,
	polish_hits: u64 = 0,
	polish_misses: u64 = 0,
	portfolio_enabled: bool = true,
	portfolio_hits: u64 = 0,
	portfolio_misses: u64 = 0,
	sweep_hits: u64 = 0,
	sweep_misses: u64 = 0,

	pub fn init(allocator: std.mem.Allocator, capacity: usize) !OptimizerMemo {
		if (capacity == 0) return error.InvalidCapacity;
		var headers = try encoding.Memo.init(allocator, capacity);
		errdefer headers.deinit();
		const stream_slots = try allocator.alloc(StreamSlot, @min(capacity, 16));
		for (stream_slots) |*entry| entry.* = .{ .arena = std.heap.ArenaAllocator.init(allocator) };
		const polish_slots: encoding.LazySlots(PolishSlot) = .init(allocator, capacity);
		const sweep_slots: encoding.LazySlots(SweepSlot) = .init(allocator, @min(capacity, 1024));
		return .{ .allocator = allocator, .encoding = headers, .polish_slots = polish_slots, .stream_slots = stream_slots, .sweep_slots = sweep_slots,
			.projection = @splat(.{ .inputs = std.heap.ArenaAllocator.init(allocator), .arena = std.heap.ArenaAllocator.init(allocator) }) };
	}

	pub fn deinit(self: *OptimizerMemo) void {
		self.encoding.deinit();
		self.polish_slots.deinit();
		for (self.stream_slots) |*entry| entry.arena.deinit();
		self.allocator.free(self.stream_slots);
		self.sweep_slots.deinit();
		for (&self.projection) |*projection| projection.deinit();
		self.* = undefined;
	}

	pub fn storageBytes(self: *const OptimizerMemo) usize {
		var bytes = self.encoding.storageBytes() + self.polish_slots.storageBytes() + self.stream_slots.len * @sizeOf(StreamSlot) + self.sweep_slots.storageBytes();
		for (self.stream_slots) |entry| bytes += entry.arena.queryCapacity();
		for (&self.projection) |*projection| bytes += projection.inputs.queryCapacity() + projection.arena.queryCapacity();
		return bytes;
	}

	fn sweepSlot(self: *OptimizerMemo, kind: SweepKind, seq: []const u8, freqs: []const u32, prices: *const [19]i64, grant_cap: usize, min_codes: usize) ?*SweepSlot {
		var hash = std.hash.Wyhash.init(@intFromEnum(kind));
		hash.update(std.mem.asBytes(&grant_cap));
		hash.update(std.mem.asBytes(&min_codes));
		hash.update(seq);
		hash.update(std.mem.sliceAsBytes(freqs));
		hash.update(std.mem.asBytes(prices));
		return self.sweep_slots.at(hash.final());
	}

	fn polishSlot(self: *OptimizerMemo, builder: encoding.Builder, ll: []const u8, dist: []const u8, llf: []const u32, df: []const u32) ?*PolishSlot {
		var hash = std.hash.Wyhash.init(0);
		hash.update(&.{ @intCast(ll.len & 255), @intCast(ll.len >> 8), @intCast(dist.len), @intFromBool(builder.extra_seeds), builder.floor });
		hash.update(ll);
		hash.update(dist);
		hash.update(std.mem.sliceAsBytes(llf));
		hash.update(std.mem.sliceAsBytes(df));
		return self.polish_slots.at(hash.final());
	}
};

/// Inputs to token/tree polishing, independent of reparse and boundary policy.
const Polisher = struct {
	floor: u8 = 2,
	extra_seeds: bool = false,
	memo: ?*OptimizerMemo = null,
	offset: u3 = 0,
	/// Whether `optimizeBlockCfg` zero-pads its winner (`Options.padding`).
	pad: bool = true,
	/// `BlockSearch.stored_in_reach` of the search this polisher works for;
	/// null outside a block search, where nothing is recorded.
	stored_in_reach: ?*bool = null,

	fn encoder(p: Polisher) encoding.Builder {
		return .{ .floor = p.floor, .extra_seeds = p.extra_seeds,
			.memo = if (p.memo) |m| &m.encoding else null };
	}
};

const ClCost = struct { header_bits: i64, cl_lengths: [19]u8 };

/// Run the full CL builder in resettable scratch and retain only costs
/// and CL lengths. Callers that do not emit entries need no retained allocation.
fn buildClCost(p: Polisher, scratch: *std.heap.ArenaAllocator, ll_lengths: []const u8, dist_lengths: []const u8) !ClCost {
	defer _ = scratch.reset(SCRATCH_RESET);
	const built = try p.encoder().header(scratch.allocator(), ll_lengths, dist_lengths, .full);
	return .{ .header_bits = built.header_bits, .cl_lengths = built.cl_lengths };
}

fn fixedCost(tokens: []const Token, preserve_encoding: bool) i64 {
	var bits: i64 = 3 + fixed_ll_bits[common.EOB];
	for (tokens) |tok| {
		switch (tok) {
			.lit => |b| bits += fixed_ll_bits[b],
			.match => |m| {
				const lc = if (preserve_encoding and m.original_alt258 and m.length == common.MAX_MATCH_LENGTH)
					lenCodeTable[common.MAX_MATCH_LENGTH - 1] // symbol 284 + five extra bits
				else lenCodeTable[m.length];
				const dc = distCodeTable[m.distance];
				bits += @as(i64, fixed_ll_bits[lc.code]) + lc.extra + 5 + dc.extra;
			},
		}
	}
	return bits;
}

/// Fixed-Huffman cost of a fully-literal block. raw_freq[b] = count of byte b.
fn fixAllLitsCost(raw_freq: []const u32) i64 {
	var bits: i64 = 3 + fixed_ll_bits[common.EOB];
	for (raw_freq, 0..) |c, b| {
		if (c > 0) bits += @as(i64, c) * fixed_ll_bits[b];
	}
	return bits;
}


fn storedCost(offset: u3, raw: []const u8) i64 {
	// The block search retains physical blocks. Large raw regions are lowered
	// by the stream emitter, then their new boundaries get ordinary search.
	if (raw.len > 65535) return std.math.maxInt(i64);
	return storedRegionCost(raw.len, offset);
}

// ── match precompute ───────────────────────

const ByteCount = struct { byte: u16, count: u32 };

const MatchInfo = struct {
	tok_index: usize,
	lits: []const u8,
	lc: u16, // length code 257..285
	xn: u3,
	dc: u16, // distance code 0..29
	dn: u4,
	hist: []const ByteCount,
};

const Precomp = struct {
	tokens: []const Token,
	matches: []const MatchInfo,
	base_ll_freq: [286]u32,
	raw: []const u8,
};

fn precomputeMatchLits(alloc: std.mem.Allocator, tokens: []const Token, program: ir.Program) !Precomp {
	var nmatches: usize = 0;
	for (tokens) |tok| if (tok == .match) { nmatches += 1; };
	var pos: usize = 0;

	const matches = try alloc.alloc(MatchInfo, nmatches);
	var mi: usize = 0;
	var base_ll_freq: [286]u32 = @splat(0);

	// Reuse a histogram that the emit pass clears as it visits entries.
	// Per-match work is proportional to match length, not alphabet size.
	var cnt: [256]u32 = @splat(0);

	for (tokens, 0..) |tok, i| {
		if (!program.accepts(pos, tok)) @panic("candidate instruction changed program output");
		switch (tok) {
			.lit => |b| {
				pos += 1;
				base_ll_freq[b] += 1;
			},
			.match => |m| {
				const dist = m.distance;
				const length = m.length;
				const lits = (ir.Span{ .start = pos, .length = length }).bytes(program);
				pos += length;

				// Sparse histogram in first-appearance order (order is
				// irrelevant downstream: every consumer sums over it). Track
				// the distinct bytes while counting so matched output is
				// scanned once, not once to count and again to discover the
				// first occurrence of each byte.
				var byte_buf: [256]u8 = undefined;
				var nhist: usize = 0;
				for (lits) |b| {
					if (cnt[b] == 0) {
						byte_buf[nhist] = b;
						nhist += 1;
					}
					cnt[b] += 1;
				}
				var hist_buf: [256]ByteCount = undefined;
				for (byte_buf[0..nhist], 0..) |b, j| {
					hist_buf[j] = .{ .byte = b, .count = cnt[b] };
					cnt[b] = 0; // re-zero for the next match
				}
				const hist = try alloc.dupe(ByteCount, hist_buf[0..nhist]);
				matches[mi] = .{
					.tok_index = i,
					.lits = lits,
					.lc = lenCodeTable[length].code,
					.xn = lenCodeTable[length].extra,
					.dc = distCodeTable[dist].code,
					.dn = distCodeTable[dist].extra,
					.hist = hist,
				};
				mi += 1;
			},
		}
	}
	if (pos != program.raw().len) @panic("candidate changed program length");
	std.debug.assert(mi == nmatches);
	if (base_ll_freq[common.EOB] == 0) base_ll_freq[common.EOB] = 1;
	return .{
		.tokens = tokens,
		.matches = matches,
		.base_ll_freq = base_ll_freq,
		.raw = program.raw(),
	};
}

// ── per-type optimizers ─────────────────────────────────────────────────────

fn applyExpansions(
	alloc: std.mem.Allocator,
	orig_tokens: []const Token,
	matches: []const MatchInfo,
	expanded: []const bool,
) ![]Token {
	// Exact output size: each expanded match trades 1 token for m.length lits.
	var total: usize = orig_tokens.len;
	for (matches, 0..) |mi, k| {
		if (expanded[k]) total += mi.lits.len - 1;
	}
	var out: std.ArrayList(Token) = .empty;
	try out.ensureTotalCapacity(alloc, total);
	var m: usize = 0;
	for (orig_tokens, 0..) |tok, i| {
		if (m < matches.len and matches[m].tok_index == i) {
			if (expanded[m]) {
				for (matches[m].lits) |b| out.appendAssumeCapacity(.{ .lit = b });
			} else {
				out.appendAssumeCapacity(tok);
			}
			m += 1;
		} else {
			out.appendAssumeCapacity(tok);
		}
	}
	std.debug.assert(out.items.len == total);
	return out.items;
}

const FixedResult = struct { tokens: []Token, cost: i64 };

fn optFixed(alloc: std.mem.Allocator, orig_tokens: []const Token, matches: []const MatchInfo) !FixedResult {
	var out: std.ArrayList(Token) = .empty;
	var bits: i64 = 3 + fixed_ll_bits[common.EOB];
	var m: usize = 0;
	for (orig_tokens, 0..) |tok, i| {
		if (m < matches.len and matches[m].tok_index == i) {
			const mi = matches[m];
			m += 1;
			const mc: i64 = @as(i64, fixed_ll_bits[mi.lc]) + mi.xn + 5 + mi.dn;
			var lc_cost: i64 = 0;
			for (mi.lits) |b| lc_cost += fixed_ll_bits[b];
			if (lc_cost <= mc) {
				for (mi.lits) |b| try out.append(alloc, .{ .lit = b });
				bits += lc_cost;
			} else {
				try out.append(alloc, tok);
				bits += mc;
			}
		} else {
			try out.append(alloc, tok);
			bits += fixed_ll_bits[tok.lit];
		}
	}
	return .{ .tokens = out.items, .cost = bits };
}

fn expandMatch(ll_freq: []u32, dist_freq: []u32, kept_extra: *i64, mi: MatchInfo, drop_258: bool) void {
	if (drop_258 and mi.lc == 285) {
		// length-258 with symbol 285 omitted lives at 284 (+5 extra), not 285.
		ll_freq[284] -= 1;
		kept_extra.* -= 5 + @as(i64, mi.dn);
	} else {
		ll_freq[mi.lc] -= 1;
		kept_extra.* -= @as(i64, mi.xn) + @as(i64, mi.dn);
	}
	dist_freq[mi.dc] -= 1;
	for (mi.hist) |hc| ll_freq[hc.byte] += hc.count;
}

// Prices are frozen for a whole round, even as its frequency counts change.
const ExpansionPrices = struct { ll: [286]u8, dist: [30]u8 };
fn expansionPrices(floor: u8, ll_freq: *const [286]u32, dist_freq: *const [30]u32) ExpansionPrices {
	var prices: ExpansionPrices = .{ .ll = undefined, .dist = @splat(0) };
	freqToLengths(ll_freq, 15, &prices.ll);
	var any_dist = false;
	for (dist_freq) |f| if (f > 0) { any_dist = true; };
	if (any_dist) {
		freqToLengths(dist_freq, 15, &prices.dist);
		encoding.applyFloor(&prices.dist, floor);
	}
	// These are generated trees; encoding supplied trees still validates them.
	std.debug.assert(common.HuffEnc(288).build(&prices.ll) != null);
	std.debug.assert(common.HuffEnc(32).build(&prices.dist) != null);
	for (&prices.ll) |*l| if (l.* == 0) { l.* = 15; };
	for (&prices.dist) |*l| if (l.* == 0) { l.* = 15; };
	return prices;
}

const NearTie = struct { idx: usize, delta: i64 };

fn optDynamic(
	p: Polisher,
	alloc: std.mem.Allocator,
	orig_tokens: []const Token,
	matches: []const MatchInfo,
	base_ll_freq: [286]u32,
	drop_258: bool,
	cl_model: ClModel,
) ![]Token {
	const expanded = try alloc.alloc(bool, matches.len);
	@memset(expanded, false);

	// Reset temporary Huffman and CL-builder allocations after each cost
	// evaluation. Branch-and-bound can evaluate up to 2^8 subsets per round.
	const cost_scratch = LeafScratch.acquire();
	defer LeafScratch.release();

	var ll_freq: [286]u32 = base_ll_freq;
	var dist_freq: [30]u32 = @splat(0);
	var kept_extra: i64 = 0;
	for (matches) |mi| {
		if (drop_258 and mi.lc == 285) {
			// With symbol 285 omitted, length-258 routes through 284+5+31, not 285.
			ll_freq[284] += 1;
			kept_extra += 5 + @as(i64, mi.dn);
		} else {
			ll_freq[mi.lc] += 1;
			kept_extra += @as(i64, mi.xn) + @as(i64, mi.dn);
		}
		dist_freq[mi.dc] += 1;
	}
	if (drop_258) ll_freq[285] = 0; // never let 285 enter the table

	while (true) {
		const prices = expansionPrices(p.floor, &ll_freq, &dist_freq);
		var greedy = false;
		var near_ties: std.ArrayList(NearTie) = .empty;

		for (matches, 0..) |mi, idx| {
			if (expanded[idx]) continue;
			var ll_b: i64 = undefined;
			var m_extra: i64 = undefined;
			if (drop_258 and mi.lc == 285) {
				ll_b = prices.ll[284];
				m_extra = 5;
			} else {
				ll_b = prices.ll[mi.lc];
				m_extra = mi.xn;
			}
			const d_b: i64 = prices.dist[mi.dc];
			const mc: i64 = ll_b + m_extra + d_b + mi.dn;
			var lc_cost: i64 = 0;
			for (mi.hist) |hc| lc_cost += @as(i64, hc.count) * prices.ll[hc.byte];
			const delta = mc - lc_cost;
			if (delta > TIE_THRESHOLD) {
				expandMatch(&ll_freq, &dist_freq, &kept_extra, mi, drop_258);
				expanded[idx] = true;
				greedy = true;
			} else if (delta >= -TIE_THRESHOLD) {
				try near_ties.append(alloc, .{ .idx = idx, .delta = delta });
			}
		}

		if (greedy) continue;
		if (near_ties.items.len == 0) break;

		if (near_ties.items.len > MAX_NEAR_TIES) {
			var any = false;
			for (near_ties.items) |nt| {
				if (nt.delta >= 0) {
					expandMatch(&ll_freq, &dist_freq, &kept_extra, matches[nt.idx], drop_258);
					expanded[nt.idx] = true;
					any = true;
				}
			}
			if (any) continue;
			break;
		}

		// Branch & bound over 2^k near-tie subsets (first strictly-better wins).
		const k = near_ties.items.len;
		// Use greedy CL costs during search. Their overestimates can drive the
		// expansion loop past states where the exact-cost search stops. The
		// selected encoding is always costed exactly before acceptance.
		const baseline = try p.encoder().costFromFreqs(cost_scratch.allocator(), &ll_freq, &dist_freq, kept_extra, cl_model);
		_ = cost_scratch.reset(SCRATCH_RESET);
		var best_cost = baseline;
		var best_mask: usize = 0;
		var mask: usize = 1;
		while (mask < (@as(usize, 1) << @intCast(k))) : (mask += 1) {
			var ll_f: [286]u32 = ll_freq;
			var dist_f: [30]u32 = dist_freq;
			var extra = kept_extra;
			var j: usize = 0;
			while (j < k) : (j += 1) {
				if ((mask >> @intCast(j)) & 1 == 1) {
					expandMatch(&ll_f, &dist_f, &extra, matches[near_ties.items[j].idx], drop_258);
				}
			}
			const cost = try p.encoder().costFromFreqs(cost_scratch.allocator(), &ll_f, &dist_f, extra, cl_model);
			_ = cost_scratch.reset(SCRATCH_RESET);
			if (cost < best_cost) {
				best_cost = cost;
				best_mask = mask;
			}
		}
		if (best_mask != 0) {
			var j: usize = 0;
			while (j < k) : (j += 1) {
				if ((best_mask >> @intCast(j)) & 1 == 1) {
					const idx = near_ties.items[j].idx;
					expandMatch(&ll_freq, &dist_freq, &kept_extra, matches[idx], drop_258);
					expanded[idx] = true;
				}
			}
			continue;
		}
		break;
	}

	return applyExpansions(alloc, orig_tokens, matches, expanded);
}

const BIDIR_MAX_ROUNDS = 100;

// Bidirectional batch greedy: optDynamic's
// greedy loop with an UN-EXPAND direction, no tie window, no B&B, no drop-258
// routing. Monotone batch expansion can overshoot (all deltas priced under
// the pre-batch tree); here every match is re-priced each round and moved
// strictly-profitably in either direction, bounded by BIDIR_MAX_ROUNDS
// to stop oscillation. One more candidate stream
// for optimizeBlock's exact compare.
fn optDynamicBidir(
	p: Polisher,
	alloc: std.mem.Allocator,
	orig_tokens: []const Token,
	matches: []const MatchInfo,
	base_ll_freq: [286]u32,
) ![]Token {
	const expanded = try alloc.alloc(bool, matches.len);
	@memset(expanded, false);

	var ll_freq: [286]u32 = base_ll_freq;
	var dist_freq: [30]u32 = @splat(0);
	for (matches) |mi| {
		ll_freq[mi.lc] += 1;
		dist_freq[mi.dc] += 1;
	}

	var round: usize = 0;
	while (round < BIDIR_MAX_ROUNDS) : (round += 1) {
		const prices = expansionPrices(p.floor, &ll_freq, &dist_freq);
		var changed = false;
		for (matches, 0..) |mi, idx| {
			const ll_b: i64 = prices.ll[mi.lc];
			const d_b: i64 = prices.dist[mi.dc];
			const mc: i64 = ll_b + mi.xn + d_b + mi.dn;
			var lc_cost: i64 = 0;
			for (mi.hist) |hc| lc_cost += @as(i64, hc.count) * prices.ll[hc.byte];
			if (expanded[idx]) {
				if (mc >= lc_cost) continue;
				ll_freq[mi.lc] += 1;
				dist_freq[mi.dc] += 1;
				for (mi.hist) |hc| ll_freq[hc.byte] -= hc.count;
			} else {
				if (lc_cost >= mc) continue;
				ll_freq[mi.lc] -= 1;
				dist_freq[mi.dc] -= 1;
				for (mi.hist) |hc| ll_freq[hc.byte] += hc.count;
			}
			expanded[idx] = !expanded[idx];
			changed = true;
		}
		if (!changed) break;
	}
	return applyExpansions(alloc, orig_tokens, matches, expanded);
}

// Block optimization

// Payload-tied tree polishing: deterministic first-improvement moves
// (pairwise swaps and same-depth triples) preserving the Kraft sum.
// Screen with incremental greedy-RLE costs, confirm with the exact RLE DP
// under the same CL tree, and snapshot each sweep under buildCl.

const POLISH_MAX_SWEEPS = 12;
const POLISH_TRIPLE_SYMS = 12;
const POLISH_TRIPLE_CAP = 400;
const POLISH_PROMOTE_CANDS = 8;
const POLISH_DEMOTE_SYMS = 24;
const KRAFT_FULL: i64 = 1 << 15; // Kraft sum of a complete code, 2^-15 units

fn polishClCosts(cl_lengths: *const [19]u8) ![19]i64 {
	const enc = common.HuffEnc(19).build(cl_lengths) orelse return error.Malformed;
	var clc: [19]i64 = undefined;
	// A CL symbol absent from the sweep tree prices at 8 bits (pessimistic;
	// max real CL code is 7) — the middle oracle still arbitrates.
	for (0..19) |s| clc[s] = if (enc.len[s] != 0) enc.len[s] else 8;
	return clc;
}

/// Screen price of one maximal run (value v, count c), chunked exactly as
/// genClEntries chunks it (zeros: greedy rep18/rep17/lit; non-zeros: the
/// lit + rep16(<=6) cycle).
fn polishRunBits(v: u8, count: u32, clc: *const [19]i64) i64 {
	var bits: i64 = 0;
	var c: i64 = count;
	if (v == 0) {
		const l0 = clc[0];
		const r17 = clc[17] + 3;
		const r18 = clc[18] + 7;
		while (c > 0) {
			if (c >= 11) {
				bits += r18;
				c -= @min(c, 138);
			} else if (c >= 3) {
				bits += r17;
				c = 0;
			} else {
				bits += l0;
				c -= 1;
			}
		}
	} else {
		// Closed form of the lit + rep16(<=6) cycle loop (hot in the polish
		// screen): c >= 7 consumes exactly 7 per (lit, rep16) cycle; a tail of
		// 4..6 is one final (lit, rep16); a tail of 1..3 is bare lits.
		const lv = clc[v];
		const r16 = clc[16] + 2;
		const q = @divTrunc(c, 7);
		const rem = @mod(c, 7);
		bits += q * (lv + r16);
		bits += if (rem >= 4) lv + r16 else rem * lv;
	}
	return bits;
}

/// Run-list section state: maximal equal-value runs, position -> run index,
/// prefix sums of per-run screen prices. Buffers are caller-owned and sized
/// for the section; polishBuild refills them in place after each accept.
const PolishState = struct {
	rv: []u8,
	rs: []u16,
	rc: []u16,
	nr: usize,
	pos2run: []u16,
	prefix: []i64,
};

const PolishBuffers = struct {
	rv: [MAX_CL_SEQ]u8,
	rs: [MAX_CL_SEQ]u16,
	rc: [MAX_CL_SEQ]u16,
	pos2run: [MAX_CL_SEQ]u16,
	prefix: [MAX_CL_SEQ + 1]i64,

	fn state(self: *PolishBuffers, n: usize) PolishState {
		return .{ .rv = self.rv[0..n], .rs = self.rs[0..n], .rc = self.rc[0..n], .nr = 0,
			.pos2run = self.pos2run[0..n], .prefix = self.prefix[0 .. n + 1] };
	}
};

fn polishBuild(st: *PolishState, seq: []const u8, clc: *const [19]i64) void {
	var nr: usize = 0;
	var i: usize = 0;
	const n = seq.len;
	while (i < n) {
		const v = seq[i];
		var j = i + 1;
		while (j < n and seq[j] == v) j += 1;
		st.rv[nr] = v;
		st.rs[nr] = @intCast(i);
		st.rc[nr] = @intCast(j - i);
		var p = i;
		while (p < j) : (p += 1) st.pos2run[p] = @intCast(nr);
		nr += 1;
		i = j;
	}
	st.nr = nr;
	st.prefix[0] = 0;
	for (0..nr) |r| st.prefix[r + 1] = st.prefix[r] + polishRunBits(st.rv[r], st.rc[r], clc);
}

/// Screen delta of seq[p] = w, priced inside the run-closed window
/// [rp-1, rp+1]. Exact: one changed site can only split its own run or join
/// it to a neighbour, and runs are priced independently.
fn polishSiteDelta(st: *const PolishState, p: usize, w: u8, clc: *const [19]i64) i64 {
	const rp: usize = st.pos2run[p];
	const r0 = if (rp > 0) rp - 1 else rp;
	const r1 = if (rp + 1 < st.nr) rp + 1 else rp;
	const old = st.prefix[r1 + 1] - st.prefix[r0];
	var sv: [5]u8 = undefined;
	var sc: [5]u32 = undefined;
	var ns: usize = 0;
	var ri = r0;
	while (ri <= r1) : (ri += 1) {
		if (ri == rp) {
			const k: u32 = @intCast(p - st.rs[rp]);
			if (k > 0) {
				sv[ns] = st.rv[rp];
				sc[ns] = k;
				ns += 1;
			}
			sv[ns] = w;
			sc[ns] = 1;
			ns += 1;
			const rest = st.rc[rp] - k - 1;
			if (rest > 0) {
				sv[ns] = st.rv[rp];
				sc[ns] = rest;
				ns += 1;
			}
		} else {
			sv[ns] = st.rv[ri];
			sc[ns] = st.rc[ri];
			ns += 1;
		}
	}
	var new: i64 = 0;
	var mv = sv[0];
	var mc = sc[0];
	for (1..ns) |q| {
		if (sv[q] == mv) {
			mc += sc[q];
		} else {
			new += polishRunBits(mv, mc, clc);
			mv = sv[q];
			mc = sc[q];
		}
	}
	new += polishRunBits(mv, mc, clc);
	return new - old;
}

const PolishWin = struct { lo: usize, hi: usize };

/// Run-boundary-closed window around position p.
fn polishWindow(seq: []const u8, p: usize) PolishWin {
	const n = seq.len;
	var lo = p;
	if (lo > 0) {
		lo -= 1;
		while (lo > 0 and seq[lo - 1] == seq[lo]) lo -= 1;
	}
	var hi = p;
	if (hi < n - 1) {
		hi += 1;
		while (hi < n - 1 and seq[hi + 1] == seq[hi]) hi += 1;
	}
	return .{ .lo = lo, .hi = hi + 1 };
}

/// Sort by lo and merge overlapping or touching windows; at most 3 inputs.
fn polishMergeWins(wins: []PolishWin) usize {
	// insertion sort (tiny, deterministic)
	var i: usize = 1;
	while (i < wins.len) : (i += 1) {
		const w = wins[i];
		var j = i;
		while (j > 0 and (wins[j - 1].lo > w.lo or
				(wins[j - 1].lo == w.lo and wins[j - 1].hi > w.hi))) : (j -= 1) {
			wins[j] = wins[j - 1];
		}
		wins[j] = w;
	}
	var out: usize = 1;
	for (1..wins.len) |q| {
		if (wins[q].lo <= wins[out - 1].hi) {
			if (wins[q].hi > wins[out - 1].hi) wins[out - 1].hi = wins[q].hi;
		} else {
			wins[out] = wins[q];
			out += 1;
		}
	}
	return out;
}

/// Test oracle, for `polishSpanDelta`: the screen price of whole windows,
/// recounting their runs from the sequence.
fn polishPriceWins(seq: []const u8, wins: []const PolishWin, clc: *const [19]i64) i64 {
	var bits: i64 = 0;
	for (wins) |w| {
		var i = w.lo;
		while (i < w.hi) {
			const v = seq[i];
			var j = i + 1;
			while (j < w.hi and seq[j] == v) j += 1;
			bits += polishRunBits(v, @intCast(j - i), clc);
			i = j;
		}
	}
	return bits;
}

/// Test oracle for `polishSpanDeltaState`: the screen delta of a multi-site
/// move by pricing its windows before and after. Restores seq.
fn polishSpanDelta(seq: []u8, positions: []const usize, newvals: []const u8, clc: *const [19]i64) i64 {
	var winbuf: [3]PolishWin = undefined;
	for (positions, 0..) |p, q| winbuf[q] = polishWindow(seq, p);
	const nw = polishMergeWins(winbuf[0..positions.len]);
	const wins = winbuf[0..nw];
	var saved: [3]u8 = undefined;
	for (positions, 0..) |p, q| saved[q] = seq[p];
	const old = polishPriceWins(seq, wins, clc);
	for (positions, newvals) |p, w| seq[p] = w;
	const new = polishPriceWins(seq, wins, clc);
	for (positions, 0..) |p, q| seq[p] = saved[q];
	return new - old;
}

const PolishRunWin = struct { r0: usize, r1: usize };

fn polishAppendRun(sv: *[16]u8, sc: *[16]u32, ns: *usize, v: u8, count: usize) void {
	if (count == 0) return;
	if (ns.* > 0 and sv[ns.* - 1] == v) {
		sc[ns.* - 1] += @intCast(count);
	} else {
		std.debug.assert(ns.* < sv.len);
		sv[ns.*] = v;
		sc[ns.*] = @intCast(count);
		ns.* += 1;
	}
}

/// Run-state version of polishSpanDelta for pair/triple moves. Reuse known
/// maximal-run boundaries and prices instead of rescanning each candidate.
/// Windows use inclusive run-index ranges rather than byte offsets.
fn polishSpanDeltaState(
		st: *const PolishState,
		positions: []const usize,
		newvals: []const u8,
		clc: *const [19]i64,
		comptime exact: bool,
) i64 {
	std.debug.assert(positions.len > 0 and positions.len <= 3 and positions.len == newvals.len);
	var order = [_]usize{ 0, 1, 2 };
	var q: usize = 1;
	while (q < positions.len) : (q += 1) {
		const x = order[q];
		var j = q;
		while (j > 0 and positions[order[j - 1]] > positions[x]) : (j -= 1)
			order[j] = order[j - 1];
		order[j] = x;
	}

	var winbuf: [3]PolishRunWin = undefined;
	for (positions, 0..) |p, k| {
		winbuf[k] = .{
			.r0 = st.pos2run[if (p > 0) p - 1 else p],
			.r1 = st.pos2run[if (p + 1 < st.pos2run.len) p + 1 else p],
		};
	}
	// Insertion sort + merge, matching polishMergeWins. Adjacent run ranges
	// represent byte windows whose exclusive/inclusive boundaries touch.
	q = 1;
	while (q < positions.len) : (q += 1) {
		const w = winbuf[q];
		var j = q;
		while (j > 0 and (winbuf[j - 1].r0 > w.r0 or
				(winbuf[j - 1].r0 == w.r0 and winbuf[j - 1].r1 > w.r1))) : (j -= 1) {
			winbuf[j] = winbuf[j - 1];
		}
		winbuf[j] = w;
	}
	var nw: usize = 1;
	for (1..positions.len) |k| {
		if (winbuf[k].r0 <= winbuf[nw - 1].r1 + 1) {
			winbuf[nw - 1].r1 = @max(winbuf[nw - 1].r1, winbuf[k].r1);
		} else {
			winbuf[nw] = winbuf[k];
			nw += 1;
		}
	}

	var delta: i64 = 0;
	for (winbuf[0..nw]) |w| {
		var old: i64 = if (exact) 0 else st.prefix[w.r1 + 1] - st.prefix[w.r0];
		if (exact) for (w.r0..w.r1 + 1) |r| {
			old += polishExactRunBits(st.rv[r], st.rc[r], clc);
		};
		// Three merged 3-run neighborhoods contain at most 9 original runs;
		// splitting at three changed sites adds at most 6 fragments.
		var sv: [16]u8 = undefined;
		var sc: [16]u32 = undefined;
		var ns: usize = 0;
		var oi: usize = 0;
		for (w.r0..w.r1 + 1) |r| {
			const start: usize = st.rs[r];
			const end = start + st.rc[r];
			var at = start;
			while (oi < positions.len and positions[order[oi]] < start) oi += 1;
			while (oi < positions.len and positions[order[oi]] < end) : (oi += 1) {
				const mi = order[oi];
				const p = positions[mi];
				polishAppendRun(&sv, &sc, &ns, st.rv[r], p - at);
				polishAppendRun(&sv, &sc, &ns, newvals[mi], 1);
				at = p + 1;
			}
			polishAppendRun(&sv, &sc, &ns, st.rv[r], end - at);
		}
		var new: i64 = 0;
		for (sv[0..ns], sc[0..ns]) |v, count| new += if (exact) polishExactRunBits(v, count, clc) else polishRunBits(v, count, clc);
		delta += new - old;
	}
	return delta;
}

/// Middle oracle: cost-only twin of dpClSection under fixed CL costs clc
/// (missing symbols already priced 8 by polishClCosts — NOT CL_UNUSED_COST;
/// this DP is the polish's internal guide, not a materialization).
fn polishDpCostReference(seq: []const u8, clc: *const [19]i64, f: []i64) i64 {
	const c16 = clc[16] + 2;
	const c17 = clc[17] + 3;
	const c18 = clc[18] + 7;
	const n = seq.len;
	f[0] = 0;
	var run: u32 = 0;
	var zrun: u32 = 0;
	var prev: i32 = -1;
	// rep18 sliding-window minimum, same construction as dpClSection's (see
	// the comment there). Cost-only here, so even tie behavior is moot — only
	// the min matters.
	var dq: [MAX_CL_SEQ + 1]u32 = undefined;
	var dq_head: usize = 0;
	var dq_tail: usize = 0;
	for (1..n + 1) |i| {
		const v = seq[i - 1];
		run = if (v == prev) run + 1 else 1;
		zrun = if (v == 0) zrun + 1 else 0;
		prev = v;
		if (v != 0) {
			dq_head = 0;
			dq_tail = 0;
		}
		var best = f[i - 1] + clc[v];
		const kmax16: usize = @min(6, if (run > 0) run - 1 else 0);
		var k: usize = 3;
		while (k <= kmax16) : (k += 1) {
			const c = f[i - k] + c16;
			if (c < best) best = c;
		}
		if (zrun > 0) {
			const kmax: usize = @min(10, zrun);
			k = 3;
			while (k <= kmax) : (k += 1) {
				const c = f[i - k] + c17;
				if (c < best) best = c;
			}
			if (zrun >= 11) {
				const j_new: u32 = @intCast(i - 11);
				while (dq_tail > dq_head and f[dq[dq_tail - 1]] >= f[j_new]) dq_tail -= 1;
				dq[dq_tail] = j_new;
				dq_tail += 1;
				const j_lo = i - @min(138, zrun);
				while (dq[dq_head] < j_lo) dq_head += 1;
				const c = f[dq[dq_head]] + c18;
				if (c < best) best = c;
			}
		}
		f[i] = best;
	}
	return f[n];
}

/// Exact fixed-price DP cost factored over maximal equal-value runs. No
/// repeat can cross a run boundary, and rep16 requires a preceding value
/// inside its run. Thus each run's optimum is independent. This changes
/// only the middle oracle's implementation, not screening or move order.
fn polishDpCost(seq: []const u8, clc: *const [19]i64) i64 {
	std.debug.assert(seq.len <= MAX_CL_SEQ);
	for (clc) |price| std.debug.assert(price >= 1 and price <= 8);
	
	var total: i64 = 0;
	var i: usize = 0;
	while (i < seq.len) {
		const v = seq[i];
		var j = i + 1;
		while (j < seq.len and seq[j] == v) j += 1;
		total += encoding.runCosts(v, clc)[j - i];
		i = j;
	}
	return total;
}

fn polishExactRunBits(v: u8, count: u32, clc: *const [19]i64) i64 {
	return encoding.runCosts(v, clc)[count];
}

test "polish run costs: exhaustive prices and short sequences match DP" {
	var seq: [MAX_CL_SEQ]u8 = undefined;
	var reference: [MAX_CL_SEQ + 1]i64 = undefined;
	var clc: [19]i64 = @splat(1);
	// All 4096 legal zero-run price combinations, every run length at once.
	@memset(&seq, 0);
	for (1..9) |literal| for (1..9) |r16| for (1..9) |r17| for (1..9) |r18| {
		clc[0] = @intCast(literal);
		clc[16] = @intCast(r16);
		clc[17] = @intCast(r17);
		clc[18] = @intCast(r18);
		_ = polishDpCostReference(&seq, &clc, &reference);
		const costs = encoding.runCosts(0, &clc);
		for (reference, costs) |want, got| try std.testing.expectEqual(want, @as(i64, got));
	};
	// All nonzero literal/repeat price pairs, including rep16's mandatory
	// preceding value and boundaries 3/6/7. Prices are 1..8 (missing = 8).
	@memset(&seq, 1);
	for (1..9) |literal| for (1..9) |r16| {
		clc[1] = @intCast(literal);
		clc[16] = @intCast(r16);
		_ = polishDpCostReference(&seq, &clc, &reference);
		for (reference, encoding.runCosts(1, &clc)) |want, got| try std.testing.expectEqual(want, @as(i64, got));
	};
	// Exhaustive ternary sequences through length 8 exercise run boundaries,
	// with independent varying prices for zeros and both nonzero values.
	for (0..8) |profile| {
		for (&clc, 0..) |*v, i| v.* = @intCast(1 + (i * 3 + profile * (i + 1)) % 8);
		var count: usize = 1;
		for (0..9) |len| {
			for (0..count) |code| {
				var rest = code;
				for (seq[0..len]) |*v| { v.* = @intCast(rest % 3); rest /= 3; }
				try std.testing.expectEqual(polishDpCostReference(seq[0..len], &clc, &reference), polishDpCost(seq[0..len], &clc));
			}
			count *= 3;
		}
	}
}

test "polish run costs: local deltas match whole-sequence oracles" {
	var rng = std.Random.DefaultPrng.init(0x70c0a57);
	const random = rng.random();
	var buf: [MAX_CL_SEQ]u8 = undefined;
	var f: [MAX_CL_SEQ + 1]i64 = undefined;
	var buffers: PolishBuffers = undefined;
	for (0..2000) |trial| {
		const n = random.intRangeAtMost(usize, 3, MAX_CL_SEQ);
		const seq = buf[0..n];
		var clc: [19]i64 = undefined;
		for (&clc) |*v| v.* = random.intRangeAtMost(i64, 1, 8);
		// Alternate many short runs with long zero/nonzero runs.
		var i: usize = 0;
		while (i < n) {
			const end = @min(n, i + random.intRangeAtMost(usize, 1, if (trial % 2 == 0) 4 else 160));
			@memset(seq[i..end], random.intRangeAtMost(u8, 0, 15));
			i = end;
		}
		var st = buffers.state(n);
		polishBuild(&st, seq, &clc);
		for (1..4) |count| {
			var ps: [3]usize = undefined;
			var values: [3]u8 = undefined;
			for (0..count) |k| {
				while (true) {
					ps[k] = random.intRangeLessThan(usize, 0, n);
					if (std.mem.indexOfScalar(usize, ps[0..k], ps[k]) == null) break;
				}
				values[k] = random.intRangeAtMost(u8, 0, 15);
			}
			const positions = ps[0..count];
			const newvals = values[0..count];
			try std.testing.expectEqual(polishSpanDelta(seq, positions, newvals, &clc), polishSpanDeltaState(&st, positions, newvals, &clc, false));
			const old = polishDpCostReference(seq, &clc, &f);
			const delta = polishSpanDeltaState(&st, positions, newvals, &clc, true);
			for (positions, newvals) |p, v| seq[p] = v;
			try std.testing.expectEqual(polishDpCostReference(seq, &clc, &f) - old, delta);
			polishBuild(&st, seq, &clc);
		}
	}
}

const PolishPassResult = struct { dp: i64, improved: bool };

test "optimizer memo charges slots only once they are used" {
	var memo = try OptimizerMemo.init(std.testing.allocator, 8192);
	defer memo.deinit();
	// Nothing but the stream slots' headers; the slots themselves are about 31 MB.
	const empty = memo.storageBytes();
	try std.testing.expect(empty < 4096);
	const input = [_]u8{ 2, 2, 2, 2, 0 };
	var freqs = [_]u32{ 9, 0, 2, 1, 0 };
	var prices: [19]i64 = @splat(3);
	// The pass rewrites its sequence in place; each call needs the same key.
	var seq = input;
	_ = polishStructuralPass(&memo, &seq, &freqs, &prices, 5, 0);
	try std.testing.expectEqual(1, memo.sweep_misses);
	try std.testing.expect(memo.storageBytes() > empty);
	const used = memo.storageBytes();
	seq = input;
	_ = polishStructuralPass(&memo, &seq, &freqs, &prices, 5, 0);
	try std.testing.expectEqual(1, memo.sweep_hits);
	try std.testing.expectEqual(used, memo.storageBytes());
}

test "sweep memo preserves moves, complete keys, collisions and ownership" {
	var memo = try OptimizerMemo.init(std.testing.allocator, 1);
	defer memo.deinit();

	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	var prng = std.Random.DefaultPrng.init(0x737765657073);
	const random = prng.random();
	var saw_change = false;
	for (0..160) |trial| {
		_ = arena.reset(.retain_capacity);
		const a = arena.allocator();
		const n = 16 + trial % 81;
		var freqs: [96]u32 = undefined;
		for (freqs[0..n]) |*f| f.* = random.intRangeAtMost(u32, 0, 12);
		var input: [96]u8 = undefined;
		freqToLengths(freqs[0..n], 15, input[0..n]);
		// A permutation preserves Kraft equality while creating useful swaps.
		random.shuffle(u8, input[0..n]);
		// Uncoded symbols have no emissions, as in a materialized candidate.
		for (input[0..n], freqs[0..n]) |len, *f| if (len == 0) { f.* = 0; };
		var prices: [19]i64 = undefined;
		for (&prices) |*price| price.* = random.intRangeAtMost(i64, 1, 8);
		for ([_]bool{ false, true }) |structural| {
			const cap = if (trial % 2 == 0) n else n / 2;
			var expected = input;
			const result = if (structural)
				polishStructuralPassUncached(expected[0..n], freqs[0..n], &prices, cap, 0)
			else
				try polishSectionPassUncached(a, expected[0..n], freqs[0..n], &prices);
			saw_change = saw_change or result.improved;
			var actual = input;
			const misses = memo.sweep_misses;
			const measured = if (structural)
				polishStructuralPass(&memo, actual[0..n], freqs[0..n], &prices, cap, 0)
			else
				try polishSectionPass(&memo, a, actual[0..n], freqs[0..n], &prices);
			try std.testing.expectEqual(misses + 1, memo.sweep_misses);
			try std.testing.expectEqualDeep(result, measured);
			try std.testing.expectEqualSlices(u8, expected[0..n], actual[0..n]);
			// Mutate a returned state, then replay the original request. The
			// caller owns its state; the stored continuation must be unaffected.
			@memset(actual[0..n], 0);
			actual = input;
			const hits = memo.sweep_hits;
			const cached = if (structural)
				polishStructuralPass(&memo, actual[0..n], freqs[0..n], &prices, cap, 0)
			else
				try polishSectionPass(&memo, a, actual[0..n], freqs[0..n], &prices);
			try std.testing.expectEqual(hits + 1, memo.sweep_hits);
			try std.testing.expectEqualDeep(result, cached);
			try std.testing.expectEqualSlices(u8, expected[0..n], actual[0..n]);
		}
	}
	try std.testing.expect(saw_change);
	// Deliberately force every key into one slot and independently change
	// each dependency, even those that might leave the measured answer tied.
	var seq = [_]u8{ 2, 2, 2, 2, 0 };
	var freqs = [_]u32{ 9, 0, 2, 1, 0 };
	var prices: [19]i64 = @splat(3);
	const slot = memo.sweep_slots.at(0).?;
	const result: PolishPassResult = .{ .dp = 0, .improved = false };
	slot.save(.structural, &seq, &freqs, &prices, 5, 0, &seq, result);
	try std.testing.expect(slot.replay(.section, &seq, &freqs, &prices, 5, 0) == null);
	try std.testing.expect(slot.replay(.structural, &seq, &freqs, &prices, 4, 0) == null);
	try std.testing.expect(slot.replay(.structural, &seq, &freqs, &prices, 5, 2) == null);
	try std.testing.expect(slot.replay(.structural, seq[0..4], freqs[0..4], &prices, 5, 0) == null);
	seq[4] = 1;
	try std.testing.expect(slot.replay(.structural, &seq, &freqs, &prices, 5, 0) == null);
	seq[4] = 0;
	freqs[0] += 1;
	try std.testing.expect(slot.replay(.structural, &seq, &freqs, &prices, 5, 0) == null);
	freqs[0] -= 1;
	prices[18] += 1;
	try std.testing.expect(slot.replay(.structural, &seq, &freqs, &prices, 5, 0) == null);
	prices[18] -= 1;
	try std.testing.expectEqualDeep(result, slot.replay(.structural, &seq, &freqs, &prices, 5, 0).?);
}

const PolishPass = struct {
	seq: []u8,
	freqs: []const u32,
	clc: *const [19]i64,
	st: PolishState,
	s_table: []i64,
	idx: []usize,
	present: []u8,

	fn sRow(self: *PolishPass, p: usize) void {
		const base = p * 16;
		const sp = self.seq[p];
		for (self.present) |w| {
			if (w != sp) {
				self.s_table[base + w] = polishSiteDelta(&self.st, p, w, self.clc);
			}
		}
	}

	/// Middle-confirm a screen-passing move; apply + refresh on accept.
	fn tryApply(self: *PolishPass, positions: []const usize, newvals: []const u8, dp: i64) bool {
		const delta = polishSpanDeltaState(&self.st, positions, newvals, self.clc, true);
		if (delta + dp >= 0) return false;
		// Compute affected spans before the move, then rebuild run structures
		// and refresh S rows whose neighborhoods intersect those spans.
		var winbuf: [3]PolishWin = undefined;
		for (positions, 0..) |q, k| winbuf[k] = polishWindow(self.seq, q);
		const nw = polishMergeWins(winbuf[0..positions.len]);
		const spans = winbuf[0..nw];
		for (positions, newvals) |q, w| self.seq[q] = w;
		polishBuild(&self.st, self.seq, self.clc);
		for (self.idx) |p| {
			const rp: usize = self.st.pos2run[p];
			const r0 = if (rp > 0) rp - 1 else rp;
			const r1 = if (rp + 1 < self.st.nr) rp + 1 else rp;
			const lo: usize = self.st.rs[r0];
			const hi: usize = @as(usize, self.st.rs[r1]) + self.st.rc[r1];
			for (spans) |s| {
				if (lo < s.hi and s.lo < hi) {
					self.sRow(p);
					break;
				}
			}
		}
		return true;
	}
};

/// One first-improvement pass over one code-length section: all pairwise
/// swaps in ascending (i, j) order, then same-depth triples.
fn polishSectionPass(cache: ?*OptimizerMemo, alloc: std.mem.Allocator, seq: []u8, freqs: []const u32, clc: *const [19]i64) !PolishPassResult {
	if (cache) |memo| {
		if (seq.len <= 288) {
			const slot = memo.sweepSlot(.section, seq, freqs, clc, 0, 0) orelse
				return polishSectionPassUncached(alloc, seq, freqs, clc);
			if (slot.replay(.section, seq, freqs, clc, 0, 0)) |result| {
				memo.sweep_hits += 1;
				return result;
			}
			memo.sweep_misses += 1;
			var input: [288]u8 = undefined;
			@memcpy(input[0..seq.len], seq);
			const result = try polishSectionPassUncached(alloc, seq, freqs, clc);
			slot.save(.section, input[0..seq.len], freqs, clc, 0, 0, seq, result);
			return result;
		}
	}
	return polishSectionPassUncached(alloc, seq, freqs, clc);
}

fn polishSectionPassUncached(alloc: std.mem.Allocator, seq: []u8, freqs: []const u32, clc: *const [19]i64) !PolishPassResult {
	const n = seq.len;
	var idx_buf = try alloc.alloc(usize, n);
	var ni: usize = 0;
	for (0..n) |i| {
		if (seq[i] > 0) {
			idx_buf[ni] = i;
			ni += 1;
		}
	}
	const idx = idx_buf[0..ni];
	var present_set: [16]bool = @splat(false);
	for (idx) |i| present_set[seq[i]] = true;
	var present_buf: [16]u8 = undefined;
	var np: usize = 0;
	for (1..16) |w| {
		if (present_set[w]) {
			present_buf[np] = @intCast(w);
			np += 1;
		}
	}
	var buffers: PolishBuffers = undefined;
	var pass: PolishPass = .{
		.seq = seq,
		.freqs = freqs,
		.clc = clc,
		.st = buffers.state(n),
		.s_table = try alloc.alloc(i64, n * 16),
		.idx = idx,
		.present = present_buf[0..np],
	};
	polishBuild(&pass.st, seq, clc);
	for (idx) |p| pass.sRow(p);

	var dp_total: i64 = 0;
	var improved = false;
	// pairwise swaps, ascending (i, j)
	for (0..ni) |a| {
		const i = idx[a];
		var u = seq[i];
		const fi = pass.freqs[i];
		for (a + 1..ni) |b| {
			const j = idx[b];
			const v = seq[j];
			if (v == u) continue;
			const dp = (@as(i64, fi) - pass.freqs[j]) * (@as(i64, v) - u);
			const ri: i64 = pass.st.pos2run[i];
			const rj: i64 = pass.st.pos2run[j];
			const d = if (@abs(ri - rj) > 2)
				pass.s_table[i * 16 + v] + pass.s_table[j * 16 + u] + dp
			else
				polishSpanDeltaState(&pass.st, &.{ i, j }, &.{ v, u }, clc, false) + dp;
			if (d < 0 and pass.tryApply(&.{ i, j }, &.{ v, u }, dp)) {
				dp_total += dp;
				improved = true;
				u = seq[i];
			}
		}
	}
	// same-depth triples: x -> d-1, y,z -> d+1 (Kraft-exact)
	const Tri = struct { x: usize, y: usize, z: usize };
	var tris: [POLISH_TRIPLE_CAP]Tri = undefined;
	var nt: usize = 0;
	var depth: u8 = 2;
	outer: while (depth <= 15) : (depth += 1) {
		var syms_buf: [288]usize = undefined;
		var nsym: usize = 0;
		for (idx) |i| {
			if (seq[i] == depth) {
				syms_buf[nsym] = i;
				nsym += 1;
			}
		}
		if (nsym < 3) continue;
		// sort by (-freq, sym), insertion (deterministic)
		var q: usize = 1;
		while (q < nsym) : (q += 1) {
			const s = syms_buf[q];
			var r = q;
			while (r > 0 and (pass.freqs[syms_buf[r - 1]] < pass.freqs[s] or
					(pass.freqs[syms_buf[r - 1]] == pass.freqs[s] and syms_buf[r - 1] > s))) : (r -= 1) {
				syms_buf[r] = syms_buf[r - 1];
			}
			syms_buf[r] = s;
		}
		const syms = syms_buf[0..@min(nsym, POLISH_TRIPLE_SYMS)];
		for (syms) |x| {
			for (syms) |y| {
				for (syms) |z| {
					if (x != y and x != z and y < z) {
						tris[nt] = .{ .x = x, .y = y, .z = z };
						nt += 1;
						if (nt == POLISH_TRIPLE_CAP) break :outer;
					}
				}
			}
		}
	}
	for (tris[0..nt]) |t| {
		const d0 = seq[t.x];
		if (seq[t.y] != d0 or seq[t.z] != d0 or d0 <= 1 or d0 >= 15) continue;
		const dp = @as(i64, pass.freqs[t.y]) + pass.freqs[t.z] - pass.freqs[t.x];
		const dd = polishSpanDeltaState(&pass.st, &.{ t.x, t.y, t.z }, &.{ d0 - 1, d0 + 1, d0 + 1 }, clc, false) + dp;
		if (dd < 0 and pass.tryApply(&.{ t.x, t.y, t.z }, &.{ d0 - 1, d0 + 1, d0 + 1 }, dp)) {
			dp_total += dp;
			improved = true;
		}
	}
	return .{ .dp = dp_total, .improved = improved };
}

/// Allowed code sets: complete, empty, or one code of length one.
/// lone_len is the surviving length when ncodes == 1. min_codes applies
/// the distance-code floor; lit/len uses zero.
fn polishLegal(kraft: i64, ncodes: usize, lone_len: u8, min_codes: usize) bool {
	if (ncodes < min_codes) return false;
	if (kraft == KRAFT_FULL or ncodes == 0) return true;
	return ncodes == 1 and lone_len == 1;
}

/// Structural-phase positions: grant/relocate destinations below both
/// grant_cap and the last nonzero entry (so trimming never grows the
/// section), dead coded symbols, and live symbols.
const StructViews = struct {
	zeros: [288]usize,
	nz: usize,
	dead: [288]usize,
	ndead: usize,
	live: [288]usize,
	nlive: usize,
};

fn structViews(seq: []const u8, freqs: []const u32, grant_cap: usize, v: *StructViews) void {
	const n = seq.len;
	var last_nz: usize = 0;
	var has_nz = false;
	for (0..n) |i| {
		if (seq[i] > 0) {
			last_nz = i;
			has_nz = true;
		}
	}
	v.nz = 0;
	v.ndead = 0;
	v.nlive = 0;
	const zcap = @min(n, grant_cap);
	for (0..zcap) |i| {
		if (seq[i] == 0 and has_nz and i < last_nz) {
			v.zeros[v.nz] = i;
			v.nz += 1;
		}
	}
	for (0..n) |i| {
		if (seq[i] > 0) {
			if (freqs[i] == 0) {
				v.dead[v.ndead] = i;
				v.ndead += 1;
			} else {
				v.live[v.nlive] = i;
				v.nlive += 1;
			}
		}
	}
}

const StructPass = struct {
	seq: []u8,
	clc: *const [19]i64,
	st: PolishState,
	dp_total: i64,
	improved: bool,

	/// Screen, then confirm by DP; mutate seq only on acceptance.
	fn tryMove(self: *StructPass, positions: []const usize, newvals: []const u8, dp: i64) bool {
		if (polishSpanDeltaState(&self.st, positions, newvals, self.clc, false) + dp >= 0) return false;
		const delta = polishSpanDeltaState(&self.st, positions, newvals, self.clc, true);
		if (delta + dp >= 0) return false;
		for (positions, newvals) |q, w| self.seq[q] = w;
		self.dp_total += dp;
		self.improved = true;
		polishBuild(&self.st, self.seq, self.clc);
		return true;
	}
};

/// Structural tree moves: revoke, relocate, revoke+promote, grant+demote.
/// Each move preserves an allowed code set. Each move class starts from
/// a snapshot of position views; accepted moves recompute those views.
fn polishStructuralPass(cache: ?*OptimizerMemo, seq: []u8, freqs: []const u32, clc: *const [19]i64, grant_cap: usize, min_codes: usize) PolishPassResult {
	if (cache) |memo| {
		if (seq.len <= 288) {
			const slot = memo.sweepSlot(.structural, seq, freqs, clc, grant_cap, min_codes) orelse
				return polishStructuralPassUncached(seq, freqs, clc, grant_cap, min_codes);
			if (slot.replay(.structural, seq, freqs, clc, grant_cap, min_codes)) |result| {
				memo.sweep_hits += 1;
				return result;
			}
			memo.sweep_misses += 1;
			var input: [288]u8 = undefined;
			@memcpy(input[0..seq.len], seq);
			const result = polishStructuralPassUncached(seq, freqs, clc, grant_cap, min_codes);
			slot.save(.structural, input[0..seq.len], freqs, clc, grant_cap, min_codes, seq, result);
			return result;
		}
	}
	return polishStructuralPassUncached(seq, freqs, clc, grant_cap, min_codes);
}

/// min_codes: the section's codeword floor (min_dist_codes for the distance
/// section, 0 for lit/len). An entry state below it is an inherited hazard
/// (pass-through, phase skipped); a revoke may never cross it.
fn polishStructuralPassUncached(seq: []u8, freqs: []const u32, clc: *const [19]i64, grant_cap: usize, min_codes: usize) PolishPassResult {
	const n = seq.len;
	var kraft: i64 = 0;
	var ncodes: usize = 0;
	var max_len: u8 = 0;
	for (seq) |l| {
		if (l > 0) {
			kraft += @as(i64, 1) << @intCast(15 - l);
			ncodes += 1;
			max_len = @max(max_len, l);
		}
	}
	// Skip structural moves on incomplete input trees or trees below the
	// configured floor. Such inherited encodings remain eligible unchanged.
	if (!polishLegal(kraft, ncodes, max_len, min_codes)) return .{ .dp = 0, .improved = false };
	var buffers: PolishBuffers = undefined;
	var sp: StructPass = .{
		.seq = seq,
		.clc = clc,
		.st = buffers.state(n),
		.dp_total = 0,
		.improved = false,
	};
	polishBuild(&sp.st, seq, clc);
	var v: StructViews = undefined;
	structViews(seq, freqs, grant_cap, &v);
	var snap: [288]usize = undefined;
	var zsnap: [288]usize = undefined;

	// 1) revoke: drop a dead code outright where the remainder stays legal
	//    (in practice: dist-section endgames — dummy-dist cleanup)
	{
		const nd = v.ndead;
		@memcpy(snap[0..nd], v.dead[0..nd]);
		for (snap[0..nd]) |j| {
			const d = seq[j];
			if (d == 0) continue;
			var lone: u8 = 0;
			if (ncodes == 2) {
				for (0..n) |i| {
					if (seq[i] != 0 and i != j) lone = @max(lone, seq[i]);
				}
			}
			if (!polishLegal(kraft - (@as(i64, 1) << @intCast(15 - d)), ncodes - 1, lone, min_codes)) continue;
			if (sp.tryMove(&.{j}, &.{0}, 0)) {
				kraft -= @as(i64, 1) << @intCast(15 - d);
				ncodes -= 1;
				structViews(seq, freqs, grant_cap, &v);
			}
		}
	}

	// 2) relocate: move a dead code to an absent position (Kraft-neutral,
	//    multiset preserved -> legality preserved)
	{
		const nd = v.ndead;
		@memcpy(snap[0..nd], v.dead[0..nd]);
		for (snap[0..nd]) |j| {
			const d = seq[j];
			if (d == 0) continue;
			const nz = v.nz;
			@memcpy(zsnap[0..nz], v.zeros[0..nz]);
			for (zsnap[0..nz]) |i| {
				if (sp.tryMove(&.{ i, j }, &.{ d, 0 }, 0)) {
					structViews(seq, freqs, grant_cap, &v);
					break;
				}
			}
		}
	}

	// 3) revoke+promote: dead code at depth d funds promoting a live symbol
	//    at d to d-1 (Kraft-exact; payload IMPROVES by freq[t]; a >=2-code
	//    legal pre-state is complete, so the post-state stays complete)
	{
		const nd = v.ndead;
		@memcpy(snap[0..nd], v.dead[0..nd]);
		for (snap[0..nd]) |j| {
			const d = seq[j];
			if (d < 2) continue;
			var cands: [288]usize = undefined;
			var nc: usize = 0;
			for (v.live[0..v.nlive]) |t| {
				if (seq[t] == d) {
					cands[nc] = t;
					nc += 1;
				}
			}
			// insertion sort by (-freq, sym)
			var q: usize = 1;
			while (q < nc) : (q += 1) {
				const s = cands[q];
				var r = q;
				while (r > 0 and (freqs[cands[r - 1]] < freqs[s] or
						(freqs[cands[r - 1]] == freqs[s] and cands[r - 1] > s))) : (r -= 1) {
					cands[r] = cands[r - 1];
				}
				cands[r] = s;
			}
			for (cands[0..@min(nc, POLISH_PROMOTE_CANDS)]) |t| {
				if (sp.tryMove(&.{ j, t }, &.{ 0, d - 1 }, -@as(i64, freqs[t]))) {
					ncodes -= 1;
					structViews(seq, freqs, grant_cap, &v);
					break;
				}
			}
		}
	}

	// 4) grant+demote: absent symbol i gets a code at seq[t]+1 while t
	//    demotes to match (Kraft-exact). Complete sections only: from the
	//    legal single-len-1 state this would manufacture an illegal {2,2}.
	//    Arrival pruning: the granted code must
	//    join an existing run of d or sit next to t (which becomes d).
	if (kraft == KRAFT_FULL) {
		var ts: [288]usize = undefined;
		var ntc: usize = 0;
		for (v.live[0..v.nlive]) |t| {
			ts[ntc] = t;
			ntc += 1;
		}
		for (v.dead[0..v.ndead]) |t| {
			ts[ntc] = t;
			ntc += 1;
		}
		// insertion sort by (freq, sym) ascending — total order, so the
		// live/dead concatenation order is irrelevant
		var q: usize = 1;
		while (q < ntc) : (q += 1) {
			const s = ts[q];
			var r = q;
			while (r > 0 and (freqs[ts[r - 1]] > freqs[s] or
					(freqs[ts[r - 1]] == freqs[s] and ts[r - 1] > s))) : (r -= 1) {
				ts[r] = ts[r - 1];
			}
			ts[r] = s;
		}
		for (ts[0..@min(ntc, POLISH_DEMOTE_SYMS)]) |t| {
			if (seq[t] == 0 or seq[t] + 1 > 15) continue;
			const d = seq[t] + 1;
			const nz = v.nz;
			@memcpy(zsnap[0..nz], v.zeros[0..nz]);
			for (zsnap[0..nz]) |i| {
				const adj = (i + 1 == t) or (i == t + 1) or
					(i > 0 and seq[i - 1] == d) or
					(i + 1 < n and seq[i + 1] == d);
				if (!adj) continue;
				if (sp.tryMove(&.{ i, t }, &.{ d, d }, @as(i64, freqs[t]))) {
					ncodes += 1;
					structViews(seq, freqs, grant_cap, &v);
					break;
				}
			}
		}
	}

	if (std.debug.runtime_safety) {
		var k2: i64 = 0;
		var nc2: usize = 0;
		for (seq) |l| {
			if (l > 0) {
				k2 += @as(i64, 1) << @intCast(15 - l);
				nc2 += 1;
			}
		}
		std.debug.assert(k2 == kraft and nc2 == ncodes);
	}
	return .{ .dp = sp.dp_total, .improved = sp.improved };
}

// Bound this local walk independently of the outer portfolio restart loop.
const POLISH_BC_ROUNDS = 8;

/// Apply a payload-optimal same-depth triple to a fresh copy of seq, or
/// return null if too few symbols have that depth. Sort by (-frequency,
/// symbol); the forward move promotes the first and demotes the last two.
fn polishTripleSeq(alloc: std.mem.Allocator, seq: []const u8, freqs: []const u32, d: u8, inverse: bool) !?[]u8 {
	if (d < 2 or d >= 15) return null;
	var syms_buf: [288]usize = undefined;
	if (!inverse) {
		var nsym: usize = 0;
		for (seq, 0..) |v, i| {
			if (v == d) {
				syms_buf[nsym] = i;
				nsym += 1;
			}
		}
		if (nsym < 3) return null;
		sortByFreqDesc(syms_buf[0..nsym], freqs);
		const s = try alloc.dupe(u8, seq);
		s[syms_buf[0]] = d - 1;
		s[syms_buf[nsym - 2]] = d + 1;
		s[syms_buf[nsym - 1]] = d + 1;
		return s;
	}
	var nup: usize = 0;
	var downs_buf: [288]usize = undefined;
	var ndown: usize = 0;
	var x: usize = 0;
	for (seq, 0..) |v, i| {
		if (v == d - 1) {
			// running min by (freq, sym): later i only wins on strictly
			// smaller freq
			if (nup == 0 or freqs[i] < freqs[x]) x = i;
			nup += 1;
		} else if (v == d + 1) {
			downs_buf[ndown] = i;
			ndown += 1;
		}
	}
	if (nup == 0 or ndown < 2) return null;
	sortByFreqDesc(downs_buf[0..ndown], freqs);
	const s = try alloc.dupe(u8, seq);
	s[x] = d;
	s[downs_buf[0]] = d;
	s[downs_buf[1]] = d;
	return s;
}

fn sortByFreqDesc(syms: []usize, freqs: []const u32) void {
	var q: usize = 1;
	while (q < syms.len) : (q += 1) {
		const s = syms[q];
		var r = q;
		while (r > 0 and (freqs[syms[r - 1]] < freqs[s] or
				(freqs[syms[r - 1]] == freqs[s] and syms[r - 1] > s))) : (r -= 1) {
			syms[r] = syms[r - 1];
		}
		syms[r] = s;
	}
}

const ExactFound = struct { is_ll: bool, sv: []u8, dp: i64, total: i64 };

/// Compare same-depth triples by exact cost: literal/length then distance,
/// ascending depth, forward before inverse, x1 before x2. Accept strict gains.
fn polishExactPass(p: Polisher, alloc: std.mem.Allocator, cost_scratch: *std.heap.ArenaAllocator, ll: []u8, dist: []u8, llf: []const u32, df: []const u32, cur_dp: i64) !?ExactFound {
	const tl = trim(ll, common.EOB + 1);
	const td = trim(dist, 1);
	var built = try buildClCost(p, cost_scratch, tl, td);
	const base_total = built.header_bits + cur_dp;
	var best: ?ExactFound = null;
	const sections = [2]struct { is_ll: bool, seq: []u8, freqs: []const u32 }{
		.{ .is_ll = true, .seq = ll, .freqs = llf },
		.{ .is_ll = false, .seq = dist, .freqs = df },
	};
	for (sections) |sec| {
		var any = false;
		for (sec.seq) |v| {
			if (v != 0) any = true;
		}
		if (!any) continue;
		var d: u8 = 2;
		while (d < 15) : (d += 1) {
			for ([2]bool{ false, true }) |inv| {
				const s1 = (try polishTripleSeq(alloc, sec.seq, sec.freqs, d, inv)) orelse continue;
				var cands_buf: [2][]u8 = undefined;
				cands_buf[0] = s1;
				var ncand: usize = 1;
				if (try polishTripleSeq(alloc, s1, sec.freqs, d, inv)) |s2| {
					cands_buf[1] = s2;
					ncand = 2;
				}
				for (cands_buf[0..ncand]) |sv| {
					var dp = cur_dp;
					for (sec.freqs, sv, sec.seq) |f, nv, ov| {
						if (nv != ov) dp += @as(i64, f) * (@as(i64, nv) - ov);
					}
					const ta = trim(sv, if (sec.is_ll) common.EOB + 1 else 1);
					built = if (sec.is_ll)
						try buildClCost(p, cost_scratch, ta, td)
					else
						try buildClCost(p, cost_scratch, tl, ta);
					const total = built.header_bits + dp;
					if (total < base_total and (best == null or total < best.?.total)) {
						best = .{ .is_ll = sec.is_ll, .sv = sv, .dp = dp, .total = total };
					}
				}
			}
		}
	}
	return best;
}

const PolishResult = struct { ll: []u8, dist: []u8 };

/// Emissions of each symbol under the block's own trees, including the
/// length-258 fallback to symbol 284 plus extra value 31.
fn polishUses(alloc: std.mem.Allocator, h: Huff) !struct { ll: []u32, dist: []u32 } {
	const ll = h.ll_lengths;
	const llf = try alloc.alloc(u32, ll.len);
	@memset(llf, 0);
	const df = try alloc.alloc(u32, h.dist_lengths.len);
	@memset(df, 0);
	const has285 = ll.len > 285 and ll[285] > 0;
	for (h.tokens) |tok| switch (tok) {
		.lit => |b| llf[b] += 1,
		.match => |m| {
			var sym: usize = lenCodeTable[m.length].code;
			if (m.length == common.MAX_MATCH_LENGTH and !has285) sym = 284;
			llf[sym] += 1;
			df[distCodeTable[m.distance].code] += 1;
		},
	};
	llf[common.EOB] += 1;
	return .{ .ll = llf, .dist = df };
}

/// Return the best exact snapshot of tree lengths, or null if no sweep
/// improves the original. The caller compares the materialized block.
fn polishLengths(p: Polisher, alloc: std.mem.Allocator, h: Huff) !?PolishResult {
	const ll = h.ll_lengths;
	const dist = h.dist_lengths;
	const uses = try polishUses(alloc, h);
	const llf = uses.ll;
	const df = uses.dist;
	if (p.memo) |memo| {
		if (ll.len <= 288 and dist.len <= 32) {
			const slot = memo.polishSlot(p.encoder(), ll, dist, llf, df) orelse
				return polishLengthsFromFreqs(p, alloc, ll, dist, llf, df);
			if (slot.valid and slot.ll_len == ll.len and slot.dist_len == dist.len and slot.t24 == p.extra_seeds and
				slot.floor == p.floor and
				std.mem.eql(u8, slot.lengths[0..ll.len], ll) and
				std.mem.eql(u8, slot.lengths[ll.len..][0..dist.len], dist) and
				std.mem.eql(u32, slot.freqs[0..ll.len], llf) and
				std.mem.eql(u32, slot.freqs[ll.len..][0..dist.len], df))
			{
				memo.polish_hits += 1;
				if (slot.result_ll_len == 0) return null;
				return .{ .ll = try alloc.dupe(u8, slot.result[0..slot.result_ll_len]), .dist = try alloc.dupe(u8, slot.result[slot.result_ll_len..][0..slot.result_dist_len]) };
			}
			memo.polish_misses += 1;
			const result = try polishLengthsFromFreqs(p, alloc, ll, dist, llf, df);
			slot.valid = true;
			slot.ll_len = @intCast(ll.len);
			slot.dist_len = @intCast(dist.len);
			slot.t24 = p.extra_seeds;
			slot.floor = p.floor;
			@memcpy(slot.lengths[0..ll.len], ll);
			@memcpy(slot.lengths[ll.len..][0..dist.len], dist);
			@memcpy(slot.freqs[0..ll.len], llf);
			@memcpy(slot.freqs[ll.len..][0..dist.len], df);
			slot.result_ll_len = 0;
			slot.result_dist_len = 0;
			if (result) |r| {
				slot.result_ll_len = @intCast(r.ll.len);
				slot.result_dist_len = @intCast(r.dist.len);
				@memcpy(slot.result[0..r.ll.len], r.ll);
				@memcpy(slot.result[r.ll.len..][0..r.dist.len], r.dist);
			}
			return result;
		}
	}
	return polishLengthsFromFreqs(p, alloc, ll, dist, llf, df);
}

// Only the starting lengths, symbol emission counts, CL seed mode and distance
// floor affect this search. Extra-bit payloads and token order contribute
// constants.
fn polishLengthsFromFreqs(p: Polisher, alloc: std.mem.Allocator, ll_input: []const u8, dist_input: []const u8, llf: []const u32, df: []const u32) !?PolishResult {
	// Cost-only CL builds use scratch reset after each call. Materialization
	// belongs to polishedOf or optimizeBlockCfg.
	const cost_scratch = LeafScratch.acquire();
	defer LeafScratch.release();

	var best: PolishBest = .{ .total = (try buildClCost(p, cost_scratch, ll_input, dist_input)).header_bits };
	try polishFrom(p, alloc, cost_scratch, ll_input, dist_input, llf, df, &best);

	if (best.ll == null) return null;
	return .{ .ll = best.ll.?, .dist = best.dist.? };
}

/// The cheapest lengths for a block without matches among its ordinary polish
/// and the uniform distance codes (`encoding.uniform_dist_codes`), or null if
/// none is cheaper than the block.
///
/// Without matches the distance code carries no payload, so it is a free
/// choice, and which code is cheapest depends on the literal/length code. One
/// polish changes one section at a time and cannot trade [1, 1] for a run of
/// the length the literal/length code is moving to, so the literal/length
/// code is polished again beside a uniform code: beside each one if
/// `thorough`, and otherwise only beside one whose header is cheaper before
/// any polish, which is then a gain already.
fn polishUniform(p: Polisher, alloc: std.mem.Allocator, h: Huff, thorough: bool) !?PolishResult {
	const uses = try polishUses(alloc, h);
	for (uses.dist) |f| std.debug.assert(f == 0);
	// Memoized where the search has polished this block.
	const ordinary = try polishLengths(p, alloc, h);

	const cost_scratch = LeafScratch.acquire();
	defer LeafScratch.release();
	var best: PolishBest = .{ .total = (try buildClCost(p, cost_scratch, h.ll_lengths, h.dist_lengths)).header_bits };
	if (ordinary) |r| {
		var total = (try buildClCost(p, cost_scratch, r.ll, r.dist)).header_bits;
		for (uses.ll, h.ll_lengths, 0..) |f, before, sym| {
			const after: i64 = if (sym < r.ll.len) r.ll[sym] else 0;
			total += @as(i64, f) * (after - before);
		}
		std.debug.assert(total < best.total);
		best = .{ .total = total, .ll = r.ll, .dist = r.dist };
	}
	const ordinary_total = best.total;

	const no_uses: [30]u32 = @splat(0);
	for (encoding.uniform_dist_codes) |cand| {
		if (std.mem.eql(u8, cand, trim(h.dist_lengths, 1))) continue;
		const start = (try buildClCost(p, cost_scratch, h.ll_lengths, cand)).header_bits;
		if (start < best.total) {
			best = .{ .total = start, .ll = try alloc.dupe(u8, h.ll_lengths), .dist = try alloc.dupe(u8, cand) };
		}
		if (thorough or start < ordinary_total) {
			try polishFrom(p, alloc, cost_scratch, h.ll_lengths, cand, uses.ll, no_uses[0..cand.len], &best);
		}
	}
	if (best.ll == null) return null;
	return .{ .ll = best.ll.?, .dist = best.dist.? };
}

/// The cheapest exact total seen (header bits plus payload change from the
/// input lengths) and its lengths; null lengths while that is the input itself.
const PolishBest = struct { total: i64, ll: ?[]u8 = null, dist: ?[]u8 = null };

/// One polish from the given lengths. Snapshots go to `best` only when
/// strictly cheaper than what it holds, so an earlier start keeps a tie.
fn polishFrom(p: Polisher, alloc: std.mem.Allocator, cost_scratch: *std.heap.ArenaAllocator, ll_input: []const u8, dist_input: []const u8, llf: []const u32, df: []const u32, best: *PolishBest) !void {
	const ll = try alloc.dupe(u8, ll_input);
	const dist = try alloc.dupe(u8, dist_input);

	var built = try buildClCost(p, cost_scratch, ll, dist);
	var clc = try polishClCosts(&built.cl_lengths);
	var cur_dp: i64 = 0;

	// Phase A: keep snapshots from the swap/triple walk before trying
	// structural changes, so later exploration cannot discard these winners.
	for (0..POLISH_MAX_SWEEPS) |_| {
		var improved = false;
		const sections = [2]struct { seq: []u8, freqs: []const u32 }{
			.{ .seq = ll, .freqs = llf },
			.{ .seq = dist, .freqs = df },
		};
		for (sections) |sec| {
			var any = false;
			for (sec.seq) |v| {
				if (v != 0) any = true;
			}
			if (!any) continue;
			const res = try polishSectionPass(p.memo, alloc, sec.seq, sec.freqs, &clc);
			cur_dp += res.dp;
			improved = improved or res.improved;
		}
		built = try buildClCost(p, cost_scratch, ll, dist);
		const ex = built.header_bits;
		clc = try polishClCosts(&built.cl_lengths);
		if (ex + cur_dp < best.total) {
			best.* = .{ .total = ex + cur_dp, .ll = try alloc.dupe(u8, ll), .dist = try alloc.dupe(u8, dist) };
		}
		if (!improved) break;
	}

	// Alternate structural sweeps and exact-cost same-depth triples.
	// Snapshot structural results on trimmed length vectors.
	for (0..POLISH_BC_ROUNDS) |bc_round| {
		for (0..POLISH_MAX_SWEEPS) |sweep| {
			var improved = false;
			const sections = [2]struct { seq: []u8, freqs: []const u32, grant_cap: usize, min_codes: usize }{
				.{ .seq = ll, .freqs = llf, .grant_cap = 286, .min_codes = 0 },
				.{ .seq = dist, .freqs = df, .grant_cap = 30, .min_codes = p.floor },
			};
			for (sections) |sec| {
				var any = false;
				for (sec.seq) |v| {
					if (v != 0) any = true;
				}
				if (!any) continue;
				const res = polishStructuralPass(p.memo, sec.seq, sec.freqs, &clc, sec.grant_cap, sec.min_codes);
				cur_dp += res.dp;
				improved = improved or res.improved;
				if (res.improved or sweep > 0 or bc_round > 0) {
					// The first sweep reuses phase A's swap/triple result if
					// structure and screening prices are unchanged. Later
					// sweeps and outer rounds always recheck.
					const res2 = try polishSectionPass(p.memo, alloc, sec.seq, sec.freqs, &clc);
					cur_dp += res2.dp;
					improved = improved or res2.improved;
				}
			}
			const tl = trim(ll, common.EOB + 1);
			const td = trim(dist, 1);
			built = try buildClCost(p, cost_scratch, tl, td);
			const ex = built.header_bits;
			clc = try polishClCosts(&built.cl_lengths);
			if (ex + cur_dp < best.total) {
				best.* = .{ .total = ex + cur_dp, .ll = try alloc.dupe(u8, tl), .dist = try alloc.dupe(u8, td) };
			}
			if (!improved) break;
		}
		const found = (try polishExactPass(p, alloc, cost_scratch, ll, dist, llf, df, cur_dp)) orelse break;
		if (found.is_ll) {
			@memcpy(ll, found.sv);
		} else {
			@memcpy(dist, found.sv);
		}
		cur_dp = found.dp;
		if (found.total < best.total) {
			best.* = .{ .total = found.total, .ll = try alloc.dupe(u8, trim(ll, common.EOB + 1)), .dist = try alloc.dupe(u8, trim(dist, 1)) };
		}
	}
}

// ── Joint stream×tree coordinate descent ────

const JOINT_CAP = 8;
const JOINT_INPUT_SEED_MAX_RAW = 32768;

/// Stream half-step: optimal expand/keep
/// per input match under a FIXED tree — separable, one pass, ties keep.
/// Returns null when some match is infeasible both ways (only possible
/// for trees not derived from the input).
fn decideStream(alloc: std.mem.Allocator, orig_tokens: []const Token, matches: []const MatchInfo, ll_len: []const u8, dist_len: []const u8) !?[]Token {
	var out: std.ArrayList(Token) = .empty;
	// Keep-mostly streams fit in orig_tokens.len; expansions grow past it.
	try out.ensureTotalCapacity(alloc, orig_tokens.len);
	var m: usize = 0;
	for (orig_tokens, 0..) |tok, i| {
		if (m < matches.len and matches[m].tok_index == i) {
			const mi = matches[m];
			m += 1;
			var keep: ?i64 = null;
			if (mi.dc < dist_len.len and dist_len[mi.dc] != 0) {
				const de: i64 = dist_len[mi.dc];
				if (mi.lc == 285 and (ll_len.len <= 285 or ll_len[285] == 0)) {
					// Length-258 in a tree without symbol 285: priced as
					// 284+31, exactly as assemble/dynBlockCost re-emit it.
					if (ll_len.len > 284 and ll_len[284] != 0)
						keep = @as(i64, ll_len[284]) + 5 + de + mi.dn;
				} else if (mi.lc < ll_len.len and ll_len[mi.lc] != 0) {
					keep = @as(i64, ll_len[mi.lc]) + mi.xn + de + mi.dn;
				}
			}
			var lit: ?i64 = 0;
			// Use the sparse literal histogram: the same price as summing all
			// expanded bytes, with work proportional to distinct byte values.
			for (mi.hist) |hc| {
				if (hc.byte >= ll_len.len or ll_len[hc.byte] == 0) {
					lit = null;
					break;
				}
				lit = lit.? + @as(i64, hc.count) * ll_len[hc.byte];
			}
			if (keep == null and lit == null) return null;
			if (keep == null or (lit != null and lit.? < keep.?)) {
				for (mi.lits) |b| try out.append(alloc, .{ .lit = b });
			} else {
				try out.append(alloc, tok);
			}
		} else {
			try out.append(alloc, tok);
		}
	}
	return out.items;
}

/// The tree polish of h as a materialized candidate, or null.
fn polishedOf(p: Polisher, alloc: std.mem.Allocator, h: Huff) !?Huff {
	const pol = (try polishLengths(p, alloc, h)) orelse return null;
	const built = try p.encoder().header(alloc, pol.ll, pol.dist, .full);
	return .{
		.is_fixed = false,
		.tokens = h.tokens,
		.ll_lengths = pol.ll,
		.dist_lengths = pol.dist,
		.cl_lengths = built.cl_lengths,
		.cl_entries = built.entries.items,
	};
}

/// Re-encode the CL section with repeats across the literal/distance boundary.
/// Return a candidate only when its header is strictly cheaper.
fn crossingOf(p: Polisher, alloc: std.mem.Allocator, h: Huff) !?Huff {
	if (h.is_fixed) return null;
	const cur = try encoding.headerBitCost(h);
	const built = try p.encoder().header(alloc, h.ll_lengths, h.dist_lengths, .crossing);
	if (built.header_bits >= cur) return null;
	return .{
		.is_fixed = false,
		.tokens = h.tokens,
		.ll_lengths = h.ll_lengths,
		.dist_lengths = h.dist_lengths,
		.cl_lengths = built.cl_lengths,
		.cl_entries = built.entries.items,
	};
}

/// Search advertised literal/length counts; trailing zeros can shorten the
/// shared CL encoding without changing payload codewords or distance policy.
fn paddedHeaderOf(p: Polisher, alloc: std.mem.Allocator, h: Huff) !?Huff {
	std.debug.assert(!h.is_fixed);
	var lengths: [common.FIRST_LENGTH_SYMBOL + common.LEN_BASE.len]u8 = @splat(0);
	const minimum = trim(h.ll_lengths, common.EOB + 1).len;
	@memcpy(lengths[0..minimum], h.ll_lengths[0..minimum]);
	if (minimum == lengths.len) return null;
	var best_bits = try encoding.headerBitCost(h);
	var best: ?Huff = null;
	const scratch = LeafScratch.acquire();
	defer LeafScratch.release();
	for (minimum..lengths.len + 1) |span| {
		if (span == h.ll_lengths.len) continue;
		_ = scratch.reset(SCRATCH_RESET);
		const built = try p.encoder().header(scratch.allocator(), lengths[0..span], h.dist_lengths, .crossing);
		if (built.header_bits >= best_bits) continue;
		var candidate = h;
		candidate.ll_lengths = try alloc.dupe(u8, lengths[0..span]);
		candidate.cl_lengths = built.cl_lengths;
		candidate.cl_entries = try alloc.dupe(ClEntry, built.entries.items);
		candidate.encoding = null;
		best = candidate;
		best_bits = built.header_bits;
	}
	return best;
}

test "literal table zero-padding saves bits without changing payload codes" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	// Synthetic fast-mode fixed point: 270 advertised lengths cost 158 header
	// bits; one extra zero permits a 157-bit header with the same payload.
	const hex = "6d89c59104300cc0cc3126fd777b3cb7908741d23651dcb98999b8370413a896968c1261c7c25a6027d438e7a4014b1d1bb2138858308519b332a77a2a06040e479179406acd69453b96c73b5d37f20a866c20af8a38665b68eb34a11d22972e27cbd5318eb071e312996c192249011d81094026f63ec7b5dd1b3dd5d41306b21d2904636081f1cede06b29d9b847a44acbb6b2589112cf464e7405acbbd731dce22b335a44ebb6a360d1717aaacbd1fed1dfeca6f7df1dffe8efffa7beef4a0bfcd5f7d83777e83f773fb2edf5ffb4dbfeefe3ccaaa7a93f7ef793dd4e7f201";
	var bytes: [hex.len / 2]u8 = undefined;
	const source = try std.fmt.hexToBytes(&bytes, hex);
	const original = (try deflasm.parseDeflate(a, source))[0];
	const p: Polisher = .{};
	try std.testing.expectEqual(270, original.body.huff.ll_lengths.len);
	try std.testing.expect((try crossingOf(p, a, original.body.huff)) == null);
	for ([_]usize{ 270, 286 }) |span| {
		var h = original.body.huff;
		h.ll_lengths = try a.alloc(u8, span);
		@memset(h.ll_lengths, 0);
		@memcpy(h.ll_lengths[0..270], original.body.huff.ll_lengths);
		const cl = try p.encoder().header(a, h.ll_lengths, h.dist_lengths, .crossing);
		h.cl_entries = cl.entries.items;
		h.cl_lengths = cl.cl_lengths;
		h.encoding = null;
		const padded = try paddedHeaderOf(p, a, h);
		try std.testing.expect(padded != null);
		const winner = padded.?;
		try std.testing.expectEqual(271, winner.ll_lengths.len);
		try std.testing.expectEqual(@as(i64, 157), try clHeaderBits(&winner.cl_lengths, winner.cl_entries));
		try std.testing.expect(sameCodebooks(h, winner));
		try std.testing.expect(winner.tokens.ptr == h.tokens.ptr);
		try std.testing.expect((try paddedHeaderOf(p, a, winner)) == null);
		var out: std.ArrayList(u8) = .empty;
		try deflasm.assembleDeflate(a, &out, &.{.{ .is_last = true, .body = .{ .huff = winner } }});
		try std.testing.expect(inflateEql(source, out.items));
		const parsed = (try deflasm.parseDeflate(a, out.items))[0].body.huff;
		try std.testing.expectEqualSlices(u8, winner.ll_lengths, parsed.ll_lengths);
		try std.testing.expectEqual(try dynBlockCost(original.body.huff) - 1, try dynBlockCost(parsed));
	}
	// Both placements of the search find the padded header on this input.
	for ([_]Padding{ .candidates, .record }) |padding| for ([_]bool{ false, true }) |reparse_on| {
		const options: Options = .{ .reparse = reparse_on, .padding = padding };
		const out = try optimizeDeflateBytes(options, a, source);
		try std.testing.expect(inflateEql(source, out));
		try std.testing.expectEqualSlices(u8, out, try optimizeDeflateBytes(options, a, out));
		if (!reparse_on) {
			const blocks = try deflasm.parseDeflate(a, out);
			try std.testing.expectEqual(1, blocks.len);
			try std.testing.expectEqual(271, blocks[0].body.huff.ll_lengths.len);
			try std.testing.expectEqual(try dynBlockCost(original.body.huff) - 1, try dynBlockCost(blocks[0].body.huff));
		} else {
			// Default mode produced 220 bytes before the padding search.
			try std.testing.expect(out.len <= 219);
		}
	};
}

const JointResult = struct { h: Huff, cost: i64 };

/// Joint coordinate descent from seed: stream
/// fixpoints end the loop with no candidate building; candidates per
/// iterate are kept-tree / canonical-rebuild / polish-of-kept, first
/// strictly-cheaper wins;
/// iterates are adopted on strict gain only.
fn jointDescent(p: Polisher, alloc: std.mem.Allocator, seed: Huff, orig_tokens: []const Token, matches: []const MatchInfo, polish_seed: bool) !JointResult {
	var best = seed;
	var best_cost = try dynBlockCost(seed);
	if (polish_seed) {
		if (try polishedOf(p, alloc, seed)) |pb| {
			const c = try dynBlockCost(pb);
			if (c < best_cost) {
				best = pb;
				best_cost = c;
			}
		}
	}
	for (0..JOINT_CAP) |_| {
		const S = (try decideStream(alloc, orig_tokens, matches, best.ll_lengths, best.dist_lengths)) orelse break;
		if (tokensEqual(S, best.tokens)) break;
		const built = try p.encoder().header(alloc, best.ll_lengths, best.dist_lengths, .full);
		const kept: Huff = .{
			.is_fixed = false,
			.tokens = S,
			.ll_lengths = best.ll_lengths,
			.dist_lengths = best.dist_lengths,
			.cl_lengths = built.cl_lengths,
			.cl_entries = built.entries.items,
		};
		var it_blk = kept;
		var it_cost = try dynBlockCost(kept);
		const canon = (try p.encoder().complete(alloc, S, false, .{})).body.huff;
		const cc = try dynBlockCost(canon);
		if (cc < it_cost) {
			it_blk = canon;
			it_cost = cc;
		}
		var pb_opt: ?Huff = null;
		if (try polishedOf(p, alloc, kept)) |pb| {
			pb_opt = pb;
			const pc2 = try dynBlockCost(pb);
			if (pc2 < it_cost) {
				it_blk = pb;
				it_cost = pc2;
			}
		}
		// Append strict-gain boundary-crossing header variants after the kept,
		// rebuilt, and polished candidates. Expanded streams can produce cheaper
		// CL runs across the literal/distance boundary.
		const cross_cands = [_]?Huff{ kept, canon, pb_opt };
		for (cross_cands) |co| {
			if (co) |c| if (try crossingOf(p, alloc, c)) |xb| {
				const xc = try dynBlockCost(xb);
				if (xc < it_cost) {
					it_blk = xb;
					it_cost = xc;
				}
			};
		}
		if (it_cost < best_cost) {
			best = it_blk;
			best_cost = it_cost;
		} else break;
	}
	return .{ .h = best, .cost = best_cost };
}

const OptResult = struct {
	block: Block,
	raw: []const u8,
	bits: i64 = 0,
	/// Set only by `optimizeBlock`: the same search at any of the eight output
	/// bit offsets returns this block and `bits` (`BlockSearch.stored_in_reach`).
	offset_free: bool = false,
};

fn litTokens(alloc: std.mem.Allocator, raw: []const u8) ![]Token {
	const toks = try alloc.alloc(Token, raw.len);
	for (raw, 0..) |b, i| toks[i] = .{ .lit = b };
	return toks;
}

/// As-is block cost at the current output offset, including encoding metadata.
fn blockCost(offset: u3, block: Block) !i64 {
	return switch (block.body) {
		.stored => |data| storedCost(offset, data),
		.huff => |h| if (h.is_fixed) fixedCost(h.tokens, h.encoding != null) else try dynBlockCost(h),
	};
}

/// A bounded search may walk uphill. Only its retained record is accepted,
/// and restarting the whole search from each record closes external reruns.
const REPARSE_MAX_RAW = 1024 * 1024;
/// Largest decoded block `Options.multi_start` searches again from other starts.
const MULTI_START_MAX_RAW = REPARSE_MAX_RAW;
/// Largest decoded block `BlockSearch.fixedParse` is tried on. A fixed block
/// wins only where a dynamic header costs more than the fixed code wastes,
/// so on small blocks; on large ones the parse would be one more DP for
/// nothing. With this bound at 65,536 the parse became the record on 3 of
/// 3,262 corpus blocks up to 64 KiB (stratified by decoded size, 441 of them
/// above 16 KiB), at 264, 264 and 1,040 bytes. Of 60,000 seeded targets of at
/// most 299 bytes each, it made 127 outputs smaller from zlib level-9 input
/// and 521 from stored input.
const FIXED_PARSE_MAX_RAW = 4096;

/// Coded literal/length symbols up to which `BlockSearch.uniformDistance` does
/// its full work without reparsing. A polish of a 200-symbol code takes about
/// 5 ms and the step runs up to four, against the 4 to 10 ms of a whole
/// `--fast` search of a 2 KiB block; at 32 symbols the step adds about 1% to
/// `--fast` over 4,000 corpus blocks and keeps every exact optimum in
/// `uniform_dist_cases`. With reparsing the same work is under 1% of the
/// search and is not bounded.
const UNIFORM_FAST_MAX_SYMBOLS = 32;

/// What `encoding.headerBitCost` counts in every header: the block type, HLIT,
/// HDIST, HCLEN and the four CL code lengths always sent. A loose lower bound
/// on a dynamic header, for screening only.
const MIN_DYNAMIC_HEADER_BITS = 17 + 4 * 3;
const REPARSE_ROUNDS = 8;
const FEEDBACK_EVALUATIONS = 16;

/// The cheapest parse of `graph` under the fixed code: its literal/length
/// lengths and five-bit distances, priced exactly as `fixedCost` charges.
fn fixedPriceParse(a: std.mem.Allocator, graph: ir.Graph) ![]Token {
	const fixed = fixedHuffBlock(&.{}, false).body.huff;
	const prices = try reparse.prices(.{}, a, fixed, .{}, 0, @splat(false));
	const parsed = reparse.parse(a, graph, prices) catch |err| switch (err) {
		error.NonFiniteCost => @panic("fixed-code prices are finite"),
		error.OutOfMemory => return error.OutOfMemory,
	};
	return parsed.tokens;
}

fn blockBytes(a: std.mem.Allocator, block: Block) ![]const u8 {
	var out: std.ArrayList(u8) = .empty;
	var writer = common.BitWriter.init(&out, a);
	try deflasm.assembleBlock(&writer, block);
	if (block.is_last) try deflasm.finishDeflate(&writer, block);
	try writer.alignByte();
	return out.items;
}

fn blockFromBytes(a: std.mem.Allocator, bytes: []const u8) !Block {
	var reader = common.BitReader{ .data = bytes };
	return deflasm.parseBlock(&reader, a);
}

/// Encoded reads depend on decoded bytes, history, offset and distance floor.
/// Binding owns the bytes; eviction preserves that binding in a separate arena.
const ProjectionMemo = struct {
	inputs: std.heap.ArenaAllocator,
	arena: std.heap.ArenaAllocator,
	bound: bool = false,
	offset: u3 = 0,
	floor: u8 = 2,
	pad: bool = true,
	raw: []const u8 = &.{},
	prior: []const u8 = &.{},
	caches: [3]std.StringHashMapUnmanaged([]const u8) = .{ .empty, .empty, .empty },
	cached_bytes: usize = 0,
	limit: usize = 32 * 1024 * 1024,

	fn deinit(self: *ProjectionMemo) void {
		self.arena.deinit();
		self.inputs.deinit();
		self.* = undefined;
	}

	fn clear(self: *ProjectionMemo) void {
		self.caches = .{ .empty, .empty, .empty };
		_ = self.arena.reset(.free_all);
		self.cached_bytes = 0;
	}

	fn bind(self: *ProjectionMemo, raw: []const u8, prior: []const u8, p: Polisher) !void {
		std.debug.assert(!p.extra_seeds);
		if (self.bound and self.offset == p.offset and self.floor == p.floor and self.pad == p.pad and std.mem.eql(u8, self.raw, raw) and std.mem.eql(u8, self.prior, prior)) return;
		self.bound = false;
		self.clear();
		_ = self.inputs.reset(.free_all);
		self.raw = try self.inputs.allocator().dupe(u8, raw);
		self.prior = try self.inputs.allocator().dupe(u8, prior);
		self.offset = p.offset;
		self.floor = p.floor;
		self.pad = p.pad;
		self.bound = true;
	}

	fn remember(self: *ProjectionMemo, grade: ExploreRead.Grade, key: []const u8, value: []const u8) !void {
		std.debug.assert(self.bound);
		if (key.len + value.len > self.limit) return;
		if (self.cached_bytes + key.len + value.len > self.limit) self.clear();
		const cache = &self.caches[@intFromEnum(grade)];
		if (cache.contains(key)) return;
		const a = self.arena.allocator();
		try cache.put(a, try a.dupe(u8, key), try a.dupe(u8, value));
		self.cached_bytes += key.len + value.len;
	}
};

test "projection memo isolates bytes history offsets floors grades and ownership" {
	const a = std.testing.allocator;
	var memo: ProjectionMemo = .{ .inputs = std.heap.ArenaAllocator.init(a), .arena = std.heap.ArenaAllocator.init(a), .limit = 24 };
	defer memo.deinit();
	var offset: u3 = 0;
	var raw = [_]u8{ 65, 65, 65 };
	var prior = [_]u8{65};
	try memo.bind(&raw, &prior, .{ .offset = offset });
	try memo.remember(.full, "in", "full");
	try memo.remember(.single, "in", "single");
	try std.testing.expectEqualStrings("full", memo.caches[0].get("in").?);
	try std.testing.expectEqualStrings("single", memo.caches[1].get("in").?);
	try std.testing.expect(memo.caches[2].get("in") == null);
	// Matching contents keep work; a caller mutating the same storage must
	// invalidate it, proving the binding owns values rather than pointers.
	try memo.bind(&raw, &prior, .{ .offset = offset });
	try std.testing.expect(memo.caches[0].contains("in"));
	raw[0] = 66;
	try memo.bind(&raw, &prior, .{ .offset = offset });
	try std.testing.expect(!memo.caches[0].contains("in"));
	try memo.remember(.full, "in", "new");
	prior[0] = 66;
	try memo.bind(&raw, &prior, .{ .offset = offset });
	try std.testing.expect(!memo.caches[0].contains("in"));
	try memo.remember(.full, "in", "new");
	try memo.remember(.full, "another", "123456789012");
	try memo.remember(.single, "third", "fourth");
	try std.testing.expect(!memo.caches[0].contains("in"));
	try std.testing.expectEqualStrings("fourth", memo.caches[1].get("third").?);
	try memo.bind(&raw, &prior, .{ .offset = offset });
	try std.testing.expect(memo.caches[1].contains("third"));
	try std.testing.expectEqualSlices(u8, &raw, memo.raw);
	try std.testing.expectEqualSlices(u8, &prior, memo.prior);
	offset = 3;
	try memo.bind(&raw, &prior, .{ .offset = offset });
	try std.testing.expect(!memo.caches[1].contains("third"));
	try memo.remember(.full, "in", "floored");
	try memo.bind(&raw, &prior, .{ .offset = offset, .floor = 0 });
	try std.testing.expect(!memo.caches[0].contains("in"));
}

test "caller memo preserves block results across warm calls and changed history" {
	const p: Polisher = .{};
	var memo = try OptimizerMemo.init(std.testing.allocator, 16);
	defer memo.deinit();
	const references = [_]Token{ .{ .match = .{ .length = 9, .distance = 1 } }, .{ .lit = 67 } };
	// The same encoding emits different bytes under these dictionaries. Each
	// cold result is an independent oracle for both first-use and warm scopes.
	for ([_][]const u8{ "A", "B", "A" }) |prior| {
		var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
		defer arena.deinit();
		var sub = std.heap.ArenaAllocator.init(std.testing.allocator);
		defer sub.deinit();
		var states = [_]std.heap.ArenaAllocator{
			std.heap.ArenaAllocator.init(std.testing.allocator),
			std.heap.ArenaAllocator.init(std.testing.allocator),
		};
		defer for (&states) |*state| state.deinit();
		const a = arena.allocator();
		const block = try p.encoder().complete(a, &references, true, .{});

		const cold = try optimizeBlock(.{}, a, &sub, &states, block, prior, 0);
		const expected = try blockBytes(a, cold.block);
		for (0..2) |_| {
			const warm = try optimizeBlock(.{ .memo = &memo }, a, &sub, &states, block, prior, 0);
			try std.testing.expectEqualStrings(expected, try blockBytes(a, warm.block));
			try std.testing.expectEqualSlices(u8, cold.raw, warm.raw);
		}
	}
}

fn withinConfirmMargin(cheap_bits: i64, record_bits: i64, margin: i64) bool {
	// The CLI accepts every i64 margin. Widen before adding so even an
	// effectively unbounded margin retains its mathematical meaning.
	return @as(i128, cheap_bits) <= @as(i128, record_bits) + margin;
}

test "confirmation margin compares accepted i64 extremes without overflow" {
	try std.testing.expect(withinConfirmMargin(20, 16, std.math.maxInt(i64)));
	try std.testing.expect(!withinConfirmMargin(0, 16, std.math.minInt(i64)));
	try std.testing.expect(withinConfirmMargin(20, 16, 4));
	try std.testing.expect(!withinConfirmMargin(21, 16, 4));
	try std.testing.expect(withinConfirmMargin(12, 16, -4));
	try std.testing.expect(!withinConfirmMargin(13, 16, -4));
}

const ReparseContext = struct {
	polisher: Polisher,
	read: ExploreRead,
	stats: *ExploreStats,
	graph: ir.Graph,
	search: *BlockSearch,

	fn feedbackGrade(self: *const ReparseContext) ExploreRead.Grade {
		return self.read.feedback_grade orelse self.read.grade;
	}

	/// Whether the feedback controller's read of `encoded` is already cached.
	pub fn cached(self: *ReparseContext, encoded: []const u8) bool {
		const grade = self.feedbackGrade();
		const floor = self.polisher.floor;
		if (self.search.states.getIndex(encoded)) |id| {
			if (grade == .full and self.search.state(id).polished[floor]) return true;
			if (grade != .assemble and self.search.projection(id, floor, grade).* != BlockSearch.unknown) return true;
		}
		// `BlockSearch.context` bound it to this block.
		const shared = self.search.callerProjections(floor) orelse return false;
		return shared.caches[@intFromEnum(grade)].contains(encoded);
	}

	/// The feedback controller's exploration read: production's full
	/// projection unless a research grade is selected (`ExploreRead`).
	pub fn polishEncoded(self: *ReparseContext, a: std.mem.Allocator, encoded: []const u8) !Block {
		return self.polishEncodedGrade(a, encoded, self.feedbackGrade());
	}

	/// A single-pass read of `encoded`, for admitting non-fixed-point contexts.
	pub fn polishEncodedCheap(self: *ReparseContext, a: std.mem.Allocator, encoded: []const u8) !Block {
		return self.polishEncodedGrade(a, encoded, .single);
	}

	/// Re-read `encoded` at full grade when its cheap read is close enough to
	/// the record to matter, or when it is the walk's round winner under
	/// `winner_always`. Null when that consumer's grade is already full or the
	/// candidate is not worth confirming for this consumer.
	pub fn confirmEncoded(self: *ReparseContext, a: std.mem.Allocator, encoded: []const u8, cheap_bits: i64, record_bits: i64, walk: bool) !?Block {
		const er = self.read;
		const grade = if (walk) er.grade else self.feedbackGrade();
		if (grade == .full) return null;
		if (!((walk and er.winner_always) or withinConfirmMargin(cheap_bits, record_bits, er.margin))) return null;
		const rich = try self.polishEncodedGrade(a, encoded, .full);
		self.stats.confirms += 1;
		if (try blockCost(self.polisher.offset, rich) < cheap_bits) self.stats.confirm_gains += 1;
		return rich;
	}

	fn polishEncodedGrade(self: *ReparseContext, a: std.mem.Allocator, encoded: []const u8, grade: ExploreRead.Grade) !Block {
		const id = try self.search.record(encoded);
		const result = try self.search.project(id, self.polisher.floor, grade);
		return blockFromBytes(a, try self.search.encoded(result));
	}

	/// One pricing/parse/completion step. The walk and frontier share this operation.
	fn step(self: *ReparseContext, ra: std.mem.Allocator, state: Block, record_bits: i64) !Block {
		std.debug.assert(state.body == .huff);
		const h = state.body.huff;
		const prices = try reparse.prices(self.polisher.encoder(), ra, h, .{}, 0, @splat(false));
		const parsed = reparse.parse(ra, self.graph, prices) catch |err| switch (err) {
			error.NonFiniteCost => @panic("finite scale-zero reparse costs overflowed"),
			error.OutOfMemory => return error.OutOfMemory,
		};
		const er = self.read;
		const nvariants: usize = if (h.is_fixed) 1 else 2;
		var chosen: Block = undefined;
		var chosen_bits: i64 = std.math.maxInt(i64);
		var chosen_bytes: []const u8 = &.{};
		var costs: [2][3]i64 = .{ .{ 0, 0, 0 }, .{ 0, 0, 0 } };
		for (0..nvariants) |v| {
			const variant = try self.polisher.encoder().complete(ra, parsed.tokens, state.is_last, .{
				.trees = if (v == 0) .{ .fresh = .standard } else .{ .merge = .{ .previous = h } },
				.header = if (v == 0) .full else .crossing,
			});
			const vbytes = try blockBytes(ra, variant);
			const polished = try self.polishEncodedGrade(ra, vbytes, er.grade);
			const cost = try blockCost(self.polisher.offset, polished);
			costs[v][@intFromEnum(er.grade)] = cost;
			if (er.grade == .full and er.measure_agreement) {
				const normalized = try blockFromBytes(ra, vbytes);
				for ([_]ExploreRead.Grade{ .single, .assemble }) |g| {
					self.stats.reads[@intFromEnum(g)] += 1;
					costs[v][@intFromEnum(g)] = (try self.search.evaluate(normalized, self.polisher.floor, g)).bits;
				}
			}
			if (cost < chosen_bits) {
				chosen = polished;
				chosen_bits = cost;
				chosen_bytes = vbytes;
			}
		}
		self.stats.rounds += 1;
		if (er.grade == .full and er.measure_agreement and nvariants == 2) {
			// Do the cheap grades rank the two variants as the full read does?
			if (costs[0][0] == costs[1][0]) {
				self.stats.full_ties += 1;
			} else {
				const full_pick: usize = if (costs[1][0] < costs[0][0]) 1 else 0;
				for (1..3) |g| {
					const pick: usize = if (costs[1][g] < costs[0][g]) 1 else 0;
					if (pick == full_pick) self.stats.agree[g] += 1 else self.stats.disagree[g] += 1;
				}
			}
		}
		if (try self.confirmEncoded(ra, chosen_bytes, chosen_bits, record_bits, true)) |rich| {
			chosen = rich;
		}
		return chosen;
	}

};

/// Does `result` satisfy the distance-code floor `want` relative to the
/// block it was optimized from? Stored and fixed blocks always do. A dynamic
/// tree whose code equals the input's own is inherited, including when only
/// its tokens or header are re-encoded and whatever HDIST padding either one
/// is sent with: the floor never repairs a pre-existing hazard, it only stops
/// us from creating one. Otherwise the tree is ours and must carry `want`
/// codewords.
fn satisfiesDistFloor(result: Block, input: Block, want: u8) bool {
	const h = switch (result.body) {
		.stored => return true,
		.huff => |h| h,
	};
	if (h.is_fixed) return true;
	if (input.body == .huff and !input.body.huff.is_fixed) {
		const kept = input.body.huff.dist_lengths;
		if (std.mem.eql(u8, trim(kept, 0), trim(h.dist_lengths, 0))) return true;
	}
	var n: usize = 0;
	for (h.dist_lengths) |l| {
		if (l != 0) n += 1;
	}
	return n >= want;
}

/// Complete a deficient distance tree without changing tokens, then rebuild its header.
fn repairDistFloor(p: Polisher, alloc: std.mem.Allocator, result: Block) !Block {
	var h = result.body.huff;
	std.debug.assert(!h.is_fixed);
	var full: [30]u8 = @splat(0);
	@memcpy(full[0..h.dist_lengths.len], h.dist_lengths);
	const n = countNonzero(&full);
	if (n == 0) {
		for (full[0..p.floor]) |*l| l.* = 1;
	} else if (n == 1) {
		encoding.applyFloor(&full, p.floor);
	}
	std.debug.assert(countNonzero(&full) >= p.floor);
	h.dist_lengths = try alloc.dupe(u8, trim(&full, 1));
	const built = try p.encoder().header(alloc, h.ll_lengths, h.dist_lengths, .full);
	h.cl_lengths = built.cl_lengths;
	h.cl_entries = built.entries.items;
	h.encoding = null;
	return .{ .is_last = result.is_last, .body = .{ .huff = h } };
}

/// One per-block owner of candidates, construction work and the eligible record.
/// Construction floors belong to work; output eligibility belongs to the input.
const BlockSearch = struct {
	const Recipe = struct { state: usize, floor: u8 };
	const Walk = struct { recipe: Recipe, seed: usize, best: usize, remaining: usize = REPARSE_ROUNDS };
	/// `index` is the job's place in `feedback_jobs`; `bytes` is its share of
	/// `feedback_bytes`, as last measured.
	const Feedback = struct { search: feedback.Search, recipe: Recipe, index: u32, live: bool = true, bytes: usize = 0 };
	const Work = union(enum) { polish: Recipe, walk: Walk, repair: usize, feedback: *Feedback };
	const Operation = std.meta.Tag(Work);
	/// Queued work in 16 bytes. An extended search queues several entries per
	/// candidate per agenda and runs few of them before its budget ends, so
	/// their size matters more than unpacking the ones that run.
	const Entry = struct {
		/// The recipe's state; the candidate to repair; or the feedback job's index.
		subject: u32,
		seed: u32 = 0,
		best: u32 = 0,
		operation: Operation,
		floor: u8 = 0,
		remaining: u8 = 0,

		comptime { std.debug.assert(@sizeOf(Entry) == 16); }

		fn pack(work: Work) Entry {
			return switch (work) {
				.polish => |recipe| .{ .operation = .polish, .subject = @intCast(recipe.state), .floor = recipe.floor },
				.walk => |walk| .{ .operation = .walk, .subject = @intCast(walk.recipe.state), .floor = walk.recipe.floor,
					.seed = @intCast(walk.seed), .best = @intCast(walk.best), .remaining = @intCast(walk.remaining) },
				.repair => |id| .{ .operation = .repair, .subject = @intCast(id) },
				.feedback => |job| .{ .operation = .feedback, .subject = job.index },
			};
		}

		fn unpack(entry: Entry, jobs: []const *Feedback) Work {
			return switch (entry.operation) {
				.polish => .{ .polish = .{ .state = entry.subject, .floor = entry.floor } },
				.walk => .{ .walk = .{ .recipe = .{ .state = entry.subject, .floor = entry.floor },
					.seed = entry.seed, .best = entry.best, .remaining = entry.remaining } },
				.repair => .{ .repair = entry.subject },
				.feedback => .{ .feedback = jobs[entry.subject] },
			};
		}
	};
	/// Rotates among operation kinds, in discovery order within a kind.
	/// Popped entries keep their storage until the agenda retires.
	const Queue = struct {
		const count = std.meta.fieldNames(Operation).len;
		items: [count]std.ArrayList(Entry) = @splat(.empty),
		heads: [count]usize = @splat(0),
		turn: usize = 0,

		fn append(self: *Queue, work: Work) !void {
			try self.items[@intFromEnum(std.meta.activeTag(work))].append(Agenda.allocator, .pack(work));
		}

		fn pop(self: *Queue, jobs: []const *Feedback) ?Work {
			for (0..count) |_| {
				const i = self.turn;
				self.turn = (i + 1) % count;
				if (self.heads[i] == self.items[i].items.len) continue;
				const entry = self.items[i].items[self.heads[i]];
				self.heads[i] += 1;
				return entry.unpack(jobs);
			}
			return null;
		}

		fn empty(self: *const Queue) bool {
			for (self.items, self.heads) |items, head| if (head != items.items.len) return false;
			return true;
		}

		fn deinit(self: *Queue) void {
			for (&self.items) |*items| items.deinit(Agenda.allocator);
		}

		fn bytes(self: *const Queue) usize {
			var total: usize = 0;
			for (self.items) |items| total += items.capacity * @sizeOf(Entry);
			return total;
		}
	};
	const unknown = std.math.maxInt(u32);
	const State = struct {
		bits: i64, eligible: bool, reparsable: bool,
		// Full-portfolio fixed points, indexed by construction floor.
		polished: [3]bool = @splat(false),
		/// The candidate each read of this one produced, by construction floor
		/// and grade (full, single). Both encodings are already in the table,
		/// so remembering a read costs an index, not a second copy of each.
		projected: [3][2]u32 = @splat(@splat(unknown)),
	};
	/// What one agenda has done with a candidate, per construction floor.
	const Seen = struct {
		done: [3]std.EnumSet(Operation) = @splat(std.EnumSet(Operation).empty),
		/// The walk step's successor, once computed.
		next: [3]u32 = @splat(unknown),
	};
	const Agenda = struct {
		/// Queues and the seen-set grow by doubling and die with their agenda.
		/// In the search arena every outgrown buffer and every retired agenda
		/// would stay until the block is done, and a long search retires
		/// thousands of agendas. A freeing allocator returns both; taking whole
		/// pages for them instead cost 13 µs per block on small inputs.
		const allocator = std.heap.smp_allocator;
		parent: ?*Agenda,
		seed: usize,
		incumbent: usize,
		feedback_start: usize,
		primary: Queue = .{},
		pending: Queue = .{},
		seen: std.AutoHashMapUnmanaged(u32, Seen) = .empty,
		steps: usize = 0,

		fn deinit(self: *Agenda) void {
			self.primary.deinit();
			self.pending.deinit();
			self.seen.deinit(allocator);
		}

		fn bytes(self: *const Agenda) usize {
			return self.primary.bytes() + self.pending.bytes() +
				@as(usize, self.seen.capacity()) * (@sizeOf(u32) + @sizeOf(Seen) + 1);
		}
	};

	/// `a` allocates from `arena`; nothing in it is freed before the search ends.
	arena: *std.heap.ArenaAllocator,
	a: std.mem.Allocator,
	scratch: *std.heap.ArenaAllocator,
	options: Options,
	input: Block,
	input_bits: i64,
	program: ir.Program,
	offset: u3,
	sub: *std.heap.ArenaAllocator,
	polish_states: *[2]std.heap.ArenaAllocator,
	memo: ?*OptimizerMemo,
	/// A caller's memo outlives this search, so reads are also published to
	/// its projection cache; a memo the search owns would only repeat `projected`.
	caller_memo: bool = false,
	/// `State.projected` for the input, which has no table entry until serialized.
	input_projected: [3][2]u32 = @splat(@splat(unknown)),
	edges: ?ir.Graph = null,
	session: *FeedbackSession,
	stats: *ExploreStats,
	states: std.StringArrayHashMapUnmanaged(State) = .empty,
	current: ?*Agenda = null,
	/// One scratch and one decode cache for every feedback search: they are
	/// stepped one at a time and keep nothing in either between steps.
	feedback_scratch: std.heap.ArenaAllocator = .init(std.heap.page_allocator),
	feedback_decoded: feedback.Decoded = .init(std.heap.page_allocator),
	work_limit: bool = false,
	feedback_jobs: std.ArrayList(*Feedback) = .empty,
	best: usize = 0,
	feedback_bytes: usize = 0,
	memory_limit: bool = false,
	/// `retained()` when extended work first ran.
	extended_from: ?usize = null,
	/// The record `uniformDistance` last worked from; it runs once per record.
	uniform_tried: ?usize = null,
	/// The same for `fixedAsDynamic`.
	dynamic_tried: ?usize = null,
	/// Whether `fixedParse` has run; it runs at most once per search.
	fixed_parsed: bool = false,
	/// Whether a stored price could have decided anything in this search. Set
	/// from the start for a stored input, whose own price depends on `offset`,
	/// and for a caller's memo, whose projection cache replays reads that were
	/// not evaluated here; otherwise set by `optimizeBlockCfg` when stored comes
	/// within reach of its cheapest other candidate at any of the eight offsets.
	/// The stored price is the only one that depends on `offset`, and
	/// `optimizeBlockCfg` is the only place a stored candidate is built. While
	/// this stays unset no candidate is stored, every comparison comes out the
	/// same at every offset, and the result is offset-free (`OptResult`).
	/// `record` and `optimizeBlock` panic on a stored candidate or result while
	/// it is unset, so a path that builds stored without passing the criterion
	/// fails loudly instead of being reported offset-free.
	stored_in_reach: bool,

	/// `run` retires every agenda it starts unless an error interrupts it.
	fn deinit(self: *BlockSearch) void {
		self.releaseFeedback(0);
		if (self.edges) |edges| reparse.freeOwned(edges);
		self.feedback_scratch.deinit();
		self.feedback_decoded.deinit();
		var live = self.current;
		while (live) |top| {
			live = top.parent;
			top.deinit();
		}
	}

	/// The agenda whose work is running; older ones wait as its ancestors.
	fn agenda(self: *const BlockSearch) *Agenda {
		return self.current.?;
	}

	fn releaseFeedback(self: *BlockSearch, first: usize) void {
		for (self.feedback_jobs.items[first..]) |job| if (job.live) self.retire(job);
		self.feedback_jobs.shrinkRetainingCapacity(first);
	}

	fn retire(self: *BlockSearch, job: *Feedback) void {
		job.search.deinit();
		job.live = false;
		self.measure(job);
	}

	/// A job's size changes only when it is stepped, so each step re-measures
	/// that one job; summing every suspended search each step would not scale.
	fn measure(self: *BlockSearch, job: *Feedback) void {
		const now = if (job.live) job.search.retainedBytes() else 0;
		self.feedback_bytes = self.feedback_bytes - job.bytes + now;
		job.bytes = now;
	}

	/// Search state that grows with the work done: candidates, agendas, the
	/// match graph and suspended feedback searches with their working storage.
	/// The block's own per-step scratch and the memo's bounded slots are not
	/// search state and are not counted.
	fn retained(self: *const BlockSearch) usize {
		var bytes = self.arena.queryCapacity() + self.feedback_bytes + self.feedback_scratch.queryCapacity() + self.feedback_decoded.capacity();
		if (self.edges) |edges| bytes += reparse.ownedBytes(edges);
		var live = self.current;
		while (live) |top| : (live = top.parent) bytes += top.bytes();
		return bytes;
	}

	fn block(self: *BlockSearch, id: usize) !Block {
		if (id == 0) return self.input;
		return blockFromBytes(self.scratch.allocator(), self.states.keys()[id]);
	}

	fn state(self: *const BlockSearch, id: usize) State {
		if (id == 0) return .{ .bits = self.input_bits, .eligible = true, .reparsable = self.canReparse(self.input) };
		return self.states.values()[id];
	}

	fn bits(self: *const BlockSearch, id: usize) i64 { return self.state(id).bits; }

	fn encoded(self: *BlockSearch, id: usize) ![]const u8 {
		if (self.states.count() == 0) {
			std.debug.assert(id == 0);
			// The input already has an IR. Do not serialize it until a consumer needs bytes.
			try self.states.putNoClobber(self.a, try blockBytes(self.a, self.input), self.state(0));
		}
		return self.states.keys()[id];
	}

	fn claim(self: *BlockSearch, recipe: Recipe, operation: Operation) bool {
		const done = &self.agenda().seen.getPtr(@intCast(recipe.state)).?.done[recipe.floor];
		if (done.contains(operation)) return false;
		done.insert(operation);
		return true;
	}

	fn record(self: *BlockSearch, bytes: []const u8) !usize {
		_ = try self.encoded(0);
		const entry = try self.states.getOrPut(self.a, bytes);
		const id = entry.index;
		if (!entry.found_existing) {
			entry.key_ptr.* = try self.a.dupe(u8, bytes);
			const candidate = try self.block(id);
			if (candidate.body == .stored and !self.stored_in_reach) @panic("stored candidate in a search reported offset-free");
			entry.value_ptr.* = .{ .bits = try blockCost(self.offset, candidate),
				.eligible = satisfiesDistFloor(candidate, self.input, self.options.min_dist_codes),
				.reparsable = self.canReparse(candidate) };
			if (entry.value_ptr.eligible and entry.value_ptr.bits < self.bits(self.best)) {
				self.program.check(candidate);
				self.best = id;
			}
		}
		std.debug.assert(!entry.value_ptr.eligible or entry.value_ptr.bits >= self.bits(self.best));
		return self.offer(id);
	}

	fn offer(self: *BlockSearch, id: usize) !usize {
		const seen = try self.agenda().seen.getOrPut(Agenda.allocator, @intCast(id));
		if (seen.found_existing) return id;
		seen.value_ptr.* = .{};
		if (self.options.search_budget != 0 and self.state(id).reparsable) {
			const floors: []const u8 = if (self.options.min_dist_codes == 0) &.{0} else &.{ 0, self.options.min_dist_codes };
			for (floors) |floor| {
				const recipe: Recipe = .{ .state = id, .floor = floor };
				try self.agenda().pending.append(.{ .polish = recipe });
				try self.agenda().pending.append(.{ .walk = .{ .recipe = recipe, .seed = id, .best = id } });
			}
			if (!self.state(id).eligible) try self.agenda().pending.append(.{ .repair = id });
		}
		return id;
	}

	/// Where a read's result is remembered. Invalidated by the next `record`.
	fn projection(self: *BlockSearch, id: usize, floor: u8, grade: ExploreRead.Grade) *u32 {
		const g = @intFromEnum(grade);
		return if (id == 0) &self.input_projected[floor][g] else &self.states.values()[id].projected[floor][g];
	}

	fn callerProjections(self: *BlockSearch, floor: u8) ?*ProjectionMemo {
		return if (self.caller_memo) &self.memo.?.projection[floor] else null;
	}

	fn project(self: *BlockSearch, id: usize, floor: u8, grade: ExploreRead.Grade) !usize {
		const a = self.scratch.allocator();
		const p = self.polisher(floor);
		const shared = self.callerProjections(floor);
		const g = @intFromEnum(grade);
		if (grade == .full and self.state(id).polished[floor]) {
			self.stats.hits[g] += 1;
			return id;
		}
		// An assembled read is the candidate itself; there is nothing to remember.
		if (grade != .assemble) {
			const known = self.projection(id, floor, grade).*;
			if (known != unknown) {
				// A read can only have produced the input or a recorded candidate.
				std.debug.assert(known == 0 or known < self.states.count());
				self.stats.hits[g] += 1;
				return self.offer(known);
			}
		}
		if (shared) |cache| {
			try cache.bind(self.program.raw(), self.program.prior(), p);
			if (cache.caches[g].get(try self.encoded(id))) |value| {
				self.stats.hits[g] += 1;
				const result = try self.record(value);
				self.projection(id, floor, grade).* = @intCast(result);
				return result;
			}
		}
		self.stats.reads[g] += 1;
		const normalized = try self.block(id);
		const polished = try self.evaluate(normalized, floor, grade);
		std.debug.assert(polished.bits <= self.bits(id));
		// Both polish grades retain their input on ties.
		const result = if (polished.bits == self.bits(id)) id else try self.record(try blockBytes(a, polished.block));
		if (self.bits(result) != polished.bits) @panic("reparse serialized cost mismatch");
		if (grade == .full and result != 0) self.states.values()[result].polished[floor] = true;
		if (grade != .assemble) {
			self.projection(id, floor, grade).* = @intCast(result);
			if (shared) |cache| try cache.remember(grade, try self.encoded(id), try self.encoded(result));
		}
		return result;
	}

	// Evaluation alone does not admit candidates or schedule their continuations.
	fn evaluate(self: *BlockSearch, normalized: Block, floor: u8, grade: ExploreRead.Grade) !OptResult {
		const a = self.scratch.allocator();
		const p = self.polisher(floor);
		return switch (grade) {
			.full => try optimizeBlockFast(p, a, self.sub, self.polish_states, normalized, self.program),
			.single => blk: {
				// One classic configuration pass: no restart closure or expanded seed portfolio.
				std.debug.assert(!p.extra_seeds);
				_ = self.sub.reset(SCRATCH_RESET);
				const pc = try precomputeBlock(self.sub.allocator(), normalized, self.program);
				const pass = try optimizeBlockCfg(p, self.sub.allocator(), normalized, pc);
				self.program.check(pass.block);
				break :blk pass;
			},
			.assemble => blk: {
				// No optimization: the candidate's own exact cost is the read.
				self.program.check(normalized);
				break :blk .{ .block = normalized, .raw = self.program.raw(), .bits = try blockCost(self.offset, normalized) };
			},
		};
	}

	fn context(self: *BlockSearch, floor: u8) !ReparseContext {
		if (self.edges == null) self.edges = try reparse.candidatesOwned(self.program);
		const p = self.polisher(floor);
		if (self.callerProjections(floor)) |shared| try shared.bind(self.program.raw(), self.program.prior(), p);
		return .{ .polisher = p, .read = self.options.explore_read, .stats = self.stats,
			.graph = self.edges.?, .search = self };
	}

	fn compatible(self: *BlockSearch, id: usize) !void {
		if (self.state(id).eligible) return;
		// These are independent construction routes, not an alternative return.
		try self.agenda().primary.append(.{ .polish = .{ .state = self.agenda().seed, .floor = self.options.min_dist_codes } });
		try self.agenda().primary.append(.{ .repair = id });
	}

	fn canReparse(self: *const BlockSearch, candidate: Block) bool {
		return self.options.reparse and candidate.body == .huff and
			self.program.raw().len >= 3 and self.program.raw().len <= REPARSE_MAX_RAW;
	}

	/// Advance one operation; duplicates and inapplicable work do not spend budget.
	fn step(self: *BlockSearch, work: Work, primary: bool) !bool {
		const sa = self.scratch.allocator();
		const queue = if (primary) &self.agenda().primary else &self.agenda().pending;
		switch (work) {
			.polish => |recipe| {
				if (!self.claim(recipe, .polish)) return false;
				const id = try self.project(recipe.state, recipe.floor, .full);
				if (self.state(id).reparsable) try queue.append(.{ .walk = .{
					.recipe = .{ .state = id, .floor = recipe.floor }, .seed = id, .best = id } })
				else try self.compatible(id);
			},
			.repair => |id| {
				if (!self.claim(.{ .state = id, .floor = self.options.min_dist_codes }, .repair)) return false;
				std.debug.assert(!self.state(id).eligible);
				const repaired = try repairDistFloor(self.polisher(self.options.min_dist_codes), sa, try self.block(id));
				const repaired_id = try self.record(try blockBytes(sa, repaired));
				std.debug.assert(self.state(repaired_id).eligible);
				try queue.append(.{ .polish = .{ .state = repaired_id, .floor = self.options.min_dist_codes } });
			},
			.walk => |walk| {
				if (!self.state(walk.recipe.state).reparsable) return false;
				// Cheap reads may confirm against this walk's record, so their
				// successor is not determined by encoding and floor alone.
				const read = self.options.explore_read;
				const share = read.grade == .full or read.winner_always;
				const fresh = !share or self.claim(walk.recipe, .walk);
				const id = if (fresh) blk: {
					var ctx = try self.context(walk.recipe.floor);
					const chosen = try ctx.step(sa, try self.block(walk.recipe.state), self.bits(walk.best));
					const result = try self.record(try blockBytes(sa, chosen));
					self.agenda().seen.getPtr(@intCast(walk.recipe.state)).?.next[walk.recipe.floor] = @intCast(result);
					break :blk result;
				} else blk: {
					const known = self.agenda().seen.getPtr(@intCast(walk.recipe.state)).?.next[walk.recipe.floor];
					std.debug.assert(known != unknown);
					break :blk @as(usize, known);
				};
				// Reuse the transition, not the caller's remaining rounds or record.
				var next = walk;
				next.recipe.state = id;
				next.remaining -= 1;
				if (self.bits(id) < self.bits(next.best)) next.best = id;
				if (next.remaining != 0 and id != walk.recipe.state and self.state(id).reparsable)
					try queue.append(.{ .walk = next })
				else try self.finishWalk(next, queue);
				return fresh;
			},
			.feedback => |job| {
				var ctx = try self.context(job.recipe.floor);
				const before = job.search.best.bits;
				const status = try job.search.step(&ctx);
				self.work_limit = self.work_limit or job.search.work_limit;
				const limit = self.session.options.evaluations;
				const limited = job.search.evaluations >= limit or job.search.turns >= 8 *| limit;
				if (primary and limited) self.session.stats.budget_stops += 1;
				if (primary and (status != .progress or limited)) {
					const id = try self.record(job.search.best.bytes);
					if (self.bits(id) < self.bits(job.recipe.state))
						try queue.append(.{ .polish = .{ .state = id, .floor = job.recipe.floor } })
					else try self.compatible(id);
				} else if (!primary and job.search.best.bits < before) {
					const id = try self.record(job.search.best.bytes);
					try queue.append(.{ .polish = .{ .state = id, .floor = job.recipe.floor } });
				}
				if (status == .progress and primary and !limited) {
					try self.agenda().primary.append(work);
					self.measure(job);
				} else if (status == .progress and self.options.search_budget != 0 and !self.memory_limit) {
					try self.agenda().pending.append(work);
					self.measure(job);
				} else self.retire(job);
			},
		}
		return true;
	}

	fn finishWalk(self: *BlockSearch, walk: Walk, queue: *Queue) !void {
		if (self.bits(walk.best) < self.bits(walk.seed)) {
			try queue.append(.{ .polish = .{ .state = walk.best, .floor = walk.recipe.floor } });
			return;
		}
		const recipe: Recipe = .{ .state = walk.best, .floor = walk.recipe.floor };
		if (!self.claim(recipe, .feedback)) return;
		const seed = try self.block(walk.best);
		if (self.session.options.evaluations == 0 or self.program.raw().len > self.session.options.max_raw or
			seed.body != .huff or seed.body.huff.is_fixed) {
			try self.compatible(walk.best);
			return;
		}
		const job = try self.a.create(Feedback);
		job.* = .{ .search = undefined, .recipe = recipe, .index = @intCast(self.feedback_jobs.items.len) };
		var ctx = try self.context(recipe.floor);
		try job.search.init(seed, ctx.graph, ctx.polisher.encoder(), self.offset, self.session, &self.feedback_scratch, &self.feedback_decoded);
		errdefer job.search.deinit();
		if (self.options.search_budget != 0) {
			job.search.options.evaluations = std.math.maxInt(usize);
			job.search.options.contexts = std.math.maxInt(usize);
			if (self.options.search_budget == null) job.search.chart_stats.max_heap_entries = std.math.maxInt(usize);
		}
		try queue.append(.{ .feedback = job });
		try self.feedback_jobs.append(self.a, job);
		self.measure(job);
	}

	fn polisher(self: *BlockSearch, floor: u8) Polisher {
		return .{ .floor = floor, .memo = self.memo, .offset = self.offset, .pad = self.options.padding == .candidates,
			.stored_in_reach = &self.stored_in_reach };
	}

	/// `Options.padding == .record`: zero-pad the record's literal table; true
	/// if that produced a new record. Padding changes no codeword, so this
	/// mode keeps it out of the search's working states, where a padded,
	/// cheaper intermediate displaces routes to smaller results and the span
	/// search runs on every evaluated configuration.
	fn pad(self: *BlockSearch) !bool {
		const sa = self.scratch.allocator();
		const record_block = try self.block(self.best);
		if (record_block.body != .huff or record_block.body.huff.is_fixed) return false;
		var huff = record_block.body.huff;
		var found = false;
		// Both header seed sets, as the classic and T24 configurations would.
		for ([_]bool{ false, true }) |extra_seeds| {
			var p = self.polisher(self.options.min_dist_codes);
			p.extra_seeds = extra_seeds;
			if (try paddedHeaderOf(p, sa, huff)) |padded| {
				huff = padded;
				found = true;
			}
		}
		if (!found) return false;
		const before = self.best;
		const id = try self.record(try blockBytes(sa, .{ .is_last = record_block.is_last, .body = .{ .huff = huff } }));
		if (self.best != id or self.bits(id) >= self.bits(before)) @panic("padded record is not an improvement");
		return true;
	}

	/// Record the cheapest single fixed block, the match graph's shortest path
	/// under the fixed code's prices; true if that is a new record. Reparsing
	/// otherwise prices by the trees of the state it starts from, so a search
	/// whose states are all dynamic or stored never tries this parse. Fixed
	/// blocks win only on small blocks (`FIXED_PARSE_MAX_RAW`).
	fn fixedParse(self: *BlockSearch) !bool {
		if (self.fixed_parsed) return false;
		self.fixed_parsed = true;
		const raw_len = self.program.raw().len;
		if (!self.options.reparse or !self.options.fixed_parse or raw_len < 3 or raw_len > FIXED_PARSE_MAX_RAW) return false;
		if (self.edges == null) self.edges = try reparse.candidatesOwned(self.program);
		const sa = self.scratch.allocator();
		const candidate = fixedHuffBlock(try fixedPriceParse(sa, self.edges.?), self.input.is_last);
		// Compared before recording: a candidate that loses must not enter the
		// candidate table or schedule work, so that it changes nothing at all.
		if (try blockCost(self.offset, candidate) >= self.bits(self.best)) return false;
		const id = try self.record(try blockBytes(sa, candidate));
		std.debug.assert(id == self.best);
		self.stats.fixed_parse_records += 1;
		return true;
	}

	/// Record the block without matches under a uniform complete distance code
	/// (`encoding.uniform_dist_codes`, `polishUniform`); true if that is a new
	/// record. From a record that is such a block already, its own codes are
	/// the start; from any other record, all literals under frequency-derived
	/// lengths, when their payload could win under the smallest header there
	/// is.
	///
	/// The ordinary search prices a matchless block with the floor's dummy
	/// alone. Offering it these codes there changes the price of every
	/// matchless candidate it compares and so the path it takes, and the
	/// paths it would no longer take include ones that end smaller (measured:
	/// 15 bits on a 1.4 KiB corpus block). So this runs like `fixedParse`,
	/// after the search has converged, and a candidate that is not strictly
	/// cheaper changes nothing. It runs again from each record it leads to:
	/// that is what a second call on the output would do, and the output must
	/// be a fixed point.
	///
	/// Without reparsing (`--fast`) the work is bounded by the size of the
	/// literal/length code (`UNIFORM_FAST_MAX_SYMBOLS`): above it no
	/// all-literal start is built and nothing is polished beside a code that
	/// starts no cheaper.
	fn uniformDistance(self: *BlockSearch) !bool {
		if (!self.options.uniform_dist or self.uniform_tried == self.best) return false;
		self.uniform_tried = self.best;
		const sa = self.scratch.allocator();
		const p = self.polisher(self.options.min_dist_codes);
		const record_block = try self.block(self.best);
		const record_bits = self.bits(self.best);
		var thorough = self.options.reparse;
		const seed: Huff = seed: {
			if (record_block.body == .huff and !record_block.body.huff.is_fixed) {
				const huff = record_block.body.huff;
				for (huff.tokens) |token| {
					if (token == .match) break;
				} else {
					thorough = thorough or countNonzero(huff.ll_lengths) <= UNIFORM_FAST_MAX_SYMBOLS;
					break :seed huff;
				}
			}
			const raw = self.program.raw();
			var counts: [286]u32 = @splat(0);
			for (raw) |byte| counts[byte] += 1;
			counts[common.EOB] = 1;
			var coded: usize = 0;
			for (counts) |count| coded += @intFromBool(count != 0);
			thorough = thorough or coded <= UNIFORM_FAST_MAX_SYMBOLS;
			if (!thorough) return false;
			var lengths: [286]u8 = undefined;
			encoding.freqToLengths(&counts, 15, &lengths);
			var payload: i64 = 0;
			for (counts, lengths) |count, length| payload += @as(i64, count) * length;
			if (payload + MIN_DYNAMIC_HEADER_BITS >= record_bits) return false;
			break :seed (try p.encoder().complete(sa, try litTokens(sa, raw), self.input.is_last, .{})).body.huff;
		};
		const lengths = (try polishUniform(p, sa, seed, thorough)) orelse return false;
		const built = try p.encoder().header(sa, lengths.ll, lengths.dist, .full);
		var huff = seed;
		huff.ll_lengths = lengths.ll;
		huff.dist_lengths = lengths.dist;
		huff.cl_lengths = built.cl_lengths;
		huff.cl_entries = built.entries.items;
		huff.encoding = null;
		const candidate: Block = .{ .is_last = self.input.is_last, .body = .{ .huff = huff } };
		// Compared before recording, as in `fixedParse`.
		if (try blockCost(self.offset, candidate) >= record_bits) return false;
		const id = try self.record(try blockBytes(sa, candidate));
		std.debug.assert(id == self.best);
		self.stats.uniform_dist_records += 1;
		return true;
	}

	/// Record a fixed record's tokens under frequency-derived dynamic codes,
	/// polished; true if that is a new record. The portfolio polishes only its
	/// winner, so where the fixed code wins before any polish the dynamic
	/// candidate is dropped unpolished, though a few equalized lengths can
	/// shrink its header by more than the difference. Tried like `fixedParse`,
	/// after the search has converged, and once for each fixed record.
	fn fixedAsDynamic(self: *BlockSearch) !bool {
		if (!self.options.fixed_as_dynamic or self.dynamic_tried == self.best) return false;
		self.dynamic_tried = self.best;
		const record_block = try self.block(self.best);
		if (record_block.body != .huff or !record_block.body.huff.is_fixed) return false;
		const sa = self.scratch.allocator();
		const p = self.polisher(self.options.min_dist_codes);
		const seed = (try p.encoder().complete(sa, record_block.body.huff.tokens, self.input.is_last, .{})).body.huff;
		// Frequency-derived lengths have the smallest payload; only the header
		// can shrink.
		const record_bits = self.bits(self.best);
		if (try dynBlockCost(seed) - try encoding.headerBitCost(seed) + MIN_DYNAMIC_HEADER_BITS >= record_bits) return false;
		const candidate: Block = .{ .is_last = self.input.is_last, .body = .{ .huff = (try polishedOf(p, sa, seed)) orelse seed } };
		if (try blockCost(self.offset, candidate) >= record_bits) return false;
		const id = try self.record(try blockBytes(sa, candidate));
		std.debug.assert(id == self.best);
		self.stats.fixed_as_dynamic_records += 1;
		return true;
	}

	fn start(self: *BlockSearch, id: usize, parent: ?*Agenda) !void {
		const fresh = try self.a.create(Agenda);
		fresh.* = .{ .parent = parent, .seed = id, .incumbent = id, .feedback_start = self.feedback_jobs.items.len };
		self.current = fresh;
		_ = try self.offer(id);
		try fresh.primary.append(.{ .polish = .{ .state = id, .floor = 0 } });
	}

	fn run(self: *BlockSearch) !void {
		try self.start(0, null);
		while (true) {
			_ = self.scratch.reset(SCRATCH_RESET);
			const bytes = self.retained();
			self.stats.peak_search_bytes = @max(self.stats.peak_search_bytes, bytes);
			// Sticky: the candidate arena never shrinks, so resuming extended work
			// after a release would only run back into the limit.
			if (self.options.search_memory) |limit| self.memory_limit = self.memory_limit or bytes > limit;
			if (self.options.memory_pressure) |pressure| {
				// The size test comes first: it is free, and a search inside its
				// exemption then never asks the caller for a reading.
				if (bytes >= (self.extended_from orelse bytes) +| pressure.exempt and pressure.isHigh())
					self.memory_limit = true;
			}
			const live = self.agenda();
			if (live.primary.empty() and self.best != live.incumbent) {
				// Finish the new record's own budget before resuming older work.
				try self.start(self.best, live);
				continue;
			}
			if (live.primary.pop(self.feedback_jobs.items)) |work| {
				_ = try self.step(work, true);
			} else if (!live.pending.empty() and !self.memory_limit and
				(self.options.search_budget == null or live.steps < self.options.search_budget.?)) {
				if (self.extended_from == null) self.extended_from = bytes;
				if (try self.step(live.pending.pop(self.feedback_jobs.items).?, false)) {
					live.steps += 1;
					self.stats.frontier_steps += 1;
				}
			} else {
				// Before the first agenda retires, pad the record. A padded record
				// then gets its own agenda at the top of the loop, as any other:
				// a second call starting from the padded block can find more, and
				// the output must be a fixed point of this one.
				if (self.options.padding == .record and live.parent == null and try self.pad()) continue;
				// Then, once, the fixed-code parse. Tried only after the search
				// has converged, a candidate that is not strictly cheaper than
				// the record leaves the search exactly as it would be without
				// it; one that is gets its own agenda like any new record. The
				// parse depends only on the block's bytes and history, so a
				// second call on the output meets the same candidate and finds
				// it no cheaper: the output stays a fixed point.
				if (live.parent == null and try self.fixedParse()) continue;
				// Last, on the same terms, the two candidates that need no
				// match graph: a block without matches under a uniform
				// distance code, and a fixed record's tokens under dynamic
				// codes. Each runs once for every record, so one may follow
				// a record the other made.
				if (live.parent == null and try self.uniformDistance()) continue;
				if (live.parent == null and try self.fixedAsDynamic()) continue;
				self.work_limit = self.work_limit or !live.pending.empty();
				// Child agendas append their jobs while the parent is suspended.
				self.releaseFeedback(live.feedback_start);
				self.current = live.parent;
				live.deinit();
				(self.current orelse break).incumbent = self.best;
			}
		}
		std.debug.assert(self.feedback_jobs.items.len == 0);
		if (self.options.reparse and self.options.search_budget != 0) {
			self.stats.frontier_states += @max(1, self.states.count());
			if (self.work_limit) self.stats.frontier_limited += 1
			else self.stats.frontier_exhausted += 1;
			if (self.memory_limit) self.stats.memory_stops += 1;
		}
	}
};

/// What a block search's memory grows with, read off the block before the
/// search starts.
const SearchSize = struct {
	/// Decoded bytes.
	raw: usize,
	literals: usize,
	matches: usize,

	/// `raw` is the number of bytes `block` decodes to.
	fn of(block: Block, raw: usize) SearchSize {
		const tokens = switch (block.body) {
			// The search reads a stored block as one literal a byte.
			.stored => return .{ .raw = raw, .literals = raw, .matches = 0 },
			.huff => |h| h.tokens,
		};
		var literals: usize = 0;
		for (tokens) |token| literals += @intFromBool(token == .lit);
		return .{ .raw = raw, .literals = literals, .matches = tokens.len - literals };
	}
};

/// Bytes one block search of the ordinary schedule is expected to hold at its
/// peak, for `MemoryPressure.reserve`: an estimate fitted from above to
/// measurements, not a derived bound. An input can exceed it.
///
/// What it charges for. A search keeps several copies of the token stream at
/// eight bytes a token, in arenas that grow by half: `optimizeBlockCfg` and
/// `buildStreamPortfolio` hold one per candidate stream. A match costs more
/// than a literal: its `MatchInfo` and histogram (`precomputeMatchLits`), and
/// the literals it becomes in the streams that take it apart, up to one per
/// decoded byte. That is why a match is charged several times what a literal
/// is; the worst inputs are bytes of which nine in ten are equal, whose
/// matches cost about what their literals do. A reparsed block adds the match
/// graph (up to thirty edges a position), the shortest path's arrays and the
/// parses, which follow decoded bytes and tokens. Above `REPARSE_MAX_RAW`
/// nothing is reparsed, so every mode takes the second formula there.
///
/// Measured: peak RSS at `-j1` of single-block inputs from the process's start
/// to the end of its first search, less the 2.5 MB an idle process holds, so
/// the input and its parsed block are included. 2,400 corpus blocks (the 300
/// largest, 2,100 at random) and 323 generated inputs in all three modes, and
/// 2,080 more generated ones with `--fast`, 933 of them by default as well. The
/// generated ones are literals only, uniform and skewed bytes over small
/// alphabets, text, machine code, hex, base64 and random data with repeats,
/// 4 KiB to 4 MiB, each as one fixed block. The constants were fixed before
/// the last 360 of them were drawn. No sample exceeds the result. The largest
/// peaks in MB, corpus / generated:
///
///     decoded up to  32 KiB  128 KiB  256 KiB  512 KiB   1 MiB    2 MiB
///     default         17/21    32/42    41/78   69/172  108/335   15/564
///     --fast           6/10    14/33    10/60    9/118   13/291   17/571
///     --multi-start   21/22    34/48    61/94  119/186  215/366   17/565
///
/// The samples closest to it: `--multi-start`, 1,958 bytes, 21 of 22 MB;
/// `--fast`, skewed bytes, 1.35 MB decoded, 218 of 242 MB; by default, a corpus
/// block, 772,628 bytes, 97 of 116 MB. The loosest are small or sparse blocks,
/// which hold a tenth of it or less. That is the price of deciding before a
/// search starts: once it runs it cannot be made to give memory back, so a
/// budget that binds runs fewer searches at once than fit.
///
/// Not covered: extended work (`search_budget` other than 0), which grows
/// without bound and which `MemoryPressure.high` stops instead, and what a
/// thread holds outside its searches: the input file, the output, the parsed
/// and decoded block it waits with (about 20 bytes a token), and what the
/// boundary search uses.
fn expectedBytes(options: Options, size: SearchSize) usize {
	const reparsed = options.reparse and size.raw <= REPARSE_MAX_RAW;
	const base: usize = if (reparsed) 20 << 20 else 12 << 20;
	const per_literal: usize = if (reparsed) 240 else 160;
	const per_byte: usize = if (!reparsed) 14 else if (options.multi_start) 232 else 96;
	return base +| per_literal *| size.literals +| 1440 *| size.matches +| per_byte *| size.raw;
}

/// Bytes `emitBlock` is expected to hold while it plans cuts: the block, its
/// decoded bytes, and prices, offsets and estimates of 21 bytes a token, in
/// arenas that grow by half. The base covers what the thread's search arenas
/// kept (`IDLE_RETAIN_LIMIT`).
fn expectedPlanBytes(size: SearchSize) usize {
	return (8 << 20) +| 64 *| (size.literals + size.matches) +| 6 *| size.raw;
}

/// Bytes it is expected to hold while it searches the pieces of plans it may
/// take: that, the pieces found so far for up to three plans, and the largest
/// search. A piece of a block too large to reparse can be small enough for it
/// and need more than the whole block's search did.
fn expectedPieceBytes(options: Options, size: SearchSize, plans: []const CutPlanner.Plan) usize {
	var largest: usize = 0;
	for (plans) |plan| for (plan.pieces, plan.parts) |piece, part| {
		if (part.body == .huff) largest = @max(largest, expectedBytes(options, .of(part, piece.to - piece.from)));
	};
	return expectedPlanBytes(size) +| 40 *| (size.literals + size.matches) +| largest;
}

/// Search one block, holding a `MemoryPressure` reservation for it while
/// `options.memory_pressure` is set. `sub` and `states` hold nothing the
/// caller needs, and are left with no more than their retained capacity: what
/// the reservation covered is given back with it.
fn optimizeBlock(options: Options, alloc: std.mem.Allocator, sub: *std.heap.ArenaAllocator, states: *[2]std.heap.ArenaAllocator, block: Block, prior: []const u8, offset: u3) !OptResult {
	const program = try ir.Program.decode(alloc, block, prior);
	const pressure = options.memory_pressure orelse return searchBlock(options, alloc, sub, states, block, program, offset);
	const bytes = expectedBytes(options, .of(block, program.raw().len));
	reserveIdle(pressure, bytes, sub, states);
	defer pressure.release(bytes);
	defer trimArenas(sub, states, .{ .retain_with_limit = IDLE_RETAIN_LIMIT });
	return searchBlock(options, alloc, sub, states, block, program, offset);
}

/// Reserve `bytes`, giving the arenas' retained capacity back first if that
/// means waiting: a waiting thread's memory is in nobody's reservation.
fn reserveIdle(pressure: *MemoryPressure, bytes: usize, sub: *std.heap.ArenaAllocator, states: *[2]std.heap.ArenaAllocator) void {
	if (pressure.tryReserve(bytes)) return;
	trimArenas(sub, states, .free_all);
	pressure.reserve(bytes);
}

fn trimArenas(sub: *std.heap.ArenaAllocator, states: *[2]std.heap.ArenaAllocator, mode: std.heap.ArenaAllocator.ResetMode) void {
	_ = sub.reset(mode);
	for (states) |*state| _ = state.reset(mode);
}

/// The block search proper, with `Options.multi_start`'s further searches.
/// The caller holds the block's reservation, if any.
fn searchBlock(options: Options, alloc: std.mem.Allocator, sub: *std.heap.ArenaAllocator, states: *[2]std.heap.ArenaAllocator, block: Block, program: ir.Program, offset: u3) !OptResult {
	var best = try searchFrom(options, alloc, sub, states, block, program, offset);
	const raw = program.raw();
	if (!options.multi_start or !options.reparse or raw.len < 3 or raw.len > MULTI_START_MAX_RAW) return best;
	// Each further search starts from another encoding of the same bytes and
	// is a whole block search of its own: its own candidate table, agendas
	// and (unless the caller supplies one) memo. The first search is
	// therefore exactly the search without this option, and every search is
	// determined by its start, the bytes, history and offset. An alternative
	// result replaces the incumbent only when strictly cheaper, in the order
	// literal, fixed-parse. A second call from the output repeats the same
	// further searches, which found nothing cheaper than that output, so the
	// output is a fixed point when the first search's is.
	var inner = options;
	inner.multi_start = false;
	// Each start lives only as long as its own search: a literal start is
	// eight bytes per decoded byte.
	for (0..2) |i| {
		var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
		defer arena.deinit();
		const sa = arena.allocator();
		const tokens = if (i == 0) try litTokens(sa, raw) else tokens: {
			const graph = try reparse.candidatesOwned(program);
			defer reparse.freeOwned(graph);
			break :tokens try fixedPriceParse(sa, graph);
		};
		const start = fixedHuffBlock(tokens, block.is_last);
		// A start that is the input, or the literal start again (a parse
		// without matches), would repeat a search.
		if (sameFixedTokens(start, block) or (i == 1 and allLiterals(tokens))) continue;
		const found = try searchFrom(inner, alloc, sub, states, start, program, offset);
		const taken = found.bits < best.bits;
		best = preferStart(best, found);
		if (taken) if (options.stats) |stats| {
			if (i == 0) stats.multi_start_literal += 1 else stats.multi_start_fixed += 1;
		};
	}
	return best;
}

/// The incumbent, or `found` if strictly cheaper. Offset-free only if both
/// searches were: a losing search whose result depends on the offset might
/// win at another one.
fn preferStart(incumbent: OptResult, found: OptResult) OptResult {
	var result = if (found.bits < incumbent.bits) found else incumbent;
	result.offset_free = incumbent.offset_free and found.offset_free;
	return result;
}

test "a further start replaces the incumbent only when cheaper, and is offset-free only with it" {
	const block = fixedHuffBlock(&.{}, true);
	for ([_]i64{ 9, 10, 11 }) |bits| {
		for ([_]bool{ false, true }) |incumbent_free| {
			for ([_]bool{ false, true }) |found_free| {
				const incumbent: OptResult = .{ .block = block, .raw = "incumbent", .bits = 10, .offset_free = incumbent_free };
				const found: OptResult = .{ .block = block, .raw = "found", .bits = bits, .offset_free = found_free };
				const result = preferStart(incumbent, found);
				try std.testing.expectEqualStrings(if (bits < 10) "found" else "incumbent", result.raw);
				try std.testing.expectEqual(@min(bits, 10), result.bits);
				try std.testing.expectEqual(incumbent_free and found_free, result.offset_free);
			}
		}
	}
}

fn allLiterals(tokens: []const Token) bool {
	for (tokens) |token| if (token == .match) return false;
	return true;
}

/// Whether `a` and `b` are both fixed blocks of the same tokens.
fn sameFixedTokens(a: Block, b: Block) bool {
	return a.body == .huff and a.body.huff.is_fixed and b.body == .huff and b.body.huff.is_fixed and
		tokensEqual(a.body.huff.tokens, b.body.huff.tokens);
}

/// One block search from `block`.
fn searchFrom(options: Options, alloc: std.mem.Allocator, sub: *std.heap.ArenaAllocator, states: *[2]std.heap.ArenaAllocator, block: Block, program: ir.Program, offset: u3) !OptResult {
	var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer arena.deinit();
	var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer scratch.deinit();
	var memo: ?OptimizerMemo = if (options.memo == null)
		OptimizerMemo.init(std.heap.page_allocator, 8192) catch |err| switch (err) {
			error.InvalidCapacity => unreachable,
			error.OutOfMemory => return error.OutOfMemory,
		}
	else null;
	defer if (memo) |*owned| owned.deinit();
	var session: FeedbackSession = .{ .a = arena.allocator(), .record_trials = false,
		.options = .{ .evaluations = FEEDBACK_EVALUATIONS, .order = options.feedback_policy.order, .cheap_contexts = options.feedback_policy.cheap_contexts } };
	var stats: ExploreStats = .{};
	var search: BlockSearch = .{ .arena = &arena, .a = arena.allocator(), .scratch = &scratch, .options = options,
		.input = block, .input_bits = try blockCost(offset, block), .program = program, .offset = offset, .sub = sub, .polish_states = states,
		.memo = if (memo) |*owned| owned else options.memo, .caller_memo = options.memo != null,
		.session = options.feedback_session orelse &session, .stats = options.stats orelse &stats,
		.stored_in_reach = block.body == .stored or options.memo != null };
	defer search.deinit();
	try search.run();
	// Standalone candidate serialization cannot retain input padding at another offset.
	const result = if (search.best == 0) try dupeBlock(alloc, block)
		else try blockFromBytes(alloc, search.states.keys()[search.best]);
	const offset_free = !search.stored_in_reach;
	if (result.body == .stored and offset_free) @panic("stored block search result reported offset-free");
	return .{ .block = result, .raw = program.raw(), .bits = search.bits(search.best), .offset_free = offset_free };
}

/// Restart the full portfolio from each strictly cheaper emitted winner.
/// Alternating state arenas retain only the current and next pass; their
/// capacity is reused across blocks by the fused stream driver.
fn optimizeBlockFast(p: Polisher, alloc: std.mem.Allocator, sub: *std.heap.ArenaAllocator, states: *[2]std.heap.ArenaAllocator, block: Block, program: ir.Program) !OptResult {
	var current = block;
	var cost = try blockCost(p.offset, block);
	var next: usize = 0;
	while (true) {
		_ = states[next].reset(SCRATCH_RESET);
		const candidate = try optimizeBlockPass(p, states[next].allocator(), sub, current, program);
		std.debug.assert(candidate.bits >= 0 and candidate.bits <= cost);
		if (candidate.bits == cost) {
			return .{
				.block = try dupeBlock(alloc, current),
				.raw = program.raw(),
				.bits = cost,
			};
		}
		current = candidate.block;
		cost = candidate.bits;
		next = 1 - next;
	}
}

/// CL seed union: run the complete pipeline under both CL-arbitration configs;
/// choose the smaller result, retaining classic on ties. Neither config
/// dominates, so convergence must restart their union, not just one config.
fn optimizeBlockPass(p: Polisher, alloc: std.mem.Allocator, sub: *std.heap.ArenaAllocator, block: Block, program: ir.Program) !OptResult {
	// Both configurations read the same verified parse analysis. Search churn
	// lives in `sub`, reset between configurations; the analysis and copied
	// winner live in the caller's state arena until the next restart.
	_ = sub.reset(SCRATCH_RESET);
	const pc = try precomputeBlock(alloc, block, program);
	const classic_s = try optimizeBlockCfg(p, sub.allocator(), block, pc);
	const classic: OptResult = .{
		.block = try dupeBlock(alloc, classic_s.block),
		.raw = program.raw(),
		.bits = classic_s.bits,
	};
	_ = sub.reset(SCRATCH_RESET);
	var expanded = p;
	expanded.extra_seeds = true;
	const t24_s = try optimizeBlockCfg(expanded, sub.allocator(), block, pc);
	if (t24_s.bits < classic.bits) {
		return .{ .block = try dupeBlock(alloc, t24_s.block), .raw = classic.raw, .bits = t24_s.bits };
	}
	return classic;
}

// This part depends on tokens, decoded history and CL seed mode, not on the
// input Huffman/CL trees. Keep seed-dependent arbitration and polishing below.
const StreamPortfolio = struct {
	dynamic: Block,
	dynamic_cost: i64,
	fixed: FixedResult,
	all_dynamic_cost: i64,
	all_fixed_cost: i64,
};
fn buildStreamPortfolio(p: Polisher, alloc: std.mem.Allocator, block: Block, pc: Precomp) !StreamPortfolio {
	const orig_tokens = pc.tokens;
	const raw = pc.raw;
	// Each search runs under both CL cost models (see optDynamic's baseline
	// comment): greedy cascades where the exact model stalls; neither
	// dominates. Candidate order determines equal-cost ties.
	const dyn_tokens = try optDynamic(p, alloc, orig_tokens, pc.matches, pc.base_ll_freq, false, .greedy);
	const dyn_tokens_dp = try optDynamic(p, alloc, orig_tokens, pc.matches, pc.base_ll_freq, false, .search);
	const fix = try optFixed(alloc, orig_tokens, pc.matches);

	var raw_freq: [286]u32 = @splat(0);
	for (raw) |b| raw_freq[b] += 1;
	const all_fix_cost = fixAllLitsCost(raw_freq[0..256]);
	var raw_ll_freq: [286]u32 = raw_freq;
	if (raw_ll_freq[common.EOB] == 0) raw_ll_freq[common.EOB] = 1;
	var empty_dist: [30]u32 = @splat(0);
	const all_dyn_cost = try p.encoder().costFromFreqs(alloc, &raw_ll_freq, &empty_dist, 0, .full);

	// Drop-285 search: gate on the INPUT holding a length-258 match to
	// reroute (the identity stream below is a
	// drop candidate even when the keep-pass expanded every 258-match).
	var has_258_orig = false;
	for (orig_tokens) |tok| switch (tok) {
		.match => |m| {
			if (m.length == common.MAX_MATCH_LENGTH) has_258_orig = true;
		},
		.lit => {},
	};
	var drop_tokens: ?[]Token = null;
	var drop_tokens_dp: ?[]Token = null;
	if (has_258_orig) {
		drop_tokens = try optDynamic(p, alloc, orig_tokens, pc.matches, pc.base_ll_freq, true, .greedy);
		drop_tokens_dp = try optDynamic(p, alloc, orig_tokens, pc.matches, pc.base_ll_freq, true, .search);
	}

	// Dynamic-encoding candidates: each distinct token stream (keep-search
	// output, drop-search output, untouched original — greedy expansion is
	// monotone and can overshoot — and the bidirectional-greedy stream,
	// LAST: it may only win strictly, never steal a tie) × each routing
	// (keep-285, plus drop-285 with per-match / flat-+1 tree weightings when
	// the stream holds a 258-match). Keep the first candidate on ties.
	const bidir_tokens = try optDynamicBidir(p, alloc, orig_tokens, pc.matches, pc.base_ll_freq);
	var streams: [6][]const Token = undefined;
	var ns: usize = 0;
	streams[ns] = dyn_tokens;
	ns += 1;
	const maybe = [_]?[]const Token{ dyn_tokens_dp, drop_tokens, drop_tokens_dp, orig_tokens, bidir_tokens };
	for (maybe) |m| {
		const cand = m orelse continue;
		var dup = false;
		for (streams[0..ns]) |s| {
			if (tokensEqual(cand, s)) dup = true;
		}
		if (!dup) {
			streams[ns] = cand;
			ns += 1;
		}
	}
	const all_routings = [_]encoding.Length258{ .standard, .alternate, .alternate_unit };
	var dyn_blk: Block = undefined;
	var dyn_cost: i64 = std.math.maxInt(i64);
	for (streams[0..ns]) |toks| {
		var has258 = false;
		for (toks) |tok| switch (tok) {
			.match => |m| {
				if (m.length == common.MAX_MATCH_LENGTH) has258 = true;
			},
			.lit => {},
		};
		const n_rt: usize = if (has258) all_routings.len else 1;
		for (all_routings[0..n_rt]) |rt| {
			const cand = try p.encoder().complete(alloc, toks, block.is_last, .{ .trees = .{ .fresh = rt } });
			const cost = try dynBlockCost(cand.body.huff);
			if (cost < dyn_cost) {
				dyn_blk = cand;
				dyn_cost = cost;
			}
		}
	}
	return .{ .dynamic = dyn_blk, .dynamic_cost = dyn_cost, .fixed = fix, .all_dynamic_cost = all_dyn_cost, .all_fixed_cost = all_fix_cost };
}
fn cloneStreamPortfolio(alloc: std.mem.Allocator, p: StreamPortfolio) !StreamPortfolio {
	var result = p;
	result.dynamic = try dupeBlock(alloc, p.dynamic);
	result.fixed.tokens = try alloc.dupe(Token, p.fixed.tokens);
	return result;
}
const PORTFOLIO_MAX_ENTRY_BYTES = 256 * 1024;

fn streamPortfolio(p: Polisher, alloc: std.mem.Allocator, block: Block, pc: Precomp) !StreamPortfolio {
	const orig_tokens = pc.tokens;
	const memo = p.memo orelse return buildStreamPortfolio(p, alloc, block, pc);
	if (!memo.portfolio_enabled) return buildStreamPortfolio(p, alloc, block, pc);
	const key = try alloc.alloc(u64, orig_tokens.len);
	for (orig_tokens, key) |tok, *value| value.* = switch (tok) {
		.lit => |b| b,
		.match => |m| (@as(u64, 1) << 63) | (@as(u64, m.length) << 17) | (@as(u64, m.distance) << 1) | @intFromBool(m.original_alt258),
	};
	const flags: u8 = @intFromBool(block.is_last) | (@as(u8, @intFromBool(p.extra_seeds)) << 1) | (p.floor << 2);
	var hash = std.hash.Wyhash.init(flags);
	hash.update(std.mem.sliceAsBytes(key));
	hash.update(pc.raw);
	const slot = &memo.stream_slots[hash.final() % memo.stream_slots.len];
	if (slot.valid and slot.flags == flags and std.mem.eql(u64, slot.key, key) and std.mem.eql(u8, slot.raw, pc.raw)) {
		memo.portfolio_hits += 1;
		return cloneStreamPortfolio(alloc, slot.portfolio);
	}
	memo.portfolio_misses += 1;
	const result = try buildStreamPortfolio(p, alloc, block, pc);
	// Bound retained payload, not just entry count. Trees/entries add less
	// than 4 KiB; arena capacity overhead is included in storageBytes().
	const bytes = key.len * @sizeOf(u64) + pc.raw.len + (result.dynamic.body.huff.tokens.len + result.fixed.tokens.len) * @sizeOf(Token) + 4096;
	if (bytes <= PORTFOLIO_MAX_ENTRY_BYTES) {
		slot.valid = false;
		_ = slot.arena.reset(.free_all);
		const a = slot.arena.allocator();
		slot.key = try a.dupe(u64, key);
		slot.raw = try a.dupe(u8, pc.raw);
		slot.portfolio = try cloneStreamPortfolio(a, result);
		slot.flags = flags;
		slot.valid = true;
	}
	return result;
}

test "stream portfolio memo isolates mode keys history and caller ownership" {
	var p: Polisher = .{};
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var memo = try OptimizerMemo.init(std.testing.allocator, 1);
	defer memo.deinit();
	p.memo = &memo;

	var tokens = [_]Token{ .{ .lit = 65 }, .{ .match = .{ .length = common.MAX_MATCH_LENGTH, .distance = 1 } }, .{ .lit = 66 } };
	for ([_]bool{ false, true }) |mode| {
		p.extra_seeds = mode;
		for ([_]bool{ false, true }) |last| {
			for ([_]bool{ false, true }) |spelling| {
				tokens[1].match.original_alt258 = spelling;
				const block = try p.encoder().complete(a, &tokens, last, .{});
				const pc = try precomputeMatchLits(a, &tokens, try ir.Program.decode(a, block, &.{}));
				const expected = try buildStreamPortfolio(p, a, block, pc);
				const misses = memo.portfolio_misses;
				var first = try streamPortfolio(p, a, block, pc);
				try std.testing.expectEqual(misses + 1, memo.portfolio_misses);
				try std.testing.expectEqualDeep(expected, first);
				first.dynamic.body.huff.ll_lengths[65] +%= 1;
				const hits = memo.portfolio_hits;
				const second = try streamPortfolio(p, a, block, pc);
				try std.testing.expectEqual(hits + 1, memo.portfolio_hits);
				try std.testing.expectEqualDeep(expected, second);
			}
		}
	}
	// History matters through the expanded bytes. Same tokens with different
	// expansions must miss; repeated reads and irrelevant history must hit.
	const references = [_]Token{.{ .match = .{ .length = 3, .distance = 1 } }};
	const block = try p.encoder().complete(a, &references, true, .{});
	const hits = memo.portfolio_hits;
	for ([_][]const u8{ "A", "B", "XA", "YA" }) |prior| {
		const pc = try precomputeMatchLits(a, &references, try ir.Program.decode(a, block, prior));
		const expected = try buildStreamPortfolio(p, a, block, pc);
		try std.testing.expectEqualDeep(expected, try streamPortfolio(p, a, block, pc));
		const warm_hits = memo.portfolio_hits;
		try std.testing.expectEqualDeep(expected, try streamPortfolio(p, a, block, pc));
		try std.testing.expectEqual(warm_hits + 1, memo.portfolio_hits);
	}
	try std.testing.expectEqual(hits + 5, memo.portfolio_hits);
}

fn precomputeBlock(alloc: std.mem.Allocator, block: Block, program: ir.Program) !Precomp {
	const tokens = switch (block.body) {
		.stored => |data| try litTokens(alloc, data),
		.huff => |h| h.tokens,
	};
	return precomputeMatchLits(alloc, tokens, program);
}

fn optimizeBlockCfg(p: Polisher, alloc: std.mem.Allocator, block: Block, pc: Precomp) !OptResult {
	const orig_tokens = pc.tokens;
	const raw = pc.raw;

	const portfolio = try streamPortfolio(p, alloc, block, pc);
	const dyn_blk = portfolio.dynamic;
	const dyn_cost = portfolio.dynamic_cost;
	const fix = portfolio.fixed;
	const all_dyn_cost = portfolio.all_dynamic_cost;
	const all_fix_cost = portfolio.all_fixed_cost;
	const stor_cost = storedCost(p.offset, raw);
	const orig_cost = try blockCost(p.offset, block);

	// Keep the input's trees, re-encode the CL section, and
	// re-decide the stream under the kept codes. With the trees fixed the
	// expand/keep decision is exact and independent per match (cf. optFixed);
	// expand only on strict gain, so ties keep the input stream.
	var reenc_blk: ?Block = null;
	var reenc_cost: i64 = std.math.maxInt(i64);
	switch (block.body) {
		.huff => |h| if (!h.is_fixed) {
			// Every match symbol is coded in the input trees, so decideStream
			// always produces a candidate under those trees.
			const out = (try decideStream(alloc, orig_tokens, pc.matches, h.ll_lengths, h.dist_lengths)).?;
			const built = try p.encoder().header(alloc, h.ll_lengths, h.dist_lengths, .full);
			const rb: Block = .{ .is_last = block.is_last, .body = .{ .huff = .{
				.is_fixed = false,
				.tokens = out,
				.ll_lengths = h.ll_lengths,
				.dist_lengths = h.dist_lengths,
				.cl_lengths = built.cl_lengths,
				.cl_entries = built.entries.items,
			} } };
			reenc_blk = rb;
			reenc_cost = try dynBlockCost(rb.body.huff);
		},
		.stored => {},
	}

	const others = @min(@min(@min(dyn_cost, fix.cost), @min(all_dyn_cost, all_fix_cost)), @min(reenc_cost, orig_cost));
	const best = @min(others, stor_cost);
	// Stored is the only offset-dependent price here. If every other candidate
	// is strictly below stored at all eight offsets, stored loses this `@min`
	// and the tests below at every offset, and this call behaves identically.
	if (p.stored_in_reach) |seen| {
		var cheapest_stored: i64 = std.math.maxInt(i64);
		for (0..8) |o| cheapest_stored = @min(cheapest_stored, storedCost(@intCast(o), raw));
		if (others >= cheapest_stored) seen.* = true;
	}

	var result: OptResult = blk: {
		if (best == orig_cost) break :blk .{ .block = block, .raw = raw };
		if (best == reenc_cost) break :blk .{ .block = reenc_blk.?, .raw = raw };
		if (best == stor_cost) break :blk .{ .block = .{ .is_last = block.is_last, .body = .{ .stored = raw } }, .raw = raw };
		if (best == all_fix_cost and all_fix_cost <= fix.cost) {
			break :blk .{ .block = fixedHuffBlock(try litTokens(alloc, raw), block.is_last), .raw = raw };
		}
		if (best == fix.cost) {
			break :blk .{ .block = fixedHuffBlock(fix.tokens, block.is_last), .raw = raw };
		}
		if (best == all_dyn_cost and all_dyn_cost <= dyn_cost) {
			const all_dyn_blk = try p.encoder().complete(alloc, try litTokens(alloc, raw), block.is_last, .{});
			break :blk .{ .block = all_dyn_blk, .raw = raw };
		}
		break :blk .{ .block = dyn_blk, .raw = raw };
	};

	// Payload-tied tree polish: post-winner, strict gain only (never
	// steals a tie), compared against the winner's actual cost.
	var cur_best = best;
	switch (result.block.body) {
		.huff => |h| if (!h.is_fixed) {
			if (try polishedOf(p, alloc, h)) |pol_huff| {
				const pol_cost = try dynBlockCost(pol_huff);
				if (pol_cost < cur_best) {
					result.block = .{ .is_last = block.is_last, .body = .{ .huff = pol_huff } };
					cur_best = pol_cost;
				}
			}
		},
		.stored => {},
	}

	// Joint stream×tree coordinate descent, post-polish, strict gain
	// only. Two seeds:
	// the winner's basin (usually an immediate stream fixpoint) and the
	// input-tree basin (where the legacy tools' joint fixpoints live).
	switch (result.block.body) {
		.huff => |h| if (!h.is_fixed) {
			const jr = try jointDescent(p, alloc, h, orig_tokens, pc.matches, false);
			if (jr.cost < cur_best) {
				result.block = .{ .is_last = block.is_last, .body = .{ .huff = jr.h } };
				cur_best = jr.cost;
			}
			switch (block.body) {
				.huff => |ih| if (!ih.is_fixed and ih.ll_lengths.len > 0 and raw.len <= JOINT_INPUT_SEED_MAX_RAW) {
					const ibuilt = try p.encoder().header(alloc, ih.ll_lengths, ih.dist_lengths, .full);
					const seed: Huff = .{
						.is_fixed = false,
						.tokens = ih.tokens,
						.ll_lengths = ih.ll_lengths,
						.dist_lengths = ih.dist_lengths,
						.cl_lengths = ibuilt.cl_lengths,
						.cl_entries = ibuilt.entries.items,
					};
					const jr2 = try jointDescent(p, alloc, seed, orig_tokens, pc.matches, true);
					if (jr2.cost < cur_best) {
						result.block = .{ .is_last = block.is_last, .body = .{ .huff = jr2.h } };
						cur_best = jr2.cost;
					}
				},
				.stored => {},
			}
		},
		.stored => {},
	}

	// Rebuild the winner's header, then try zero-padding its literal table.
	switch (result.block.body) {
		.huff => |h| if (!h.is_fixed) {
			if (try crossingOf(p, alloc, h)) |cb| {
				const cc = try dynBlockCost(cb);
				if (cc < cur_best) {
					result.block = .{ .is_last = block.is_last, .body = .{ .huff = cb } };
					cur_best = cc;
				}
			}
			if (p.pad) if (try paddedHeaderOf(p, alloc, result.block.body.huff)) |cb| {
				const cc = try dynBlockCost(cb);
				std.debug.assert(cc < cur_best);
				result.block = .{ .is_last = block.is_last, .body = .{ .huff = cb } };
				cur_best = cc;
			};
		},
		.stored => {},
	}
	result.bits = cur_best;
	return result;
}

fn tokensEqual(a: []const Token, b: []const Token) bool {
	if (a.len != b.len) return false;
	for (a, b) |x, y| {
		if (std.meta.activeTag(x) != std.meta.activeTag(y)) return false;
		switch (x) {
			.lit => |v| if (v != y.lit) return false,
			.match => |m| if (m.length != y.match.length or m.distance != y.match.distance) return false,
		}
	}
	return true;
}

fn fixedHuffBlock(tokens: []const Token, is_last: bool) Block {
	return .{ .is_last = is_last, .body = .{ .huff = .{
		.is_fixed = true,
		.tokens = tokens,
		.ll_lengths = &.{},
		.dist_lengths = &.{},
		.cl_lengths = @splat(0),
		.cl_entries = &.{},
	} } };
}

// ── deflate-stream optimizer ─────────────

/// Deep-copy a Block's slices into `a` (POD payloads — Token/ClEntry/u8 hold no
/// nested pointers), so a winning block survives its per-block scratch arena
/// being reset.
fn dupeBlock(a: std.mem.Allocator, b: Block) !Block {
	return switch (b.body) {
		.stored => |data| .{ .is_last = b.is_last, .body = .{ .stored = try a.dupe(u8, data) },
			.alignment_padding = b.alignment_padding },
		.huff => |h| .{ .is_last = b.is_last, .body = .{ .huff = .{
			.is_fixed = h.is_fixed,
			.tokens = try a.dupe(deflasm.Token, h.tokens),
			.ll_lengths = try a.dupe(u8, h.ll_lengths),
			.dist_lengths = try a.dupe(u8, h.dist_lengths),
			.cl_lengths = h.cl_lengths,
			.cl_entries = try a.dupe(deflasm.ClEntry, h.cl_entries),
			.encoding = h.encoding,
		} } },
	};
}

/// Canonical payload codes depend on symbol lengths, not the CL encoding or
/// trailing absent symbols. Fixed books include reserved codes that dynamic
/// literal/length books cannot declare, so the two types cannot be identical.
fn sameCodebooks(a: Huff, b: Huff) bool {
	if (a.is_fixed or b.is_fixed) return a.is_fixed and b.is_fixed;
	return std.mem.eql(u8, trim(a.ll_lengths, 0), trim(b.ll_lengths, 0)) and
		std.mem.eql(u8, trim(a.dist_lengths, 0), trim(b.dist_lengths, 0));
}

test "codebook identity ignores header spelling but includes both alphabets" {
	const p: Polisher = .{};
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var tokens = [_]Token{ .{ .lit = 65 }, .{ .lit = 66 } };
	const block = try p.encoder().complete(a, &tokens, true, .{});
	const original = block.body.huff;
	var padded = (try dupeBlock(a, block)).body.huff;
	padded.ll_lengths = try a.alloc(u8, 286);
	padded.dist_lengths = try a.alloc(u8, 30);
	@memset(padded.ll_lengths, 0);
	@memset(padded.dist_lengths, 0);
	@memcpy(padded.ll_lengths[0..original.ll_lengths.len], original.ll_lengths);
	@memcpy(padded.dist_lengths[0..original.dist_lengths.len], original.dist_lengths);
	const cl = try p.encoder().header(a, padded.ll_lengths, padded.dist_lengths, .greedy);
	padded.cl_entries = cl.entries.items;
	padded.cl_lengths = cl.cl_lengths;
	padded.encoding = .{ .hclen = 19 };
	try std.testing.expect(sameCodebooks(original, padded));
	// Equal literal/length trees do not suffice: distance codewords matter
	// even when this particular token stream contains no matches.
	@memset(padded.dist_lengths[0..4], 2);
	try std.testing.expect(!sameCodebooks(original, padded));
	@memset(padded.dist_lengths, 0);
	@memcpy(padded.dist_lengths[0..original.dist_lengths.len], original.dist_lengths);
	std.mem.swap(u8, &padded.ll_lengths[65], &padded.ll_lengths[common.EOB]);
	try std.testing.expect(!sameCodebooks(original, padded));
	try std.testing.expect(!sameCodebooks(original, fixedHuffBlock(&tokens, true).body.huff));
}

/// Equal-codebook outputs concatenate without recoding their payloads. Own
/// the cheapest header and the tokens until the run's right edge is known.
const HuffmanRun = struct {
	tokens: std.ArrayList(Token) = .empty,
	header_arena: std.heap.ArenaAllocator = std.heap.ArenaAllocator.init(std.heap.page_allocator),
	header: Block = undefined,
	header_bits: i64 = 0,
	payload_bits: i64 = 0,
	blocks: usize = 0,
	joined: bool = false,
	prior: [common.WINDOW_SIZE]u8 = undefined,
	prior_len: usize = 0,
	is_last: bool = false,
	padding: ?deflasm.BitPadding = null,

	fn deinit(self: *HuffmanRun) void {
		self.tokens.deinit(std.heap.page_allocator);
		self.header_arena.deinit();
	}

	fn append(self: *HuffmanRun, block: Block, prior: []const u8) !void {
		const h = block.body.huff;
		std.debug.assert(self.blocks == 0 or sameCodebooks(self.header.body.huff, h));
		var header = block;
		header.body.huff.tokens = &.{};
		const bits = try blockCost(0, header);
		self.payload_bits += (try blockCost(0, block)) - bits;
		if (self.blocks == 0 or bits < self.header_bits) {
			_ = self.header_arena.reset(.free_all);
			self.header = try dupeBlock(self.header_arena.allocator(), header);
			self.header_bits = bits;
		}
		if (self.blocks == 0) {
			@memcpy(self.prior[0..prior.len], prior);
			self.prior_len = prior.len;
		}
		const start = self.tokens.items.len;
		try self.tokens.appendSlice(std.heap.page_allocator, h.tokens);
		// Parsed spelling applies only when the source block retained its
		// encoding. The joined block represents the actual emitted tokens.
		if (h.encoding == null) {
			for (self.tokens.items[start..]) |*tok| {
				if (tok.* == .match) tok.match.original_alt258 = false;
			}
		}
		self.blocks += 1;
		self.is_last = block.is_last;
		self.padding = if (h.encoding) |e| e.final_padding else null;
	}

	fn emit(self: *HuffmanRun, options: Options, w: *common.BitWriter, cfg: *std.heap.ArenaAllocator, states: *[2]std.heap.ArenaAllocator) !bool {
		if (self.blocks == 0) return false;
		defer {
			self.tokens.clearAndFree(std.heap.page_allocator);
			self.blocks = 0;
			self.payload_bits = 0;
		}
		var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
		defer scratch.deinit();
		var block = self.header;
		block.is_last = self.is_last;
		block.body.huff.tokens = self.tokens.items;
		var spelling: deflasm.HuffEncoding = block.body.huff.encoding orelse .{};
		spelling.final_padding = self.padding;
		block.body.huff.encoding = spelling;
		if (self.blocks > 1) {
			self.joined = true;
			block = (try optimizeBlock(options, scratch.allocator(), cfg, states, block, self.prior[0..self.prior_len], @intCast(w.totalBits() & 7))).block;
		}
		const emitted = try emitBlock(options, w, cfg, states, block, self.prior[0..self.prior_len]);
		self.joined = self.joined or emitted.split;
		if (self.is_last) try deflasm.finishDeflate(w, block);
		return true;
	}
};

/// Consecutive stored outputs of one pass, as they sit in the output buffer.
/// A stored block ends on a byte boundary, so every block of a run after the
/// first costs exactly five bytes: its header byte, LEN and NLEN. A run of
/// more blocks than its bytes need is rewritten in place as 65,535-byte chunks
/// and a remainder, forty bits less per block removed. A run already at that
/// count keeps its boundaries, wherever they are. Nothing is buffered: an
/// incompressible stream is one run as long as the stream.
const StoredRun = struct {
	/// Bit index in the output buffer of the first block's BFINAL.
	header_bit: usize = 0,
	/// Byte index in the output buffer of the first block's data, and one
	/// past the last block's.
	data: usize = 0,
	end: usize = 0,
	blocks: usize = 0,
	bytes: usize = 0,

	const LIMIT = 65535;

	/// Record the nonempty stored block just assembled at `header_bit`.
	fn add(self: *StoredRun, w: *const common.BitWriter, header_bit: usize, size: usize) void {
		const end = w.out.items.len;
		std.debug.assert(w.cnt == 0 and size != 0 and size <= LIMIT);
		if (self.blocks == 0) {
			self.header_bit = header_bit;
			self.data = end - size;
		} else std.debug.assert(header_bit == self.end * 8 and end == self.end + 5 + size);
		self.end = end;
		self.blocks += 1;
		self.bytes += size;
	}

	fn putLen(field: *[4]u8, size: usize) void {
		const n: u16 = @intCast(size);
		std.mem.writeInt(u16, field[0..2], n, .little);
		std.mem.writeInt(u16, field[2..4], ~n, .little);
	}

	/// End the run. What was written behind it, if anything, moves down by the
	/// whole bytes the run gives up. Returns the bit index of the run's last
	/// header when it was rewritten, null when it stands.
	fn close(self: *StoredRun, w: *common.BitWriter) ?usize {
		defer self.* = .{};
		const need = (self.bytes + LIMIT - 1) / LIMIT;
		std.debug.assert(self.blocks >= need);
		if (self.blocks < 2 or self.blocks == need) return null;
		const out = w.out.items;
		std.debug.assert(out.len > self.end or (out.len == self.end and w.cnt == 0));
		std.debug.assert(out[self.header_bit / 8] >> @intCast(self.header_bit & 7) & 1 == 0);
		// `read` walks the old blocks and `write` the new chunks. The first
		// `k * LIMIT` bytes fill at least `k` old blocks, so when chunk `k`
		// opens the walk has passed at least `k + 1` old headers and `write`
		// has `k`: a new header never lands on bytes still to be moved.
		var read = self.data - 4;
		var write = self.data;
		var room: usize = 0;
		var remaining = self.bytes;
		var last_header = self.header_bit;
		var final = false;
		for (0..self.blocks) |k| {
			if (k != 0) {
				// Type bits are zero; the padding bits above them need not be.
				std.debug.assert(out[read] & 6 == 0);
				final = out[read] & 1 != 0;
				std.debug.assert(!final or k == self.blocks - 1);
				read += 1;
			}
			const size = std.mem.readInt(u16, out[read..][0..2], .little);
			std.debug.assert(std.mem.readInt(u16, out[read + 2 ..][0..2], .little) == ~size);
			read += 4;
			var from = read;
			read += size;
			while (from < read) {
				if (room == 0) {
					room = @min(LIMIT, remaining);
					if (write != self.data) {
						std.debug.assert(write + 5 <= from);
						last_header = write * 8;
						out[write] = 0;
						write += 5;
					}
					putLen(out[write - 4 ..][0..4], room);
				}
				const take = @min(room, read - from);
				std.mem.copyForwards(u8, out[write..][0..take], out[from..][0..take]);
				write += take;
				from += take;
				room -= take;
				remaining -= take;
			}
		}
		std.debug.assert(read == self.end and remaining == 0 and room == 0);
		std.debug.assert(write == self.data + self.bytes + 5 * (need - 1));
		// Only the stream's last block is final, so nothing follows a final run.
		std.debug.assert(!final or out.len == self.end);
		if (final) out[last_header / 8] |= @as(u8, 1) << @intCast(last_header & 7);
		const removed = self.end - write;
		std.debug.assert(removed == 5 * (self.blocks - need));
		std.mem.copyForwards(u8, out[write..], out[self.end..]);
		w.nbits -= removed * 8;
		w.out.shrinkRetainingCapacity(out.len - removed);
		return last_header;
	}
};

/// Bits of one token under a Huffman block's own codes, as `blockCost` counts
/// them. The fixed code prices by the same rule as a dynamic one.
const TokenPrices = struct {
	ll: [288]u8 = @splat(0),
	dist: [32]u8 = @splat(0),
	spelled: bool,

	fn init(h: Huff) !TokenPrices {
		var self: TokenPrices = .{ .spelled = h.encoding != null };
		if (h.is_fixed) {
			@memcpy(&self.ll, &fixed_ll_bits);
			@memset(&self.dist, 5);
		} else {
			if (h.ll_lengths.len > self.ll.len or h.dist_lengths.len > self.dist.len) return error.Malformed;
			@memcpy(self.ll[0..h.ll_lengths.len], h.ll_lengths);
			@memcpy(self.dist[0..h.dist_lengths.len], h.dist_lengths);
		}
		return self;
	}

	fn bits(self: *const TokenPrices, token: Token) i64 {
		switch (token) {
			.lit => |b| return self.ll[b],
			.match => |m| {
				var symbol: usize = lenCodeTable[m.length].code;
				var extra: i64 = lenCodeTable[m.length].extra;
				if (symbol == 285 and (self.ll[285] == 0 or (self.spelled and m.original_alt258 and self.ll[284] > 0))) {
					symbol = 284;
					extra = 5;
				}
				const d = distCodeTable[m.distance];
				return @as(i64, self.ll[symbol]) + extra + self.dist[d.code] + d.extra;
			},
		}
	}
};

/// Prices `proposeCuts` reads, in sixteenths of a bit.
const CUT_UNIT = 16;
/// What a proposal charges for a symbol being in a code at all, spread over
/// its occurrences: its length has to be declared in the header, and one
/// symbol among absent ones also breaks a run there. Without it the few
/// noise bytes at the edge of a compressible piece look cheap enough to
/// stay, at nine or ten bits each, when each costs its declaration as well.
/// Sixteen bits with a sixteen-bit `CUT_TO_HUFFMAN` saved the most on eleven
/// jars and wheels (8.05 MB; 19.2 KB against 15.2 KB at 8 and 64 bits; 0, 24
/// and 32 bits here, and 32, 64 and 128 there, were each worse).
const CUT_DECLARE = 16 * CUT_UNIT;

/// How often each literal/length and distance symbol occurs in some tokens.
const SymbolCounts = struct {
	ll: [288]u32 = @splat(0),
	dist: [32]u32 = @splat(0),

	fn of(tokens: []const Token) SymbolCounts {
		var self: SymbolCounts = .{};
		for (tokens) |token| switch (token) {
			.lit => |b| self.ll[b] += 1,
			.match => |m| {
				self.ll[lenCodeTable[m.length].code] += 1;
				self.dist[distCodeTable[m.distance].code] += 1;
			},
		};
		return self;
	}

	/// `CUT_DECLARE` for each of the token's symbols, per occurrence.
	fn declare(self: *const SymbolCounts, token: Token) i64 {
		return switch (token) {
			.lit => |b| CUT_DECLARE / self.ll[b],
			.match => |m| CUT_DECLARE / self.ll[lenCodeTable[m.length].code] + CUT_DECLARE / self.dist[distCodeTable[m.distance].code],
		};
	}
};

/// A block search's result as items with a price each: the tokens of a
/// Huffman block or the bytes of a stored one. A symbol is priced at its
/// information content among the block's symbols plus its declaration, not
/// at its length in the block's code: whole bits hide a skew that a code
/// fitted to part of the block would use (bytes twice as common as the rest
/// can sit at the same eight bits), and a stored block has no code.
const CutView = struct {
	items: union(enum) { tokens: []const Token, bytes: []const u8 },
	ll: [288]u32,
	dist: [32]u32,

	fn init(block: Block) CutView {
		var counts: SymbolCounts = .{};
		switch (block.body) {
			.huff => |h| counts = .of(h.tokens),
			.stored => |raw| for (raw) |b| {
				counts.ll[b] += 1;
			},
		}
		var self: CutView = .{ .ll = undefined, .dist = undefined, .items = switch (block.body) {
			.huff => |h| .{ .tokens = h.tokens },
			.stored => |raw| .{ .bytes = raw },
		} };
		inline for (.{ &self.ll, &self.dist }, .{ &counts.ll, &counts.dist }) |prices, seen| {
			var total: u64 = 0;
			for (seen) |n| total += n;
			for (prices, seen) |*cost, n| {
				if (n == 0) {
					cost.* = 0;
					continue;
				}
				const share = @as(f64, @floatFromInt(n)) / @as(f64, @floatFromInt(total));
				cost.* = @as(u32, @intFromFloat(@round(-@log2(share) * CUT_UNIT))) + CUT_DECLARE / n;
			}
		}
		return self;
	}

	fn count(self: *const CutView) usize {
		return switch (self.items) {
			.tokens => |list| list.len,
			.bytes => |raw| raw.len,
		};
	}

	fn price(self: *const CutView, index: usize) i64 {
		switch (self.items) {
			.bytes => |raw| return self.ll[raw[index]],
			.tokens => |list| switch (list[index]) {
				.lit => |b| return self.ll[b],
				.match => |m| {
					const length = lenCodeTable[m.length];
					const distance = distCodeTable[m.distance];
					return @as(i64, self.ll[length.code]) + self.dist[distance.code] + (@as(i64, length.extra) + distance.extra) * CUT_UNIT;
				},
			},
		}
	}

	fn size(self: *const CutView, index: usize) usize {
		return switch (self.items) {
			.tokens => |list| list[index].decodedLength(),
			.bytes => 1,
		};
	}
};

/// The same block as tokens with one price each, which `emitBlock` rewrites
/// between proposals as pieces get codes of their own.
const CutTable = struct {
	tokens: []const Token,
	prices: []u32,

	fn count(self: *const CutTable) usize { return self.tokens.len; }
	fn price(self: *const CutTable, index: usize) i64 { return self.prices[index]; }
	fn size(self: *const CutTable, index: usize) usize { return self.tokens[index].decodedLength(); }
};

/// Items `first..end`, decoding to bytes `from..to` of the block.
const Piece = struct { stored: bool, first: usize, end: usize, from: usize, to: usize };

/// What a proposal charges, in `CUT_UNIT`s. A stored byte is charged an
/// eighth of a bit under its eight: the prices are those of a code fitted to
/// the whole block, and once the bytes it fits worst are stored, a code
/// fitted to the rest is cheaper than these prices say (no discount, and a
/// quarter bit, both saved less on the same eleven archives). Entering a
/// stored stretch costs its framing (3 header bits, about 4 of padding, 32
/// of LEN/NLEN, and the end-of-block before it); entering a Huffman stretch
/// costs the part of a header that does not grow with its symbols, whose
/// declarations `CUT_DECLARE` charges: the code that will be written there
/// does not exist yet.
const CUT_STORED_BYTE = 8 * CUT_UNIT - 2;
const CUT_TO_STORED = 42 * CUT_UNIT;
const CUT_TO_HUFFMAN = 16 * CUT_UNIT;
/// Proposals per block: each is priced with codes fitted to the pieces of
/// the one before, which moves the boundaries (bytes a piece's own code
/// prices dearly join the stored stretch beside it for nothing).
const CUT_ROUNDS = 4;

/// Where the two-state pass over a block's items ends: the cheapest way to
/// the last item in a Huffman stretch and in a stored one, at the proposal
/// charges.
const CutPaths = struct {
	/// Each path's cost, whether it switches state anywhere, and the price
	/// of the items it leaves in Huffman stretches.
	huffman: i64,
	stored: i64,
	huffman_cut: bool,
	stored_cut: bool,
	huffman_kept: i64,
	stored_kept: i64,
	/// The block as one Huffman stretch, and as one stored stretch.
	all_huffman: i64,
	all_stored: i64,

	/// With `entered` (one byte an item) each item records how each path
	/// reached it, for `proposeCuts` to walk back.
	fn find(view: anytype, entered: ?[]u8) CutPaths {
		var p: CutPaths = .{ .huffman = CUT_TO_HUFFMAN, .stored = CUT_TO_STORED, .huffman_cut = false, .stored_cut = false,
			.huffman_kept = 0, .stored_kept = 0, .all_huffman = CUT_TO_HUFFMAN, .all_stored = CUT_TO_STORED };
		for (0..view.count()) |i| {
			// Bit 0: the Huffman path through this item left a stored stretch
			// just before it; bit 1: the stored path left a Huffman stretch.
			// A tie stays in its state.
			var flags: u8 = 0;
			if (i != 0 and p.stored + CUT_TO_HUFFMAN < p.huffman) flags |= 1;
			if (i != 0 and p.huffman + CUT_TO_STORED < p.stored) flags |= 2;
			const price = view.price(i);
			const bytes = CUT_STORED_BYTE * @as(i64, @intCast(view.size(i)));
			const before = p;
			if (flags & 1 != 0) {
				p.huffman = before.stored + CUT_TO_HUFFMAN;
				p.huffman_kept = before.stored_kept;
				p.huffman_cut = true;
			}
			if (flags & 2 != 0) {
				p.stored = before.huffman + CUT_TO_STORED;
				p.stored_kept = before.huffman_kept;
				p.stored_cut = true;
			}
			p.huffman += price;
			p.huffman_kept += price;
			p.stored += bytes;
			p.all_huffman += price;
			p.all_stored += bytes;
			if (entered) |e| e[i] = flags;
		}
		return p;
	}

	fn endsStored(p: CutPaths) bool { return p.stored < p.huffman; }

	/// Whether the cheapest path has a cut that could be worth taking: by
	/// these prices it saves, against the block as the kind it is, a bit in
	/// `worth` of what it leaves to be searched again, with `CUT_GUESS` times
	/// the benefit of the doubt. Prices are guesses and this test costs no
	/// code construction; the exact one follows in `emitBlock`.
	fn promising(p: CutPaths, is_stored: bool, worth: u32) bool {
		if (!(if (p.endsStored()) p.stored_cut else p.huffman_cut)) return false;
		const saved = (if (is_stored) p.all_stored else p.all_huffman) - @min(p.huffman, p.stored);
		const kept = if (p.endsStored()) p.stored_kept else p.huffman_kept;
		return saved > 0 and worthwhile(saved * CUT_GUESS, worth, kept);
	}
};

/// Whether saving `saved` is at least one part in `worth` of `searched`, both
/// in one unit; a `worth` of 0 takes anything. The product is widened because
/// the CLI accepts every `u32` worth.
fn worthwhile(saved: i64, worth: u32, searched: i64) bool {
	return worth == 0 or @as(i128, saved) * worth >= searched;
}

test "the worth of a cut is compared without overflow" {
	const most = std.math.maxInt(u32);
	const large = @as(i64, 1) << 40;
	try std.testing.expect(worthwhile(large, most, large));
	try std.testing.expect(!worthwhile(-large, most, large));
	try std.testing.expect(worthwhile(2, 128, 256));
	try std.testing.expect(!worthwhile(1, 128, 129));
	try std.testing.expect(worthwhile(1, 0, std.math.maxInt(i64)));
}

/// How far `CutPaths.promising` lets the proposal prices understate a cut.
const CUT_GUESS = 4;

/// The cheapest way through the items as alternating Huffman and stored
/// stretches at the proposal charges, as pieces; null when the block stays
/// whole. A proposal is a guess about codes that are not built yet;
/// `emitBlock` prices it exactly.
fn proposeCuts(a: std.mem.Allocator, view: anytype, entered: []u8) !?[]const Piece {
	const n = view.count();
	if (n < 2) return null;
	var in_stored = CutPaths.find(view, entered).endsStored();
	var pieces: std.ArrayList(Piece) = .empty;
	var end = n;
	var i = n;
	while (i > 0) {
		i -= 1;
		const switched = entered[i] & (if (in_stored) @as(u8, 2) else 1) != 0;
		if (switched or i == 0) {
			try pieces.append(a, .{ .stored = in_stored, .first = i, .end = end, .from = 0, .to = 0 });
			end = i;
			if (switched) in_stored = !in_stored;
		}
	}
	if (pieces.items.len < 2) return null;
	std.mem.reverse(Piece, pieces.items);
	var at: usize = 0;
	for (pieces.items) |*piece| {
		piece.from = at;
		for (piece.first..piece.end) |item| at += view.size(item);
		piece.to = at;
	}
	return pieces.items;
}

/// The last `WINDOW_SIZE` bytes of `prior` followed by `raw`.
fn windowAfter(a: std.mem.Allocator, prior: []const u8, raw: []const u8) ![]const u8 {
	const size = common.WINDOW_SIZE;
	if (raw.len >= size) return raw[raw.len - size ..];
	const keep = @min(prior.len, size - raw.len);
	const window = try a.alloc(u8, keep + raw.len);
	@memcpy(window[0..keep], prior[prior.len - keep ..]);
	@memcpy(window[keep..], raw);
	return window;
}

const Emitted = struct { split: bool, last_header: usize };

/// A running guess at what some tokens cost as one block of its cheapest
/// kind, for `proposeSplits`: a dynamic block at the entropy of its symbols
/// plus a header that grows with the number of distinct ones, a fixed
/// block, or stored. Tokens can only be added.
const BlockEstimate = struct {
	ll: [288]u32 = @splat(0),
	dist: [32]u32 = @splat(0),
	/// Sum of `count * log2(count)` over each alphabet, and its total count.
	ll_sum: f64 = 0,
	dist_sum: f64 = 0,
	ll_total: u32 = 0,
	dist_total: u32 = 0,
	distinct: u32 = 0,
	extra: u64 = 0,
	fixed: u64 = 0,
	bytes: usize = 0,

	fn count(total: *u32, sum: *f64, distinct: *u32, slot: *u32) void {
		const before: f64 = @floatFromInt(slot.*);
		if (slot.* == 0) distinct.* += 1 else sum.* -= before * @log2(before);
		slot.* += 1;
		total.* += 1;
		sum.* += (before + 1) * @log2(before + 1);
	}

	fn add(self: *BlockEstimate, token: Token) void {
		switch (token) {
			.lit => |b| {
				count(&self.ll_total, &self.ll_sum, &self.distinct, &self.ll[b]);
				self.fixed += fixed_ll_bits[b];
				self.bytes += 1;
			},
			.match => |m| {
				const length = lenCodeTable[m.length];
				const distance = distCodeTable[m.distance];
				count(&self.ll_total, &self.ll_sum, &self.distinct, &self.ll[length.code]);
				count(&self.dist_total, &self.dist_sum, &self.distinct, &self.dist[distance.code]);
				self.extra += @as(u64, length.extra) + distance.extra;
				self.fixed += @as(u64, fixed_ll_bits[length.code]) + length.extra + 5 + distance.extra;
				self.bytes += m.length;
			},
		}
	}

	fn bits(self: *const BlockEstimate) f64 {
		// The end-of-block symbol occurs once among `ll_total + 1`.
		const n: f64 = @floatFromInt(self.ll_total + 1);
		const d: f64 = @floatFromInt(self.dist_total);
		const entropy = n * @log2(n) - self.ll_sum + (if (self.dist_total == 0) 0 else d * @log2(d) - self.dist_sum);
		const dynamic = entropy + @as(f64, @floatFromInt(self.extra)) + SPLIT_HEADER + SPLIT_DECLARE * @as(f64, @floatFromInt(self.distinct + 1));
		const fixed: f64 = @floatFromInt(self.fixed + 10);
		const stored: f64 = @floatFromInt(storedRegionCost(self.bytes, 4));
		return @min(dynamic, fixed, stored);
	}
};

/// `BlockEstimate`'s guess at a dynamic header: a part that every header
/// has, and a part for each symbol the codes declare.
const SPLIT_HEADER = 60;
const SPLIT_DECLARE = 5;
/// The fewest tokens a proposed piece holds.
const SPLIT_MIN = 4;
/// The most pieces one proposal cuts a block into; pieces can be cut again
/// when the follow-up pass looks at them.
const SPLIT_PIECES = 64;

/// Propose cutting a block's tokens into pieces that each get a block of
/// their own: where the estimated cost of two blocks, one ending and one
/// starting at a token, is least, cut there when that is below the estimate
/// for one block, and do the same to both sides. Every position is tried in
/// two passes over the tokens. Estimates only choose where; `CutPlanner`
/// prices the pieces exactly, joins the ones that do not pay and moves the
/// boundaries.
fn proposeSplits(a: std.mem.Allocator, tokens: []const Token, starts: []const usize) !?[]Piece {
	if (tokens.len < 2 * SPLIT_MIN) return null;
	const left = try a.alloc(f64, tokens.len + 1);
	var cuts: std.ArrayList(usize) = .empty;
	const Range = struct { lo: usize, hi: usize };
	var open: std.ArrayList(Range) = .empty;
	try open.append(a, .{ .lo = 0, .hi = tokens.len });
	while (open.pop()) |range| {
		if (range.hi - range.lo < 2 * SPLIT_MIN or cuts.items.len + 1 >= SPLIT_PIECES) continue;
		var estimate: BlockEstimate = .{};
		for (tokens[range.lo..range.hi], 1..) |token, held| {
			estimate.add(token);
			left[held] = estimate.bits();
		}
		const whole = left[range.hi - range.lo];
		estimate = .{};
		var best = whole;
		var at: ?usize = null;
		var k = range.hi;
		while (k > range.lo + SPLIT_MIN) {
			k -= 1;
			estimate.add(tokens[k]);
			if (range.hi - k < SPLIT_MIN) continue;
			const both = left[k - range.lo] + estimate.bits();
			if (both < best) {
				best = both;
				at = k;
			}
		}
		const cut = at orelse continue;
		try cuts.append(a, cut);
		try open.append(a, .{ .lo = cut, .hi = range.hi });
		try open.append(a, .{ .lo = range.lo, .hi = cut });
	}
	if (cuts.items.len == 0) return null;
	std.mem.sort(usize, cuts.items, {}, std.sort.asc(usize));
	const pieces = try a.alloc(Piece, cuts.items.len + 1);
	var first: usize = 0;
	for (pieces, 0..) |*piece, index| {
		const end = if (index < cuts.items.len) cuts.items[index] else tokens.len;
		piece.* = .{ .stored = false, .first = first, .end = end, .from = starts[first], .to = starts[end] };
		first = end;
	}
	return pieces;
}

/// Exact prices for ways of writing one block as several.
const CutPlanner = struct {
	a: std.mem.Allocator,
	options: Options,
	block: Block,
	raw: []const u8,
	tokens: []const Token,
	/// Byte offset of each token in the block, and the block's length last.
	starts: []const usize,
	/// The block's bit offset in the output: stored pieces pad from it.
	offset: u3,
	/// Whether a piece may be anything (a split proposal's), or only what its
	/// proposal said (a stored-cut proposal's): a stored piece stored, a
	/// Huffman piece a Huffman block.
	free: bool,
	trials: usize = 0,

	const Plan = struct {
		pieces: []Piece,
		parts: []Block,
		/// Bits of each Huffman part; a stored part's depend on what precedes it.
		bits: []i64,
		total: i64,
	};

	/// A piece as a block: its tokens under the cheapest of a code fitted to
	/// them, the block's own and, for a free piece, the fixed code; or its
	/// bytes stored (one block here, however long) when the proposal says so
	/// or, for a free piece, when that is cheaper from a byte boundary. `total`
	/// charges the padding a stored part really gets.
	fn part(self: *const CutPlanner, piece: *Piece, last: bool) !Block {
		const stored: Block = .{ .is_last = last, .body = .{ .stored = self.raw[piece.from..piece.to] } };
		if (piece.stored and !self.free) return stored;
		const tokens = self.tokens[piece.first..piece.end];
		var best = try self.options.encoder().complete(self.a, tokens, last, .{});
		var cost = try blockCost(0, best);
		if (self.block.body == .huff) {
			var kept = self.block;
			kept.is_last = last;
			kept.body.huff.tokens = tokens;
			const bits = try blockCost(0, kept);
			if (bits < cost) {
				best = kept;
				cost = bits;
			}
		}
		if (self.free) {
			const fixed = fixedHuffBlock(tokens, last);
			const bits = try blockCost(0, fixed);
			if (bits < cost) {
				best = fixed;
				cost = bits;
			}
			piece.stored = storedRegionCost(piece.to - piece.from, 0) < cost;
			if (piece.stored) return stored;
		}
		return best;
	}

	fn total(self: *const CutPlanner, parts: []const Block, bits: []const i64) i64 {
		var sum: i64 = 0;
		for (parts, bits) |piece, cost| sum += switch (piece.body) {
			.stored => |bytes| storedRegionCost(bytes.len, @intCast((self.offset + sum) & 7)),
			.huff => cost,
		};
		return sum;
	}

	fn price(self: *const CutPlanner, current: *Plan, index: usize) !void {
		current.parts[index] = try self.part(&current.pieces[index], self.block.is_last and index == current.pieces.len - 1);
		current.bits[index] = if (current.pieces[index].stored) 0 else try blockCost(0, current.parts[index]);
	}

	fn plan(self: *const CutPlanner, pieces: []Piece) !Plan {
		var made: Plan = .{ .pieces = pieces, .parts = try self.a.alloc(Block, pieces.len), .bits = try self.a.alloc(i64, pieces.len), .total = 0 };
		for (0..pieces.len) |index| try self.price(&made, index);
		made.total = self.total(made.parts, made.bits);
		return made;
	}

	/// Join neighbours while one block for both is no dearer than the two:
	/// a proposal cuts where estimates say, and many of its cuts do not pay.
	fn join(self: *CutPlanner, current: *Plan) !void {
		std.debug.assert(self.free);
		var joined = true;
		while (joined and current.pieces.len > 1) {
			joined = false;
			var b: usize = 0;
			while (b + 1 < current.pieces.len) {
				if (self.trials == CUT_TRIALS) return;
				self.trials += 1;
				const count = current.pieces.len;
				const old = .{ current.pieces[b], current.pieces[b + 1], current.parts[b], current.parts[b + 1], current.bits[b], current.bits[b + 1] };
				// Try it in place: `b` becomes both, the rest moves down one.
				current.pieces[b].end = old[1].end;
				current.pieces[b].to = old[1].to;
				std.mem.copyForwards(Piece, current.pieces[b + 1 .. count - 1], current.pieces[b + 2 .. count]);
				std.mem.copyForwards(Block, current.parts[b + 1 .. count - 1], current.parts[b + 2 .. count]);
				std.mem.copyForwards(i64, current.bits[b + 1 .. count - 1], current.bits[b + 2 .. count]);
				var shorter: Plan = .{ .pieces = current.pieces[0 .. count - 1], .parts = current.parts[0 .. count - 1], .bits = current.bits[0 .. count - 1], .total = 0 };
				// `price` decides whether the joined piece is stored, and flags
				// its part final when it is now the last; a later last part
				// moved down with its flag.
				try self.price(&shorter, b);
				shorter.total = self.total(shorter.parts, shorter.bits);
				if (shorter.total <= current.total) {
					current.* = shorter;
					joined = true;
					continue;
				}
				std.mem.copyBackwards(Piece, current.pieces[b + 2 .. count], current.pieces[b + 1 .. count - 1]);
				std.mem.copyBackwards(Block, current.parts[b + 2 .. count], current.parts[b + 1 .. count - 1]);
				std.mem.copyBackwards(i64, current.bits[b + 2 .. count], current.bits[b + 1 .. count - 1]);
				current.pieces[b] = old[0];
				current.pieces[b + 1] = old[1];
				current.parts[b] = old[2];
				current.parts[b + 1] = old[3];
				current.bits[b] = old[4];
				current.bits[b + 1] = old[5];
				b += 1;
			}
		}
	}

	/// Move boundaries while the exact total falls: each by 64, 16, 4 and 1
	/// tokens either way, the pieces beside it priced again each time. A
	/// proposal places a boundary by prices that only estimate what a symbol
	/// costs a code; this settles where the pieces really meet.
	fn refine(self: *CutPlanner, current: *Plan) !void {
		var moved = true;
		while (moved) {
			moved = false;
			for (0..current.pieces.len - 1) |b| for ([_]usize{ 64, 16, 4, 1 }) |step| for ([_]bool{ true, false }) |forward| {
				const left = current.pieces[b];
				const right = current.pieces[b + 1];
				// Both pieces keep at least one token.
				if (if (forward) right.end - left.end <= step else left.end - left.first <= step) continue;
				if (self.trials == CUT_TRIALS) return;
				self.trials += 1;
				const at = if (forward) left.end + step else left.end - step;
				const old = .{ left, right, current.parts[b], current.parts[b + 1], current.bits[b], current.bits[b + 1] };
				current.pieces[b].end = at;
				current.pieces[b].to = self.starts[at];
				current.pieces[b + 1].first = at;
				current.pieces[b + 1].from = self.starts[at];
				try self.price(current, b);
				try self.price(current, b + 1);
				const sum = self.total(current.parts, current.bits);
				if (sum < current.total) {
					current.total = sum;
					moved = true;
				} else {
					current.pieces[b] = old[0];
					current.pieces[b + 1] = old[1];
					current.parts[b] = old[2];
					current.parts[b + 1] = old[3];
					current.bits[b] = old[4];
					current.bits[b + 1] = old[5];
				}
			};
		}
	}

	/// A proposal's exact plan, settled. Null when it came down to one piece.
	fn settle(self: *CutPlanner, pieces: []Piece) !?Plan {
		var made = try self.plan(pieces);
		if (self.free) try self.join(&made);
		if (made.pieces.len > 1) try self.refine(&made);
		if (self.free) try self.join(&made);
		return if (made.pieces.len > 1) made else null;
	}

	/// The bits of a plan's Huffman parts: what taking it sends back to the
	/// block search.
	fn searched(made: Plan) i64 {
		var sum: i64 = 0;
		for (made.parts, made.bits) |piece, bits| {
			if (piece.body == .huff) sum += bits;
		}
		return sum;
	}
};

/// Exact evaluations `CutPlanner` may spend joining and moving one proposal.
const CUT_TRIALS = 96;
/// The most bits later proposals and settling are expected to add to what a
/// stored-cut plan saves at its first pricing. A plan further than this from
/// being taken is dropped there: on image data most are, and going on costs
/// up to `CUT_ROUNDS` and `CUT_TRIALS` code constructions over the block.
const CUT_HOPE = 512;
/// A cut sends its Huffman pieces back to the block search, which costs
/// about what searching them the first time did. It is taken only when it
/// saves at least one bit in this many of the bits it sends back; 0 takes
/// any strict gain.
const CUT_WORTH = 128;

/// Write a block search's result, cut into several blocks where that is
/// smaller. The search answers for one block: a compressible head in front
/// of noise comes back as one Huffman block whose code serves neither, or
/// as one stored block. `proposeCuts` guesses Huffman and stored pieces
/// (with `Options.splits`, `proposeSplits` also guesses pieces of any kind);
/// `CutPlanner` prices a guess exactly at this offset, with a code for each
/// Huffman piece, and settles it. Only a total below the whole block's by
/// enough (`Options.cut_worth`) is written, each Huffman piece searched as a
/// block of its own first. Reports a split, so the caller's follow-up pass
/// looks at every block again.
fn emitBlock(options: Options, w: *common.BitWriter, sub: *std.heap.ArenaAllocator, states: *[2]std.heap.ArenaAllocator, block: Block, prior: []const u8) !Emitted {
	const start = w.out.items.len * 8 + w.cnt;
	const offset: u3 = @intCast(start & 7);
	var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const view: CutView = .init(block);
	// Nearly every block: no promising cut on the cheapest path, nothing allocated.
	const cuts = view.count() >= 2 and CutPaths.find(&view, null).promising(block.body == .stored, options.cut_worth);
	const splits = options.splits() and block.body == .huff and block.body.huff.tokens.len >= 2 * SPLIT_MIN;
	if (!cuts and !splits) return emitWhole(w, block, prior);

	const raw = switch (block.body) {
		.stored => |bytes| bytes,
		.huff => (try ir.Program.decode(a, block, prior)).raw(),
	};
	const size: SearchSize = .of(block, raw.len);
	var reserved: usize = 0;
	if (options.memory_pressure) |pressure| {
		reserved = expectedPlanBytes(size);
		reserveIdle(pressure, reserved, sub, states);
	}
	defer if (options.memory_pressure) |pressure| {
		trimArenas(sub, states, .{ .retain_with_limit = IDLE_RETAIN_LIMIT });
		pressure.release(reserved);
	};
	var table: CutTable = .{ .prices = try a.alloc(u32, view.count()), .tokens = switch (block.body) {
		.stored => try litTokens(a, raw),
		.huff => |h| h.tokens,
	} };
	const starts = try a.alloc(usize, table.tokens.len + 1);
	starts[0] = 0;
	for (table.tokens, starts[1..], starts[0..table.tokens.len]) |token, *next, before| next.* = before + token.decodedLength();
	var planner: CutPlanner = .{ .a = a, .options = options, .block = block, .raw = raw, .tokens = table.tokens, .starts = starts, .offset = offset, .free = false };
	// What a plan has to beat: the result as it is, or all of it stored
	// where one stored block could not hold it.
	var cost = try blockCost(offset, block);
	if (block.body == .huff and raw.len > StoredRun.LIMIT) cost = @min(cost, storedRegionCost(raw.len, offset));
	// The stored cuts as proposed, and where blocks are split the same with
	// every piece free to be any kind of block.
	var stored_cuts: [2]?CutPlanner.Plan = .{ null, null };
	if (cuts) {
		const entered = try a.alloc(u8, table.tokens.len);
		for (&stored_cuts, [_]bool{ false, true }) |*kept, free| {
			if (free and !splits) break;
			planner.free = free;
			planner.trials = 0;
			for (table.prices, 0..) |*price, i| price.* = @intCast(view.price(i));
			var best: ?CutPlanner.Plan = null;
			for (0..CUT_ROUNDS) |_| {
				const pieces = (try proposeCuts(a, &table, entered)) orelse break;
				const plan = try planner.plan(try a.dupe(Piece, pieces));
				if (best) |known| {
					if (plan.total >= known.total) break;
				}
				best = plan;
				// Go on only with a plan that could still be taken.
				const saved = cost - plan.total + CUT_HOPE;
				if (saved <= 0 or !worthwhile(saved, options.cut_worth, CutPlanner.searched(plan))) {
					best = null;
					break;
				}
				for (plan.pieces, plan.parts) |piece, part| {
					if (part.body != .huff) continue;
					const tokens = table.tokens[piece.first..piece.end];
					const prices = try TokenPrices.init(part.body.huff);
					const counts: SymbolCounts = .of(tokens);
					for (tokens, table.prices[piece.first..piece.end]) |token, *price| price.* = @intCast(prices.bits(token) * CUT_UNIT + counts.declare(token));
				}
			}
			if (best) |*plan| kept.* = try planner.settle(plan.pieces);
		}
	}
	// Where blocks are split there can be three plans: the stored cuts as
	// proposed (what the block gets without splitting), the same cuts with
	// each piece free to be any kind of block (a few stored bytes are often
	// cheaper as a fixed block between two codes), and the split proposal.
	// Their prices do not decide between them: pieces are priced before
	// they are searched, tokens beside bytes worth storing were parsed
	// under a code fitted mostly to those bytes, and a plan that prices a
	// little lower can end higher (3,000 bytes of even text in front of
	// noise: 118 bits as two blocks; corpus icons a few bits either way).
	// Every plan that could be taken is searched and the smallest written;
	// the earlier one keeps a tie.
	var split: ?CutPlanner.Plan = null;
	if (splits) {
		if (try proposeSplits(a, table.tokens, starts)) |pieces| {
			planner.free = true;
			planner.trials = 0;
			split = try planner.settle(pieces);
		}
	}
	var plans: [3]CutPlanner.Plan = undefined;
	var count: usize = 0;
	candidates: for ([_]?CutPlanner.Plan{ stored_cuts[0], stored_cuts[1], split }) |candidate| {
		const plan = candidate orelse continue;
		if (plan.total >= cost) continue;
		if (!worthwhile(cost - plan.total, options.cut_worth, CutPlanner.searched(plan))) continue;
		// The same pieces as the same kinds of block need one search.
		same: for (plans[0..count]) |taken| {
			if (taken.pieces.len != plan.pieces.len) continue;
			for (taken.pieces, plan.pieces, taken.parts, plan.parts) |x, y, p, q| {
				if (x.first != y.first or x.end != y.end or (p.body == .stored) != (q.body == .stored)) continue :same;
				if (p.body == .huff and (p.body.huff.is_fixed != q.body.huff.is_fixed or !(p.body.huff.is_fixed or sameCodebooks(p.body.huff, q.body.huff)))) continue :same;
			}
			continue :candidates;
		}
		plans[count] = plan;
		count += 1;
	}
	if (count == 0) return emitWhole(w, block, prior);
	// One reservation covers all the searches below, which run one after
	// another. The planning's is given up first: a thread that waited while
	// holding it could wait for another that does the same.
	if (options.memory_pressure) |pressure| {
		pressure.release(reserved);
		reserved = expectedPieceBytes(options, size, plans[0..count]);
		reserveIdle(pressure, reserved, sub, states);
	}

	// Search each plan's Huffman pieces at the offsets they will have.
	const Searched = struct { blocks: []Block, histories: [][]const u8, total: i64 };
	var chosen: Searched = undefined;
	var chosen_plan: CutPlanner.Plan = undefined;
	for (plans[0..count], 0..) |plan, index| {
		var found: Searched = .{ .blocks = try a.alloc(Block, plan.pieces.len), .histories = try a.alloc([]const u8, plan.pieces.len), .total = 0 };
		for (plan.pieces, plan.parts, found.blocks, found.histories) |piece, part, *result, *history| {
			const at: u3 = @intCast((offset + found.total) & 7);
			if (part.body == .stored) {
				result.* = part;
				history.* = &.{};
				found.total += storedRegionCost(piece.to - piece.from, at);
				continue;
			}
			history.* = try windowAfter(a, prior, raw[0..piece.from]);
			result.* = (try searchBlock(options, a, sub, states, part, try ir.Program.decode(a, part, history.*), at)).block;
			var bits = try blockCost(at, result.*);
			// `emitWhole` stores a longer Huffman piece where that is cheaper.
			if (result.body == .huff and piece.to - piece.from > StoredRun.LIMIT) bits = @min(bits, storedRegionCost(piece.to - piece.from, at));
			found.total += bits;
		}
		// A search returns no more bits than it was given, and a shorter
		// block moves the next stored block's padding by less than it saved.
		std.debug.assert(found.total <= plan.total);
		if (index == 0 or found.total < chosen.total) {
			chosen = found;
			chosen_plan = plan;
		}
	}

	var last_header = start;
	for (chosen_plan.pieces, chosen.blocks, chosen.histories) |piece, result, history| {
		if (result.body == .stored and piece.to - piece.from == result.body.stored.len and history.len == 0) {
			var pos = piece.from;
			while (pos < piece.to) {
				const end = @min(piece.to, pos + StoredRun.LIMIT);
				last_header = w.out.items.len * 8 + w.cnt;
				try deflasm.assembleBlock(w, .{ .is_last = result.is_last and end == piece.to, .body = .{ .stored = raw[pos..end] } });
				pos = end;
			}
			continue;
		}
		last_header = (try emitWhole(w, result, history)).last_header;
	}
	std.debug.assert(w.out.items.len * 8 + w.cnt - start == chosen.total);
	return .{ .split = true, .last_header = last_header };
}

/// Lower a cheaper large raw region into legal stored chunks. Search remains
/// over physical blocks: the caller revisits these new boundaries before
/// returning, so a second invocation cannot discover their first optimization.
fn emitWhole(w: *common.BitWriter, block: Block, prior: []const u8) !Emitted {
	var last_header = w.out.items.len * 8 + w.cnt;
	if (block.body == .huff) {
		const size = try block.decodedLength();
		if (size > 65535 and storedRegionCost(size, @intCast(last_header & 7)) < try blockCost(0, block)) {
			var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
			defer arena.deinit();
			const program = try ir.Program.decode(arena.allocator(), block, prior);
			var pos: usize = 0;
			while (pos < size) {
				const end = @min(size, pos + 65535);
				last_header = w.out.items.len * 8 + w.cnt;
				try deflasm.assembleBlock(w, .{ .is_last = block.is_last and end == size, .body = .{ .stored = program.raw()[pos..end] } });
				pos = end;
			}
			return .{ .split = true, .last_header = last_header };
		}
	}
	try deflasm.assembleBlock(w, block);
	return .{ .split = false, .last_header = last_header };
}

/// Settle boundaries and tree/token polishing before discovering new matches
/// in changed blocks. Repeat when reparsing makes further boundary work useful.
fn optimizeDeflateFusedConsumed(options: Options, a: std.mem.Allocator, out: *std.ArrayList(u8), in: []const u8, consumed_bytes: *usize) deflasm.ParseError!void {
	const start = out.items.len;
	try fusedPasses(options, a, out, in, consumed_bytes, null);
	if (!options.boundary_search) return;
	// Strict byte descent bounds the rounds; a cap would leave work for a second call.
	while (true) {
		var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
		defer scratch.deinit();
		var candidate: std.ArrayList(u8) = .empty;
		defer candidate.deinit(std.heap.page_allocator);
		if (!try boundaryPolish(options, &candidate, out.items[start..])) break;
		var polished: std.ArrayList(u8) = .empty;
		defer polished.deinit(std.heap.page_allocator);
		if (options.reparse) {
			const fresh = try changedBlocks(scratch.allocator(), out.items[start..], candidate.items);
			var consumed: usize = undefined;
			try fusedPasses(options, std.heap.page_allocator, &polished, candidate.items, &consumed, fresh);
			std.debug.assert(consumed == candidate.items.len);
		} else std.mem.swap(std.ArrayList(u8), &polished, &candidate);
		if (polished.items.len >= out.items.len - start) break;
		out.shrinkRetainingCapacity(start);
		try out.appendSlice(a, polished.items);
		if (!options.reparse) break; // The boundary/polish loop already settled this encoding.
	}
}

/// Keep match discovery outside the boundary/polish loop. The first candidate
/// may save only bits; reparsing still gets a chance to turn that into bytes.
fn boundaryPolish(options: Options, out: *std.ArrayList(u8), stream: []const u8) deflasm.ParseError!bool {
	var polish_options = options;
	// The cheap stages keep the caller's choice, which may follow `reparse`.
	polish_options.split = options.splits();
	polish_options.reparse = false;
	var current = stream;
	while (true) {
		var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
		defer scratch.deinit();
		const candidate = (try boundaryRound(options, scratch.allocator(), current)) orelse break;
		var polished: std.ArrayList(u8) = .empty;
		defer polished.deinit(std.heap.page_allocator);
		var consumed: usize = undefined;
		try fusedPasses(polish_options, std.heap.page_allocator, &polished, candidate.bytes, &consumed, candidate.fresh);
		std.debug.assert(consumed == candidate.bytes.len);
		const shrank = polished.items.len < current.len;
		if (out.items.len != 0 and !shrank) break;
		std.mem.swap(std.ArrayList(u8), out, &polished);
		current = out.items;
		if (!shrank) break;
	}
	return out.items.len != 0;
}

/// Compare decoded spans as well as encodings: a join or split changes indices.
fn changedBlocks(a: std.mem.Allocator, before: []const u8, after: []const u8) deflasm.ParseError![]const bool {
	var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer scratch.deinit();
	const sa = scratch.allocator();
	const original = try deflasm.parseDeflate(sa, before);
	const blocks = try deflasm.parseDeflate(sa, after);
	return freshBlocks(a, original, try boundary.startsOf(sa, original), blocks, try boundary.startsOf(sa, blocks));
}

fn freshBlocks(a: std.mem.Allocator, original: []const Block, old_starts: []const u32, blocks: []const Block, starts: []const u32) ![]const bool {
	std.debug.assert(old_starts[original.len] == starts[blocks.len]);
	const fresh = try a.alloc(bool, blocks.len);
	var k: usize = 0;
	for (blocks, 0..) |b, i| {
		while (k < original.len and old_starts[k] < starts[i]) k += 1;
		fresh[i] = !(k < original.len and old_starts[k] == starts[i] and old_starts[k + 1] == starts[i + 1] and sameBlock(original[k], b));
	}
	return fresh;
}

const BOUNDARY_INNER_LIMIT = 16;

const BoundaryCandidate = struct { bytes: []u8, fresh: []const bool };

/// Batch boundary searches and tree refits. Only the encoding and change mask
/// survive; decoded bytes and DP storage are released before token polishing.
fn boundaryRound(options: Options, a: std.mem.Allocator, stream: []const u8) deflasm.ParseError!?BoundaryCandidate {
	var iteration_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer iteration_arena.deinit();
	const ia = iteration_arena.allocator();
	const original = (try boundary.parseWithin(ia, stream, boundary.MAX_DECODED)) orelse return null;
	const original_dec = try boundary.decode(ia, original);
	// Candidate matches come from the incumbent for the whole round; later
	// iterations can only shorten or drop them, so their own tokens stay reachable.
	const edges = try boundary.edgesOf(ia, original, original_dec);
	// Unchanged blocks borrow earlier iterations' slices; retain them until assembly.
	var blocks = original;
	var dec = original_dec;
	var iterations: usize = 0;
	// Batch cheap refits before the more expensive token/tree polishing.
	while (iterations < BOUNDARY_INNER_LIMIT) : (iterations += 1) {
		const costs = try ia.alloc(u32, blocks.len);
		const overheads = try ia.alloc(u32, blocks.len);
		var input_bits: u64 = 0;
		for (blocks, 0..) |b, i| {
			costs[i] = @intCast(try blockCost(0, b));
			input_bits += costs[i];
			overheads[i] = 0;
			if (b.body == .huff) {
				var header = b;
				header.body.huff.tokens = &.{};
				overheads[i] = @intCast(try blockCost(0, header));
			}
		}
		const found = (try boundary.search(ia, blocks, costs, overheads, dec, edges, .{ .slack = options.boundary_slack })) orelse break;
		var total: u64 = 0;
		for (found.blocks) |b| total += @intCast(try blockCost(0, b));
		if (total != input_bits - found.before + found.after) @panic("boundary search price differs from assembly");
		for (found.blocks, found.fresh) |*b, f| {
			if (!f or b.body != .huff) continue;
			const refit = try options.encoder().complete(ia, b.body.huff.tokens, b.is_last, .{});
			std.debug.assert(countNonzero(refit.body.huff.dist_lengths) >= options.min_dist_codes);
			const refit_bits = try blockCost(0, refit);
			if (refit_bits < try blockCost(0, b.*)) {
				b.* = refit;
			}
		}
		blocks = found.blocks;
		dec = .{ .raw = original_dec.raw, .starts = try boundary.startsOf(ia, blocks) };
	}
	if (iterations == 0) return null;
	if (dec.starts[blocks.len] != original_dec.raw.len) @panic("boundary search changed program length");
	for (blocks, dec.starts[0..blocks.len], dec.starts[1..]) |b, start, end| {
		if (start > end or end > original_dec.raw.len) @panic("boundary search produced an invalid span");
		const program = ir.Program{ .bytes = original_dec.raw[0..end], .history = start };
		program.check(b);
	}
	// Fresh: differs from the original block at its span, so it needs the per-block search.
	const fresh = try freshBlocks(a, original, original_dec.starts, blocks, dec.starts);
	var out: std.ArrayList(u8) = .empty;
	try deflasm.assembleDeflate(a, &out, blocks);
	return .{ .bytes = out.items, .fresh = fresh };
}

fn sameBlock(x: Block, y: Block) bool {
	if (x.body == .stored or y.body == .stored) return x.body == .stored and y.body == .stored and std.mem.eql(u8, x.body.stored, y.body.stored);
	const p = x.body.huff;
	const q = y.body.huff;
	if (!sameCodebooks(p, q) or !tokensEqual(p.tokens, q.tokens)) return false;
	return (blockCost(0, x) catch return false) == (blockCost(0, y) catch return false);
}

/// A Huffman block that was a per-block fixed point at one offset stays one at
/// another unless stored becomes cheaper there: the offset enters the search
/// only through the stored comparison. A join or a cut moves every later
/// block of its stream, so searching each moved block again would cost a
/// second search of most of the stream for one change near its start; it
/// changed no output on 213 whole files (default, `--fast`, each with and
/// without `--split`).
fn storedWinsAtOffset(block: Block, offset: u3) !bool {
	if (block.body != .huff) return true;
	const size = try block.decodedLength();
	return storedRegionCost(size, offset) < try blockCost(0, block);
}

/// `Options.check_offset_free`: repeat an offset-free search at the other
/// offsets. Results are dropped; counters are not collected.
fn checkOffsetFree(options: Options, a: std.mem.Allocator, cfg: *std.heap.ArenaAllocator, states: *[2]std.heap.ArenaAllocator, block: Block, prior: []const u8, offset: u3, found: OptResult) !void {
	std.debug.assert(found.offset_free);
	var quiet = options;
	quiet.stats = null;
	const expected = try blockBytes(a, found.block);
	for (0..8) |o| {
		if (o == offset) continue;
		const other = try optimizeBlock(quiet, a, cfg, states, block, prior, @intCast(o));
		if (!other.offset_free or other.bits != found.bits or !std.mem.eql(u8, expected, try blockBytes(a, other.block)))
			@panic("offset-free block search differs at another offset");
	}
}

fn isEmptyBlock(b: Block) bool {
	return switch (b.body) {
		.stored => |data| data.len == 0,
		.huff => |h| h.tokens.len == 0,
	};
}

/// Keep the last `WINDOW_SIZE` bytes of the stream decoded so far, `raw` last.
fn foldWindow(window: *[common.WINDOW_SIZE]u8, wlen: *usize, raw: []const u8) void {
	const size = common.WINDOW_SIZE;
	if (raw.len >= size) {
		@memcpy(window, raw[raw.len - size ..]);
		wlen.* = size;
	} else {
		const keep = @min(wlen.*, size - raw.len);
		if (keep < wlen.*) std.mem.copyForwards(u8, window[0..keep], window[wlen.* - keep .. wlen.*]);
		@memcpy(window[keep .. keep + raw.len], raw);
		wlen.* = keep + raw.len;
	}
}

/// First-pass block searches run ahead of the stream driver on threads lent
/// through `Options.helpers`.
///
/// This is a memo of `optimizeBlock(options, block, prior, offset)` that other
/// threads fill early; the sequential driver remains the definition of the
/// output. A block's output bit offset is known only once every earlier block
/// is emitted, so a pool thread searches it at its offset in the input. The
/// driver uses that result only at the same offset, or when the search reports
/// `offset_free` (identical at all eight offsets); in every other case it
/// searches the block itself, exactly as without helpers. A result's counters
/// travel with it and reach the caller's `ExploreStats` only when it is used.
///
/// A scanner (a second reader with its own window) parses blocks ahead of the
/// driver. Each later block the driver will certainly search becomes a task
/// that owns its parse and a copy of its prior window. Scanning pauses while a
/// task waits to be claimed, and while the outstanding tasks hold `max_bytes`.
///
/// Pool threads claim only tasks after the driver's current block: a thread
/// that took that one would make the driver wait for work it was about to do.
/// A pool thread is woken by whoever leaves a claimable task behind, after a
/// claim, a release, a scan or a finished search; one wake creates at most one
/// thread, so the threads in use follow the tasks on hand, and a stream of one
/// block creates none. The driver never waits for a task that is not running:
/// it takes an unclaimed one over and searches it itself.
///
/// Under `Options.memory_pressure` a task is claimed only together with its
/// search's reservation (`MemoryPressure.tryReserve`), and left unclaimed
/// while that is refused. So a claimed task is always running, and the driver
/// never waits behind a thread that waits for memory. A thread refused memory
/// leaves the work dry; the next finished search wakes it again.
const Ahead = struct {
	const State = enum { ready, running, done, taken };

	const Task = struct {
		/// Holds `block`, `prior` and `result`; freed once the task is `taken`.
		arena: std.heap.ArenaAllocator,
		index: usize,
		/// The block's bit offset in the input, at which it is searched.
		offset: u3,
		block: Block,
		prior: []const u8,
		/// Sizes the memory reservation of `block`'s search.
		size: SearchSize,
		state: State = .ready,
		failed: bool = false,
		result: OptResult = undefined,
		stats: ExploreStats = .{},
		/// `arena`'s capacity as last measured, included in `Ahead.bytes`.
		bytes: usize,
		/// Test builds: searched by the driver while it waited for another task.
		by_driver: if (builtin.is_test) bool else void = if (builtin.is_test) false else {},
	};

	/// Bytes the outstanding tasks' arenas may hold before scanning pauses.
	/// This is how far threads may run past a slow block at the driver's
	/// position before they idle: finished results wait there until the driver
	/// arrives. A count of tasks bounds the same thing worse (measured on a
	/// 588-block PNG with 16 threads: 6.8 s at 32 tasks, 4.3 s at this bound
	/// alone). It does not bound the process: each running search has its own
	/// working set, far larger than its task; `MemoryPressure` reservations
	/// bound those.
	const max_bytes = 64 << 20;

	work: pool.Pool.Work = .{ .run = help },
	helpers: *pool.Pool,
	/// The driver's options without its counters: each task has its own.
	options: Options,
	fresh: ?[]const bool,
	mutex: pool.Mutex = .{},
	/// Broadcast whenever a task finishes.
	finished: pool.Condition = .{},
	/// The driver's current block, as of the last `begin`.
	driver: usize = 0,
	// The scanner, read and written under `mutex`.
	reader: common.BitReader = undefined,
	window: [common.WINDOW_SIZE]u8 = undefined,
	wlen: usize = 0,
	/// Index of the next block the scanner parses.
	next: usize = 0,
	/// The final block has been scanned, or scanning failed. A failure creates
	/// no task: the driver reaches the same input and reports it itself.
	ended: bool = false,
	/// Decoded bytes of the block being scanned, for the window only.
	scratch: std.heap.ArenaAllocator = .init(std.heap.page_allocator),
	/// Tasks not yet released, in index order.
	tasks: std.ArrayList(*Task) = .empty,
	bytes: usize = 0,

	/// Whether a pass with these options may search ahead: it has threads to
	/// borrow, and no caller's memo or feedback session, neither of which may
	/// be shared between threads.
	fn usable(options: Options) bool {
		return options.helpers != null and options.memo == null and options.feedback_session == null and !options.check_offset_free;
	}

	/// Called at the top of the driver's iteration for block `index`, before it
	/// parses it, until it returns an `Ahead`: one scanning from the driver's
	/// position and offered to the pool. Null while the pool has no thread to
	/// lend, at the cost of one atomic load, or when allocation fails; the
	/// pass then runs exactly as without helpers. Heap-allocated so its
	/// address is stable and the driver's frame does not grow.
	fn start(options: Options, fresh: ?[]const bool, reader: common.BitReader, index: usize, window: []const u8) ?*Ahead {
		const helpers = options.helpers.?;
		if (helpers.capacity() == 0) return null;
		const self = std.heap.page_allocator.create(Ahead) catch return null;
		var task_options = options;
		task_options.stats = null;
		task_options.helpers = null;
		self.* = .{ .helpers = helpers, .options = task_options, .fresh = fresh, .reader = reader, .wlen = window.len,
			.next = index, .driver = index };
		@memcpy(self.window[0..window.len], window);
		helpers.offer(&self.work);
		return self;
	}

	/// Return once no pool thread is inside `help`; free every task.
	fn destroy(self: *Ahead) void {
		self.helpers.withdraw(&self.work);
		for (self.tasks.items) |task| {
			std.debug.assert(task.state != .running);
			if (task.state != .taken) task.arena.deinit();
			std.heap.page_allocator.destroy(task);
		}
		self.tasks.deinit(std.heap.page_allocator);
		self.scratch.deinit();
		std.heap.page_allocator.destroy(self);
	}

	/// Called at the top of the driver's iteration for block `index`, after
	/// `start`. Releases the tasks before `index`, whose results the driver no
	/// longer references (its own per-block scratch is reset at the same
	/// point), and scans ahead.
	fn begin(self: *Ahead, index: usize) void {
		self.mutex.lock();
		self.driver = index;
		var released: usize = 0;
		for (self.tasks.items) |task| {
			if (task.index >= index) break;
			// The driver searches every block that has a task, and leaves
			// `take` only once the task is no longer running.
			if (task.state == .ready or task.state == .running) @panic("block searched ahead was passed without being taken");
			if (task.state == .done) self.discard(task);
			std.heap.page_allocator.destroy(task);
			released += 1;
		}
		self.tasks.replaceRangeAssumeCapacity(0, released, &.{});
		self.refill();
		const more = self.claimable();
		self.mutex.unlock();
		if (more) self.helpers.wake(&self.work);
	}

	/// The result of searching block `index` at `offset` after `prior`, if a
	/// thread has computed one that is valid there; null means the driver
	/// searches the block itself. A returned result stays valid until the
	/// next `begin`. Its counters are added to `stats`.
	fn take(self: *Ahead, index: usize, prior: []const u8, offset: u3, stats: ?*ExploreStats) ?OptResult {
		self.mutex.lock();
		std.debug.assert(index == self.driver);
		while (!self.ended and self.next <= index) self.scan();
		const task = for (self.tasks.items) |task| {
			if (task.index == index) break task;
		} else {
			self.mutex.unlock();
			return null;
		};
		// A cheap tripwire against the scanner drifting from the driver.
		if (!std.mem.eql(u8, task.prior, prior)) @panic("block scanned ahead has another prior window than the driver's");
		while (true) switch (task.state) {
			.ready => {
				countAhead("claimed");
				self.discard(task);
				self.refill();
				const more = self.claimable();
				self.mutex.unlock();
				if (more) self.helpers.wake(&self.work);
				return null;
			},
			.running => {
				const other = self.claim() orelse {
					self.finished.wait(&self.mutex);
					continue;
				};
				self.refill();
				const more = self.claimable();
				self.mutex.unlock();
				if (more) self.helpers.wake(&self.work);
				countAhead("helped");
				if (builtin.is_test) other.by_driver = true;
				self.search(other);
				self.mutex.lock();
				self.finish(other);
			},
			.done => {
				if (task.failed or (task.offset != offset and !task.result.offset_free)) {
					if (!task.failed) countAhead("discarded");
					self.discard(task);
					self.mutex.unlock();
					return null;
				}
				if (builtin.is_test) {
					if (task.by_driver) countAhead("taken_own") else countAhead("taken");
				}
				if (stats) |s| s.merge(task.stats);
				const result = task.result;
				self.mutex.unlock();
				return result;
			},
			.taken => unreachable,
		};
	}

	/// `Pool.Work.run`: claim the first claimable task and search it.
	fn help(work: *pool.Pool.Work) bool {
		const self: *Ahead = @fieldParentPtr("work", work);
		self.mutex.lock();
		self.refill();
		const task = self.claim() orelse {
			self.mutex.unlock();
			return false;
		};
		self.refill();
		const more = self.claimable();
		self.mutex.unlock();
		if (more) self.helpers.wake(&self.work);
		self.search(task);
		self.mutex.lock();
		self.finish(task);
		const left = self.claimable();
		self.mutex.unlock();
		// Threads refused memory while this search ran marked the work dry;
		// its reservation is back, so let them try again.
		if (left) self.helpers.wake(&self.work);
		return true;
	}

	/// Without the mutex: the task is `running` and only its claimant touches it.
	/// Releases the reservation `claim` took. An error leaves the search to the
	/// driver, which reports it on its own thread.
	fn search(self: *Ahead, task: *Task) void {
		var options = self.options;
		options.stats = &task.stats;
		defer if (options.memory_pressure) |pressure| pressure.release(expectedBytes(options, task.size));
		var sub = std.heap.ArenaAllocator.init(std.heap.page_allocator);
		defer sub.deinit();
		var states = [_]std.heap.ArenaAllocator{ .init(std.heap.page_allocator), .init(std.heap.page_allocator) };
		defer for (&states) |*state| state.deinit();
		const a = task.arena.allocator();
		const program = ir.Program.decode(a, task.block, task.prior) catch {
			task.failed = true;
			return;
		};
		std.debug.assert(program.raw().len == task.size.raw);
		task.result = searchBlock(options, a, &sub, &states, task.block, program, task.offset) catch {
			task.failed = true;
			return;
		};
	}

	// The rest run under `mutex`.

	/// Claim the first claimable task, with its search's memory reservation
	/// under `Options.memory_pressure`. Null: none is claimable, or the first
	/// one's reservation was refused.
	fn claim(self: *Ahead) ?*Task {
		for (self.tasks.items) |task| {
			if (task.state != .ready or task.index <= self.driver) continue;
			if (self.options.memory_pressure) |pressure| {
				if (!pressure.tryReserve(expectedBytes(self.options, task.size))) return null;
			}
			task.state = .running;
			return task;
		}
		return null;
	}

	fn finish(self: *Ahead, task: *Task) void {
		std.debug.assert(task.state == .running);
		task.state = .done;
		const bytes = task.arena.queryCapacity();
		self.bytes = self.bytes - task.bytes + bytes;
		task.bytes = bytes;
		self.finished.broadcast();
	}

	/// Free a task the driver has passed; it stays listed until released.
	fn discard(self: *Ahead, task: *Task) void {
		std.debug.assert(task.state == .ready or task.state == .done);
		task.arena.deinit();
		self.bytes -= task.bytes;
		task.bytes = 0;
		task.state = .taken;
	}

	/// Whether `claim` would find a task.
	fn claimable(self: *const Ahead) bool {
		for (self.tasks.items) |task| {
			if (task.state == .ready and task.index > self.driver) return true;
		}
		return false;
	}

	/// Scan until a task waits to be claimed, within `max_bytes`.
	fn refill(self: *Ahead) void {
		while (!self.ended and !self.claimable() and self.bytes < max_bytes) self.scan();
	}

	/// Parse the next block and fold it into the scanner's window, exactly as
	/// the driver will; make it a task if it lies after the driver's current
	/// block and the driver will certainly search it.
	/// The driver's other reason to search a block, `storedWinsAtOffset`,
	/// depends on the output offset and stays with the driver.
	fn scan(self: *Ahead) void {
		std.debug.assert(!self.ended);
		const index = self.next;
		self.next += 1;
		const offset: u3 = @intCast(self.reader.pos() & 7);
		var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
		var kept = false;
		defer if (!kept) arena.deinit();
		const block = deflasm.parseBlock(&self.reader, arena.allocator()) catch return self.stop();
		if (block.is_last) self.ended = true;
		// The driver skips empty blocks; their decoded bytes leave the window unchanged.
		if (isEmptyBlock(block)) return;
		const wanted = index > self.driver and (if (self.fresh) |f| index >= f.len or f[index] or block.body == .stored else true);
		const prior = if (wanted) arena.allocator().dupe(u8, self.window[0..self.wlen]) catch return self.stop() else &.{};
		defer _ = self.scratch.reset(.free_all);
		const program = ir.Program.decode(self.scratch.allocator(), block, self.window[0..self.wlen]) catch return self.stop();
		foldWindow(&self.window, &self.wlen, program.raw());
		if (!wanted) return;
		self.tasks.ensureUnusedCapacity(std.heap.page_allocator, 1) catch return self.stop();
		const task = std.heap.page_allocator.create(Task) catch return self.stop();
		task.* = .{ .arena = arena, .index = index, .offset = offset, .block = block, .prior = prior, .size = .of(block, program.raw().len),
			.bytes = arena.queryCapacity() };
		kept = true;
		self.tasks.appendAssumeCapacity(task);
		self.bytes += task.bytes;
	}

	fn stop(self: *Ahead) void {
		self.ended = true;
	}
};

/// Test builds only: how the driver used `Ahead` tasks, over every pass.
const AheadCounts = struct {
	/// Results used, searched by a pool thread.
	taken: std.atomic.Value(usize) = .init(0),
	/// Results used, searched by the driver while it waited for another task.
	taken_own: std.atomic.Value(usize) = .init(0),
	/// Finished results not valid at the driver's offset.
	discarded: std.atomic.Value(usize) = .init(0),
	/// Tasks the driver found unclaimed and searched itself.
	claimed: std.atomic.Value(usize) = .init(0),
	/// Tasks the driver searched while it waited for another.
	helped: std.atomic.Value(usize) = .init(0),
};
var ahead_counts: AheadCounts = .{};

fn countAhead(comptime field: []const u8) void {
	if (builtin.is_test) _ = @field(ahead_counts, field).fetchAdd(1, .monotonic);
}

/// Streaming loop with one reader and one writer.
/// Each block is parsed and optimized in per-block scratch, folded into the
/// 32 KB window, and either emitted or added to the pending Huffman run. Memory
/// holds the output buffer, pending run tokens and one block's working set;
/// a run of stored outputs is rejoined inside the output buffer (`StoredRun`).
/// parseBlock has no cross-block token dependence: matches stay symbolic;
/// only the optimizer needs decoded context, via the window.
/// Empty blocks are omitted; trailing empties transfer BFINAL to the last
/// emitted header. An entirely empty stream retains one optimized final block.
/// Reports consumed bytes (the final block's last bit rounded up), so callers
/// can walk concatenated streams without a separate probe parse.
fn fusedPasses(options: Options, a: std.mem.Allocator, out: *std.ArrayList(u8), in: []const u8, consumed_bytes: *usize, fresh: ?[]const bool) deflasm.ParseError!void {
	const start = out.items.len;
	var joined = try optimizeDeflatePass(options, a, out, in, consumed_bytes, true, fresh);
	var previous: std.ArrayList(u8) = .empty;
	defer previous.deinit(std.heap.page_allocator);
	// Joining can change later offsets; raw lowering, cuts and a rewritten
	// stored run create new boundaries. Revisit the new blocks, and the moved
	// ones where stored would now win (stored blocks are searched on every
	// pass). Joins remove more than seven bits (alignment cannot absorb the
	// gain); splits strictly improve their region and preserve raw bytes.
	// Equal-cost block choices retain the input. Other Huffman blocks need
	// only decoding.
	while (joined) {
		previous.clearRetainingCapacity();
		try previous.appendSlice(std.heap.page_allocator, out.items[start..]);
		out.shrinkRetainingCapacity(start);
		var consumed: usize = undefined;
		joined = try optimizeDeflatePass(options, a, out, previous.items, &consumed, false, null);
		if (std.mem.eql(u8, previous.items, out.items[start..])) break;
	}
}

/// `fresh` (first pass only) marks blocks that need the per-block search;
/// the others are known fixed points and get it only where stored would win
/// at their new offset.
fn optimizeDeflatePass(options: Options, a: std.mem.Allocator, out: *std.ArrayList(u8), in: []const u8, consumed_bytes: *usize, first_pass: bool, fresh: ?[]const bool) deflasm.ParseError!bool {
	var r = common.BitReader{ .data = in };
	var w = common.BitWriter.init(out, a);
	// Keep only the last 32768 decoded bytes as context for the next block.
	// The stack buffer is reused per member/entry without accumulating
	// allocations in the file arena. wlen <= WINDOW.
	const WINDOW = common.WINDOW_SIZE;
	var window: [WINDOW]u8 = undefined;
	var wlen: usize = 0;
	// Per-block scratch arena. optimizeBlock's candidate search (union driver
	// x2, joint stream×tree descent, tree-polish and CL seed chains, B&B near-ties)
	// allocates heavily, and only the winning block + its decoded raw survive
	// to be assembled/folded — then even they are freed by the reset.
	var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer scratch.deinit();
	// Config-pass arena for optimizeBlock's union driver; owned here so
	// its capacity survives across blocks.
	var cfg_scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer cfg_scratch.deinit();
	var states = [_]std.heap.ArenaAllocator{
		std.heap.ArenaAllocator.init(std.heap.page_allocator),
		std.heap.ArenaAllocator.init(std.heap.page_allocator),
	};
	defer for (&states) |*state| state.deinit();
	var last_header: ?usize = null;
	var run: HuffmanRun = .{};
	defer run.deinit();
	// Open while `run` is empty: a Huffman result closes it before it is
	// appended or written. A stored result closes it only if `emitBlock` cut
	// it, which is known once its pieces are written behind the run. An open
	// run ends on a byte boundary, and closing removes whole bytes, so the
	// offsets handed to searches do not depend on it.
	var stored_run: StoredRun = .{};
	var rechunked = false;
	const helped = first_pass and Ahead.usable(options);
	var ahead: ?*Ahead = null;
	defer if (ahead) |searches| searches.destroy();
	var index: usize = 0;
	while (true) : (index += 1) {
		_ = scratch.reset(SCRATCH_RESET);
		if (helped) {
			if (ahead == null) ahead = Ahead.start(options, fresh, r, index, window[0..wlen]);
			if (ahead) |searches| searches.begin(index);
		}
		const source_offset: u3 = @intCast(r.pos() & 7);
		const b = try deflasm.parseBlock(&r, scratch.allocator());
		if (isEmptyBlock(b)) {
			if (!b.is_last) continue;
			if (stored_run.close(&w)) |bit| {
				last_header = bit;
				rechunked = true;
			}
			if (run.blocks != 0) {
				run.is_last = true;
				run.padding = null;
				_ = try run.emit(options, &w, &cfg_scratch, &states);
				break;
			}
			if (last_header) |bit| {
				// Every emitted block is at least ten bits, so its header
				// byte has already been flushed from the writer's buffer.
				out.items[bit / 8] |= @as(u8, 1) << @intCast(bit & 7);
				break;
			}
		}
		const pending_bits: usize = if (run.blocks == 0) 0 else @intCast(run.header_bits + run.payload_bits);
		const offset: u3 = @intCast((w.totalBits() + pending_bits) & 7);
		// Huffman outputs are already closed under this search wherever they
		// start, unless stored wins at a new offset (`storedWinsAtOffset`).
		// Stored blocks may be newly lowered chunks.
		const search_it = if (fresh) |f| (index >= f.len or f[index] or b.body == .stored or try storedWinsAtOffset(b, offset)) else (first_pass or b.body == .stored or (offset != source_offset and try storedWinsAtOffset(b, offset)));
		var res: OptResult = if (search_it) found: {
			if (ahead) |searches| {
				if (searches.take(index, window[0..wlen], offset, options.stats)) |result| break :found result;
			}
			const found = try optimizeBlock(options, scratch.allocator(), &cfg_scratch, &states, b, window[0..wlen], offset);
			if (options.check_offset_free and found.offset_free)
				try checkOffsetFree(options, scratch.allocator(), &cfg_scratch, &states, b, window[0..wlen], offset, found);
			break :found found;
		} else .{ .block = b, .raw = (try ir.Program.decode(scratch.allocator(), b, window[0..wlen])).raw() };
		if (run.blocks != 0 and (res.block.body != .huff or !sameCodebooks(run.header.body.huff, res.block.body.huff))) {
			_ = try run.emit(options, &w, &cfg_scratch, &states);
			const actual: u3 = @intCast(w.totalBits() & 7);
			// An offset-free result is what this search would return as well.
			if (actual != offset and !res.offset_free) res = try optimizeBlock(options, scratch.allocator(), &cfg_scratch, &states, b, window[0..wlen], actual);
		}
		if (res.block.body == .huff) {
			if (stored_run.close(&w)) |_| rechunked = true;
		}
		if (res.block.body == .huff and (!b.is_last or run.blocks != 0)) {
			try run.append(res.block, window[0..wlen]);
		} else {
			const emitted = try emitBlock(options, &w, &cfg_scratch, &states, res.block, window[0..wlen]);
			last_header = emitted.last_header;
			run.joined = run.joined or emitted.split;
			if (res.block.body == .stored) {
				// A stored result written in pieces is not one block of a run.
				if (emitted.split) {
					const written = w.totalBits();
					if (stored_run.close(&w)) |_| rechunked = true;
					// The pieces moved down, and their last header with them.
					last_header = emitted.last_header - (written - w.totalBits());
				} else stored_run.add(&w, emitted.last_header, res.block.body.stored.len);
			}
		}
		// Before the next iteration's reset frees res.raw.
		foldWindow(&window, &wlen, res.raw);
		if (b.is_last) {
			if (!try run.emit(options, &w, &cfg_scratch, &states)) {
				try deflasm.finishDeflate(&w, res.block);
			}
			break;
		}
	}
	if (stored_run.close(&w)) |_| rechunked = true;
	consumed_bytes.* = (r.pos() + 7) / 8;
	try w.alignByte();
	return run.joined or rechunked;
}

test "stored region costs match assembly at every offset and chunk limit" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const raw = try a.alloc(u8, 131071);
	@memset(raw, 0x5a);
	for (0..8) |offset| {
		for ([_]usize{ 0, 1, 65535, 65536, 131070, 131071 }) |size| {
			var out: std.ArrayList(u8) = .empty;
			var w = common.BitWriter.init(&out, a);
			try w.writeBits(0, @intCast(offset));
			var pos: usize = 0;
			while (true) {
				const end = @min(size, pos + 65535);
				try deflasm.assembleBlock(&w, .{ .is_last = end == size, .body = .{ .stored = raw[pos..end] } });
				if (end == size) break;
				pos = end;
			}
			try std.testing.expectEqual(storedRegionCost(size, @intCast(offset)), @as(i64, @intCast(w.totalBits() - offset)));
		}
	}
}

const OffsetClass = enum { free, differs, bits_differ, equal };

/// Search `block` at all eight output offsets. Reporting offset-free at one
/// offset requires the report and the same block and bits at all of them.
fn offsetClass(options: Options, block: Block, prior: []const u8) !OffsetClass {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var sub = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer sub.deinit();
	var states = [_]std.heap.ArenaAllocator{ .init(std.testing.allocator), .init(std.testing.allocator) };
	defer for (&states) |*state| state.deinit();
	var free: usize = 0;
	var same_bytes = true;
	var same_bits = true;
	var first_bits: i64 = undefined;
	var first_bytes: []const u8 = undefined;
	for (0..8) |offset| {
		const result = try optimizeBlock(options, a, &sub, &states, block, prior, @intCast(offset));
		const bytes = try blockBytes(a, result.block);
		if (result.offset_free) free += 1;
		if (offset == 0) {
			first_bits = result.bits;
			first_bytes = bytes;
		}
		same_bytes = same_bytes and std.mem.eql(u8, bytes, first_bytes);
		same_bits = same_bits and result.bits == first_bits;
	}
	if (free != 0) {
		try std.testing.expectEqual(8, free);
		try std.testing.expect(same_bytes and same_bits);
		return .free;
	}
	return if (!same_bytes) .differs else if (!same_bits) .bits_differ else .equal;
}

/// Literals from a skewed alphabet and valid matches, some reaching into a
/// prior window; or short uniform noise, whose fixed and stored costs are close.
fn randomOffsetBlock(a: std.mem.Allocator, random: std.Random, max_len: usize) !struct { block: Block, prior: []const u8 } {
	const noise = random.uintLessThan(u8, 4) == 0;
	const alphabet: u16 = if (noise) 256 else random.intRangeAtMost(u16, 1, 256);
	const base: u16 = random.uintLessThan(u16, 257 - alphabet);
	const prior_len: usize = switch (random.uintLessThan(u8, 3)) {
		0 => 0,
		1 => random.intRangeAtMost(usize, 1, 64),
		else => random.intRangeAtMost(usize, 1, 4096),
	};
	const literal = struct {
		fn pick(r: std.Random, from: u16, size: u16, uniform: bool) u8 {
			const i = r.uintLessThan(u16, size);
			return @intCast(from + if (uniform) i else @min(i, r.uintLessThan(u16, size)));
		}
	}.pick;
	const prior = try a.alloc(u8, prior_len);
	for (prior) |*byte| byte.* = literal(random, base, alphabet, noise);
	const target = if (noise) random.intRangeAtMost(usize, 8, 80)
		else random.intRangeAtMost(usize, 1, @as(usize, 1) << random.intRangeAtMost(u6, 2, @intCast(std.math.log2_int(usize, max_len))));
	const match_rate = if (noise) 0 else random.uintLessThan(u8, 4);
	var tokens: std.ArrayList(Token) = .empty;
	var produced: usize = 0;
	while (produced < target) {
		const available = prior_len + produced;
		if (available != 0 and random.uintLessThan(u8, 8) < 2 * match_rate) {
			const far = @min(available, common.WINDOW_SIZE);
			const distance = if (random.boolean()) random.intRangeAtMost(usize, 1, @min(far, 16)) else random.intRangeAtMost(usize, 1, far);
			const length = if (random.uintLessThan(u8, 8) == 0) random.intRangeAtMost(u16, 3, 258) else random.intRangeAtMost(u16, 3, 20);
			try tokens.append(a, .{ .match = .{ .length = length, .distance = @intCast(distance) } });
			produced += length;
		} else {
			try tokens.append(a, .{ .lit = literal(random, base, alphabet, noise) });
			produced += 1;
		}
	}
	const is_last = random.boolean();
	const block = if (random.boolean()) fixedHuffBlock(tokens.items, is_last)
		else try (Polisher{}).encoder().complete(a, tokens.items, is_last, .{});
	return .{ .block = block, .prior = prior };
}

test "offset-free searches give one result at every offset" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const p: Polisher = .{};

	// Fixed literals 144..255 cost 9 bits each and the header and EOB 10;
	// stored costs 35, 0..7 bits of alignment and 8 per byte. Fixed wins
	// below 25 literals at every offset; from 26 to 32 the offset decides.
	var high: [48]Token = undefined;
	for (&high, 0..) |*token, i| token.* = .{ .lit = @intCast(144 + 2 * i) };
	const modes = [_]Options{ .{ .reparse = false }, .{}, .{ .search_budget = 4 }, .{ .multi_start = true } };
	var crossings: usize = 0;
	for (16..high.len + 1) |k| {
		for (modes) |options| {
			const fixed = try offsetClass(options, fixedHuffBlock(high[0..k], true), &.{});
			if (k < 25) try std.testing.expectEqual(.free, fixed);
			const dynamic = try offsetClass(options, try p.encoder().complete(a, high[0..k], k % 2 == 0, .{}), &.{});
			for ([_]OffsetClass{ fixed, dynamic }) |class| {
				if (class == .differs) crossings += 1;
			}
		}
	}
	try std.testing.expect(crossings > 0);

	// Plainly compressible: a long run, and repeated text with matches.
	var run: [9]Token = @splat(.{ .match = .{ .length = 258, .distance = 1 } });
	run[0] = .{ .lit = 'a' };
	const text = "the quick brown fox jumps over the lazy dog; ";
	var repeated: [text.len + 12]Token = undefined;
	for (repeated[0..text.len], text) |*token, byte| token.* = .{ .lit = byte };
	for (repeated[text.len..], 0..) |*token, i| token.* = if (i % 3 == 2) .{ .lit = @intCast('0' + i) }
		else .{ .match = .{ .length = @intCast(10 + i), .distance = @intCast(text.len + i) } };
	for ([_][]const Token{ &run, &repeated }) |tokens| {
		for (modes) |options| {
			try std.testing.expectEqual(.free, try offsetClass(options, fixedHuffBlock(tokens, true), &.{}));
			try std.testing.expectEqual(.free, try offsetClass(options, try p.encoder().complete(a, tokens, false, .{}), text));
		}
	}

	// A stored input's own price depends on the offset: never offset-free,
	// however well it compresses.
	const stored: Block = .{ .is_last = true, .body = .{ .stored = text ++ text ++ text ++ text } };
	for (modes) |options| try std.testing.expect(try offsetClass(options, stored, &.{}) != .free);

	// Above 65,535 bytes no single stored block can represent it, even where
	// stored would be cheaper per byte than any Huffman code.
	var prng = std.Random.DefaultPrng.init(0x0ff5e7);
	const random = prng.random();
	const noise = try a.alloc(Token, 70000);
	for (noise) |*token| token.* = .{ .lit = random.int(u8) };
	try std.testing.expectEqual(.free, try offsetClass(.{ .reparse = false }, fixedHuffBlock(noise, true), &.{}));

	var free_random: usize = 0;
	for ([_]struct { options: Options, blocks: usize, max_len: usize }{
		.{ .options = .{ .reparse = false }, .blocks = 600, .max_len = 4096 },
		.{ .options = .{}, .blocks = 200, .max_len = 2048 },
		.{ .options = .{ .search_budget = 4 }, .blocks = 60, .max_len = 512 },
		.{ .options = .{ .multi_start = true }, .blocks = 100, .max_len = 1024 },
	}) |sample| {
		for (0..sample.blocks) |_| {
			var block_arena = std.heap.ArenaAllocator.init(std.testing.allocator);
			defer block_arena.deinit();
			const generated = try randomOffsetBlock(block_arena.allocator(), random, sample.max_len);
			if (try offsetClass(sample.options, generated.block, generated.prior) == .free) free_random += 1;
		}
	}
	try std.testing.expect(free_random > 0);
}

/// A stream whose first-pass searches are offset-sensitive and whose offsets
/// move: dynamic text blocks with matches into earlier blocks; fixed blocks of
/// 24..33 literals at or above 144, where fixed and stored cost about the same
/// and the offset decides; incompressible and compressible stored blocks,
/// whose savings shift what follows; empty blocks of each type; and pairs of
/// short fixed blocks that join and cause a later pass.
fn aheadStream(a: std.mem.Allocator) ![]const u8 {
	var prng = std.Random.DefaultPrng.init(0xa4ead);
	const random = prng.random();
	var decoded: std.ArrayList(u8) = .empty;
	var blocks: std.ArrayList(Block) = .empty;
	const encoder = (Options{}).encoder();
	const count = 56;
	for (0..count) |i| {
		const is_last = i == count - 1;
		var tokens: std.ArrayList(Token) = .empty;
		const block: Block = switch (i % 8) {
			0, 3 => text: {
				const target = random.intRangeAtMost(usize, 60, 400);
				var produced: usize = 0;
				while (produced < target) {
					if (decoded.items.len >= 3 and random.uintLessThan(u8, 4) == 0) {
						const distance = random.intRangeAtMost(usize, 1, @min(decoded.items.len, common.WINDOW_SIZE));
						const length = random.intRangeAtMost(u16, 3, 30);
						try tokens.append(a, .{ .match = .{ .length = length, .distance = @intCast(distance) } });
						for (0..length) |_| try decoded.append(a, decoded.items[decoded.items.len - distance]);
						produced += length;
					} else {
						const byte = "etaoinshrdlu "[random.uintLessThan(usize, 13)];
						try tokens.append(a, .{ .lit = byte });
						try decoded.append(a, byte);
						produced += 1;
					}
				}
				break :text try encoder.complete(a, tokens.items, is_last, .{});
			},
			1, 5 => crossing: {
				for (0..random.intRangeAtMost(usize, 24, 33)) |_| {
					const byte = random.intRangeAtMost(u8, 144, 255);
					try tokens.append(a, .{ .lit = byte });
					try decoded.append(a, byte);
				}
				break :crossing fixedHuffBlock(tokens.items, is_last);
			},
			2 => stored: {
				const bytes = try a.alloc(u8, random.intRangeAtMost(usize, 20, 120));
				if (i % 16 == 2) {
					random.bytes(bytes);
				} else for (bytes, 0..) |*byte, k| byte.* = "abcabcabd"[k % 9];
				try decoded.appendSlice(a, bytes);
				break :stored .{ .is_last = is_last, .body = .{ .stored = bytes } };
			},
			4 => switch (i / 8 % 3) {
				0 => .{ .is_last = is_last, .body = .{ .stored = &.{} } },
				1 => fixedHuffBlock(&.{}, is_last),
				else => try encoder.complete(a, &.{}, is_last, .{}),
			},
			6, 7 => short: {
				for ("joined!") |byte| {
					try tokens.append(a, .{ .lit = byte });
					try decoded.append(a, byte);
				}
				break :short fixedHuffBlock(tokens.items, is_last);
			},
			else => unreachable,
		};
		try blocks.append(a, block);
	}
	var out: std.ArrayList(u8) = .empty;
	try deflasm.assembleDeflate(a, &out, blocks.items);
	const check = try deflasm.parseDeflate(a, out.items);
	std.debug.assert(check.len == count);
	return out.items;
}

/// Panics unless stopped within its deadline: a deadlock fails the test
/// instead of hanging it.
const TestWatchdog = struct {
	armed: std.atomic.Value(bool) = .init(true),
	thread: std.Thread = undefined,

	fn now() u64 {
		var t: std.os.linux.timespec = undefined;
		std.debug.assert(std.os.linux.errno(std.os.linux.clock_gettime(.MONOTONIC, &t)) == .SUCCESS);
		return @as(u64, @intCast(t.sec)) * std.time.ns_per_s + @as(u64, @intCast(t.nsec));
	}

	fn start(dog: *TestWatchdog, seconds: u64) !void {
		dog.thread = try std.Thread.spawn(.{}, watch, .{ dog, now() + seconds * std.time.ns_per_s });
	}

	fn watch(dog: *TestWatchdog, deadline: u64) void {
		const span: std.os.linux.timespec = .{ .sec = 0, .nsec = 10 * std.time.ns_per_ms };
		while (dog.armed.load(.monotonic)) {
			if (now() > deadline) @panic("watchdog: a test made no progress before its deadline");
			_ = std.os.linux.nanosleep(&span, null);
		}
	}

	fn stop(dog: *TestWatchdog) void {
		dog.armed.store(false, .monotonic);
		dog.thread.join();
	}
};

test "blocks searched ahead on lent threads give the sequential output and counters" {
	if (builtin.os.tag != .linux) return error.SkipZigTest;
	var dog: TestWatchdog = .{};
	try dog.start(600);
	defer dog.stop();
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const input = try aheadStream(a);
	const taken = ahead_counts.taken.load(.monotonic);
	const discarded = ahead_counts.discarded.load(.monotonic);
	// `fresh` masks come from boundary search; the third mode takes that path.
	for ([_]Options{ .{}, .{ .reparse = false }, .{ .boundary_search = true } }) |mode| {
		var expected_stats: ExploreStats = .{};
		var sequential = mode;
		sequential.stats = &expected_stats;
		var expected: std.ArrayList(u8) = .empty;
		_ = try optimize(a, &expected, input, sequential, .none);
		try std.testing.expect(expected_stats.reads[0] + expected_stats.reads[1] + expected_stats.reads[2] > 0);
		for ([_]usize{ 1, 3 }) |limit| {
			var helpers = pool.Pool.init(limit);
			defer helpers.deinit();
			// Schedules vary between runs.
			for (0..20) |_| {
				var stats: ExploreStats = .{};
				var pooled = mode;
				pooled.stats = &stats;
				pooled.helpers = &helpers;
				var out: std.ArrayList(u8) = .empty;
				defer out.deinit(a);
				_ = try optimize(a, &out, input, pooled, .none);
				try std.testing.expectEqualSlices(u8, expected.items, out.items);
				try std.testing.expectEqualDeep(expected_stats, stats);
			}
		}
	}
	// Results from other threads were used, and some were refused for their offset.
	try std.testing.expect(ahead_counts.taken.load(.monotonic) > taken);
	try std.testing.expect(ahead_counts.discarded.load(.monotonic) > discarded);
	// Memory reservations decide only when a search starts. A limit of one
	// byte admits one search at a time, the next fits about two.
	for ([_]Options{ .{}, .{ .reparse = false } }) |mode| {
		var expected_stats: ExploreStats = .{};
		var sequential = mode;
		sequential.stats = &expected_stats;
		var expected: std.ArrayList(u8) = .empty;
		_ = try optimize(a, &expected, input, sequential, .none);
		for ([_]usize{ 1, 2 * expectedBytes(mode, .{ .raw = 400, .literals = 400, .matches = 0 }) }) |limit| {
			var helpers = pool.Pool.init(3);
			defer helpers.deinit();
			for (0..5) |_| {
				var pressure: MemoryPressure = .{ .limit = limit };
				var stats: ExploreStats = .{};
				var pooled = mode;
				pooled.stats = &stats;
				pooled.helpers = &helpers;
				pooled.memory_pressure = &pressure;
				var out: std.ArrayList(u8) = .empty;
				defer out.deinit(a);
				_ = try optimize(a, &out, input, pooled, .none);
				try std.testing.expectEqualSlices(u8, expected.items, out.items);
				try std.testing.expectEqualDeep(expected_stats, stats);
				try std.testing.expectEqual(@as(usize, 0), pressure.reserved);
			}
		}
	}
}

test "memory reservations total at most the limit, an oversize one only alone" {
	if (builtin.os.tag != .linux) return error.SkipZigTest;
	var dog: TestWatchdog = .{};
	try dog.start(120);
	defer dog.stop();
	const limit = 1000;
	const cycles = 400;
	const Shared = struct {
		pressure: MemoryPressure = .{ .limit = limit },
		/// Reservations between their `reserve` and `release`: count << 32 | bytes.
		/// Added after reserving and removed before releasing, so these are
		/// always a subset of what `pressure` holds.
		held: std.atomic.Value(u64) = .init(0),
		most: std.atomic.Value(u64) = .init(0),
		/// The largest total of two or more reservations at once.
		most_shared: std.atomic.Value(u64) = .init(0),
		alone_over: std.atomic.Value(usize) = .init(0),
		refused: std.atomic.Value(usize) = .init(0),
		violations: std.atomic.Value(usize) = .init(0),

		fn run(s: *@This(), seed: u64) void {
			var prng = std.Random.DefaultPrng.init(seed);
			const random = prng.random();
			for (0..cycles) |_| {
				// A third of the requests exceed the limit on their own.
				const bytes = random.intRangeAtMost(u64, 1, limit * 3 / 2);
				if (random.boolean()) {
					s.pressure.reserve(bytes);
				} else if (!s.pressure.tryReserve(bytes)) {
					_ = s.refused.fetchAdd(1, .monotonic);
					continue;
				}
				const delta = (@as(u64, 1) << 32) + bytes;
				const now = s.held.fetchAdd(delta, .monotonic) + delta;
				const total = now & 0xffff_ffff;
				if (total > limit) {
					if (now >> 32 != 1) _ = s.violations.fetchAdd(1, .monotonic);
					_ = s.alone_over.fetchAdd(1, .monotonic);
				}
				_ = s.most.fetchMax(total, .monotonic);
				if (now >> 32 >= 2) _ = s.most_shared.fetchMax(total, .monotonic);
				const span: std.os.linux.timespec = .{ .sec = 0, .nsec = random.uintLessThan(u32, 20_000) };
				_ = std.os.linux.nanosleep(&span, null);
				_ = s.held.fetchSub(delta, .monotonic);
				s.pressure.release(bytes);
			}
		}
	};
	var shared: Shared = .{};
	var threads: [8]std.Thread = undefined;
	for (&threads, 0..) |*t, i| t.* = try std.Thread.spawn(.{}, Shared.run, .{ &shared, 0x5e5e + i });
	for (threads) |t| t.join();
	try std.testing.expectEqual(@as(usize, 0), shared.violations.load(.monotonic));
	try std.testing.expectEqual(@as(usize, 0), shared.pressure.reserved);
	try std.testing.expectEqual(@as(u64, 0), shared.held.load(.monotonic));
	// The schedule exercised every case: refusals, an oversize reservation
	// alone, and several reservations at once.
	try std.testing.expect(shared.refused.load(.monotonic) > 0);
	try std.testing.expect(shared.alone_over.load(.monotonic) > 0);
	try std.testing.expect(shared.most.load(.monotonic) > limit);
	try std.testing.expect(shared.most_shared.load(.monotonic) > limit / 2);
}

test "tryReserve refuses exactly when reserve would wait" {
	if (builtin.os.tag != .linux) return error.SkipZigTest;
	var dog: TestWatchdog = .{};
	try dog.start(60);
	defer dog.stop();
	var pressure: MemoryPressure = .{ .limit = 100 };
	try std.testing.expect(pressure.tryReserve(150)); // alone, past the limit
	try std.testing.expect(!pressure.tryReserve(1));
	pressure.release(150);
	try std.testing.expect(pressure.tryReserve(60));
	try std.testing.expect(pressure.tryReserve(40)); // exactly the limit
	try std.testing.expect(!pressure.tryReserve(1));
	pressure.release(40);
	try std.testing.expect(!pressure.tryReserve(41));
	pressure.reserve(40); // fits: returns at once
	pressure.release(40);
	// Refused above, so it waits, until the reservation it does not fit beside ends.
	const Waiter = struct {
		fn run(p: *MemoryPressure, done: *std.atomic.Value(bool)) void {
			p.reserve(41);
			done.store(true, .release);
		}
	};
	var done: std.atomic.Value(bool) = .init(false);
	const waiter = try std.Thread.spawn(.{}, Waiter.run, .{ &pressure, &done });
	const span: std.os.linux.timespec = .{ .sec = 0, .nsec = 50 * std.time.ns_per_ms };
	_ = std.os.linux.nanosleep(&span, null);
	try std.testing.expect(!done.load(.acquire));
	pressure.release(60);
	waiter.join();
	try std.testing.expect(done.load(.acquire));
	try std.testing.expectEqual(@as(usize, 41), pressure.reserved);
	pressure.release(41);
	// The default limit does not overflow.
	var unlimited: MemoryPressure = .{};
	const half = std.math.maxInt(usize) / 2;
	try std.testing.expect(unlimited.tryReserve(half));
	try std.testing.expect(unlimited.tryReserve(half));
	unlimited.release(half);
	unlimited.release(half);
}

test "a block search waits for its memory reservation" {
	if (builtin.os.tag != .linux) return error.SkipZigTest;
	var dog: TestWatchdog = .{};
	try dog.start(60);
	defer dog.stop();
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var tokens: std.ArrayList(Token) = .empty;
	for ("a block search waits, a block search runs") |byte| try tokens.append(a, .{ .lit = byte });
	const block = try (Options{}).encoder().complete(a, tokens.items, true, .{});
	var pressure: MemoryPressure = .{ .limit = 1 };
	pressure.reserve(1); // another search holds the budget
	const Searcher = struct {
		fn run(p: *MemoryPressure, b: Block, done: *std.atomic.Value(bool), failed: *bool) void {
			var work = std.heap.ArenaAllocator.init(std.heap.page_allocator);
			defer work.deinit();
			var sub = std.heap.ArenaAllocator.init(std.heap.page_allocator);
			defer sub.deinit();
			var states = [_]std.heap.ArenaAllocator{ .init(std.heap.page_allocator), .init(std.heap.page_allocator) };
			defer for (&states) |*state| state.deinit();
			_ = optimizeBlock(.{ .memory_pressure = p }, work.allocator(), &sub, &states, b, &.{}, 0) catch {
				failed.* = true;
			};
			done.store(true, .release);
		}
	};
	var done: std.atomic.Value(bool) = .init(false);
	var failed = false;
	const searcher = try std.Thread.spawn(.{}, Searcher.run, .{ &pressure, block, &done, &failed });
	const span: std.os.linux.timespec = .{ .sec = 0, .nsec = 100 * std.time.ns_per_ms };
	_ = std.os.linux.nanosleep(&span, null);
	try std.testing.expect(!done.load(.acquire));
	pressure.release(1);
	searcher.join();
	try std.testing.expect(done.load(.acquire) and !failed);
	try std.testing.expectEqual(@as(usize, 0), pressure.reserved);
}

test "a reservation follows the tokens of a block, not only its decoded bytes" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	// The same bytes as literals, as short matches and as long matches.
	const size = 258 * 1024;
	const Shape = enum { literals, short, long };
	var sizes: [3]SearchSize = undefined;
	for ([_]Shape{ .literals, .short, .long }, &sizes) |shape, *out| {
		var tokens: std.ArrayList(Token) = .empty;
		var at: usize = 0;
		while (at < size) {
			const length: u16 = if (at == 0 or shape == .literals) 1 else @intCast(@min(size - at, @as(usize, if (shape == .short) 3 else 258)));
			// The last match may be too short to be one.
			try tokens.append(a, if (length < 3) .{ .lit = 0 } else .{ .match = .{ .length = length, .distance = 1 } });
			at += tokens.getLast().decodedLength();
		}
		const block = fixedHuffBlock(tokens.items, true);
		out.* = .of(block, try block.decodedLength());
		try std.testing.expectEqual(@as(usize, size), out.raw);
		try std.testing.expectEqual(tokens.items.len, out.literals + out.matches);
	}
	const modes = [_]Options{ .{ .reparse = false }, .{}, .{ .multi_start = true } };
	for (modes) |mode| {
		const literals = expectedBytes(mode, sizes[0]);
		const short = expectedBytes(mode, sizes[1]);
		const long = expectedBytes(mode, sizes[2]);
		// A search holds several copies of the token stream at eight bytes a
		// token, so the dense forms differ from the sparse one by at least two.
		try std.testing.expect(literals >= long + 16 * size);
		try std.testing.expect(short >= long + 16 * size);
		// A stored block is searched as literals.
		const stored: SearchSize = .of(.{ .is_last = true, .body = .{ .stored = &.{} } }, size);
		try std.testing.expectEqual(literals, expectedBytes(mode, stored));
	}
	// More work is never expected to need less: by mode, and by each count.
	const steps = [_]usize{ 0, 1, 4096, 300_000, REPARSE_MAX_RAW, REPARSE_MAX_RAW + 1, 64 << 20 };
	for (steps) |raw| for (steps) |literals| for (steps) |matches| {
		const one: SearchSize = .{ .raw = raw, .literals = literals, .matches = matches };
		for (modes[0..2], modes[1..]) |less, more| try std.testing.expect(expectedBytes(less, one) <= expectedBytes(more, one));
		for (modes) |mode| {
			for ([_]SearchSize{ .{ .raw = raw, .literals = literals + 1, .matches = matches }, .{ .raw = raw, .literals = literals, .matches = matches + 1 } }) |more| {
				try std.testing.expect(expectedBytes(mode, one) < expectedBytes(mode, more));
			}
			// Past the reparse scope a search is of another, smaller kind.
			if (raw != REPARSE_MAX_RAW) try std.testing.expect(expectedBytes(mode, one) < expectedBytes(mode, .{ .raw = raw + 1, .literals = literals, .matches = matches }));
		}
	};
	// A piece of a block just past the reparse scope can need more than the whole.
	const tail = 4096;
	const most = REPARSE_MAX_RAW;
	const all = try litTokens(a, try a.alloc(u8, most + tail));
	const whole: SearchSize = .of(fixedHuffBlock(all, true), all.len);
	var pieces = [_]Piece{ .{ .stored = false, .first = 0, .end = most, .from = 0, .to = most }, .{ .stored = false, .first = most, .end = all.len, .from = most, .to = all.len } };
	var parts = [_]Block{ fixedHuffBlock(all[0..most], false), fixedHuffBlock(all[most..], true) };
	var bits = [_]i64{ 0, 0 };
	const piece = expectedBytes(.{}, .of(parts[0], most));
	try std.testing.expect(piece > expectedBytes(.{}, whole));
	try std.testing.expect(expectedPieceBytes(.{}, whole, &.{.{ .pieces = &pieces, .parts = &parts, .bits = &bits, .total = 0 }}) >= piece + expectedPlanBytes(whole));
}

test "preserved encoding costs and deep copies agree with assembly" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const hex = "05e001040000000010000000000000000000000000000000000000000000000000000000000000000004";
	var extended_hclen: [hex.len / 2]u8 = undefined;
	_ = try std.fmt.hexToBytes(&extended_hclen, hex);
	const cases = [_][]const u8{ "\xf9\x00\x00\xff\xff", "\x03\xfc", &extended_hclen, "\x73\x1c\xf9\x00\x00" };
	for (cases) |data| {
		const blocks = try deflasm.parseDeflate(a, data);
		const b = blocks[0];
		var bits_buf: std.ArrayList(u8) = .empty;
		var w = common.BitWriter.init(&bits_buf, a);
		try deflasm.assembleBlock(&w, b);
		const cost: i64 = switch (b.body) {
			.stored => |raw| storedCost(0, raw),
			.huff => |h| if (h.is_fixed) fixedCost(h.tokens, h.encoding != null) else try dynBlockCost(h),
		};
		try std.testing.expectEqual(cost, @as(i64, @intCast(w.totalBits())));
		const cloned = try dupeBlock(a, b);
		var out: std.ArrayList(u8) = .empty;
		try deflasm.assembleDeflate(a, &out, &.{cloned});
		try std.testing.expectEqualSlices(u8, data, out.items);
	}
}

test "native encoding metadata survives valid edits and falls back after incompatible edits" {
	const p: Polisher = .{};
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const blocks = try deflasm.parseDeflate(a, "\x73\x1c\xf9\x00\x00");
	var b = blocks[0];
	try std.testing.expect(b.body.huff.tokens[1].match.original_alt258);
	const ordinary = [_]Token{ .{ .lit = 65 }, .{ .match = .{ .length = common.MAX_MATCH_LENGTH, .distance = 1 } } };
	try std.testing.expect(tokensEqual(b.body.huff.tokens, &ordinary));
	var out: std.ArrayList(u8) = .empty;
	// Constructing a new block around parsed tokens reconstructs normally.
	try deflasm.assembleDeflate(a, &out, &.{fixedHuffBlock(b.body.huff.tokens, true)});
	try std.testing.expectEqualSlices(u8, "\x73\x1c\x05\x00", out.items);
	// A changed match length must not re-emit the original length-258 spelling.
	const changed_tokens = try a.dupe(Token, b.body.huff.tokens);
	b.body.huff.tokens = changed_tokens;
	changed_tokens[1].match.length = 3;
	out.clearRetainingCapacity();
	try deflasm.assembleDeflate(a, &out, &.{b});
	const edited = try deflasm.parseDeflate(a, out.items);
	try std.testing.expectEqual(@as(u16, 3), edited[0].body.huff.tokens[1].match.length);
	// A new tree with no 284 invalidates the old preference even when the
	// parsed context is deliberately retained; cost and output must agree.
	changed_tokens[1].match.length = common.MAX_MATCH_LENGTH;
	var rebuilt = try p.encoder().complete(a, b.body.huff.tokens, true, .{});
	rebuilt.body.huff.encoding = b.body.huff.encoding;
	try std.testing.expectEqual(@as(u8, 0), rebuilt.body.huff.ll_lengths[284]);
	var w = common.BitWriter.init(&out, a);
	out.clearRetainingCapacity();
	try deflasm.assembleBlock(&w, rebuilt);
	try std.testing.expectEqual(try dynBlockCost(rebuilt.body.huff), @as(i64, @intCast(w.totalBits())));
	try w.alignByte();
	const reparsed = try deflasm.parseDeflate(a, out.items);
	try std.testing.expect(!reparsed[0].body.huff.tokens[1].match.original_alt258);
	// An edited CL alphabet can require more entries than the old HCLEN.
	rebuilt.body.huff.encoding = .{ .hclen = 18 };
	rebuilt.body.huff.cl_lengths[15] = 1;
	try std.testing.expectEqual(@as(usize, 19), deflasm.encodingHclen(rebuilt.body.huff));
	// Padding is retained only when its original width fits the new position.
	const stored = (try deflasm.parseDeflate(a, "\xf9\x00\x00\xff\xff"))[0];
	const prefix = fixedHuffBlock(&.{}, false);
	out.clearRetainingCapacity();
	try deflasm.assembleDeflate(a, &out, &.{ prefix, stored });
	const shifted = try a.dupe(u8, out.items);
	var plain = stored;
	plain.alignment_padding = null;
	out.clearRetainingCapacity();
	try deflasm.assembleDeflate(a, &out, &.{ prefix, plain });
	try std.testing.expectEqualSlices(u8, shifted, out.items);
	var last = (try deflasm.parseDeflate(a, "\x03\xfc"))[0];
	var literal = [_]Token{.{ .lit = 144 }};
	last.body.huff.tokens = &literal;
	out.clearRetainingCapacity();
	try deflasm.assembleDeflate(a, &out, &.{last});
	const changed = try a.dupe(u8, out.items);
	last.body.huff.encoding = null;
	out.clearRetainingCapacity();
	try deflasm.assembleDeflate(a, &out, &.{last});
	try std.testing.expectEqualSlices(u8, changed, out.items);
}

pub const SLOW_SEARCH_BUDGET: usize = 64;

/// A caller's signal that the process is short of memory. The caller decides
/// what "short" means and may share one signal among concurrent calls.
pub const MemoryPressure = struct {
	/// True while searches should give memory back.
	high: std.atomic.Value(bool) = .init(false),
	/// Extended state a search may add before it obeys the signal. A search
	/// that has just begun would free nothing by stopping, and the signal it
	/// sees may be about memory a finished search has since released.
	exempt: usize = 0,
	/// Called before each reading so the caller can refresh `high` without a
	/// thread of its own. A thread would cost every run a copy of this
	/// program's thread-local memo tables (0.95 MB, resident from the thread's
	/// start). Must be cheap and safe to call from several threads.
	refresh: ?*const fn (*MemoryPressure) void = null,
	/// Every block search reserves the bytes it is expected to hold at its
	/// peak (`expectedBytes`) before it starts and releases them when it ends,
	/// and so does the writing of a result that may be cut (`emitBlock`).
	/// Reservations total at most `limit`, except that one search may always
	/// run: otherwise a block whose search alone exceeds the limit could never
	/// be done. A pool thread reserves before it claims a task (`Ahead`), so
	/// no thread waits for memory while holding work another thread waits
	/// for. `high` complements this: it is reactive, so it cannot stop searches
	/// that all start while the process is still small, and reservations do
	/// not cover extended work. The default admits every search at once.
	limit: usize = std.math.maxInt(usize),
	// Reservation state, under `mutex`; only the methods below touch it.
	reserved: usize = 0,
	/// The largest `reserved` has been.
	most_reserved: usize = 0,
	mutex: pool.Mutex = .{},
	/// Broadcast by every `release`.
	released: pool.Condition = .{},

	pub fn isHigh(self: *MemoryPressure) bool {
		if (self.refresh) |refresh| refresh(self);
		return self.high.load(.monotonic);
	}

	/// Whether `bytes` more may be reserved now. Compares by subtraction:
	/// `reserved` may exceed `limit` while one oversize search runs.
	fn admits(self: *const MemoryPressure, bytes: usize) bool {
		return self.reserved == 0 or bytes <= self.limit -| self.reserved;
	}

	fn add(self: *MemoryPressure, bytes: usize) void {
		self.reserved += bytes;
		self.most_reserved = @max(self.most_reserved, self.reserved);
	}

	/// Wait until `bytes` may be reserved, then reserve them. The caller holds
	/// no reservation and no lock that a reservation holder could need.
	pub fn reserve(self: *MemoryPressure, bytes: usize) void {
		self.mutex.lock();
		defer self.mutex.unlock();
		while (!self.admits(bytes)) self.released.wait(&self.mutex);
		self.add(bytes);
	}

	/// Reserve `bytes` if `reserve` would not wait; false reserves nothing.
	pub fn tryReserve(self: *MemoryPressure, bytes: usize) bool {
		self.mutex.lock();
		defer self.mutex.unlock();
		if (!self.admits(bytes)) return false;
		self.add(bytes);
		return true;
	}

	pub fn release(self: *MemoryPressure, bytes: usize) void {
		self.mutex.lock();
		defer self.mutex.unlock();
		std.debug.assert(self.reserved >= bytes);
		self.reserved -= bytes;
		self.released.broadcast();
	}
};

/// Where the zero-padding search of the literal table runs.
pub const Padding = enum {
	/// On the winner of every evaluated configuration; padded forms are
	/// working states and their costs decide between configurations.
	candidates,
	/// Once, on the block search's record before it finishes, followed by a
	/// search from the padded record. Other candidates are never padded.
	record,
};

/// Search policy and optional caller-owned work storage. Neither is global.
pub const Options = struct {
	/// Neither placement dominates in size; `record` is faster on blocks that
	/// use few length symbols, where `candidates` builds a header for every
	/// unused literal/length count on every candidate.
	padding: Padding = .candidates,
	/// Additional work steps per starting point; null runs to exhaustion.
	search_budget: ?usize = 0,
	/// Bytes one block's search may retain (`ExploreStats.peak_search_bytes`)
	/// before its extended work stops; null is unlimited. Ordinary work still
	/// completes and may retain somewhat more.
	search_memory: ?usize = null,
	/// While the signal is high, a block search past its exemption stops its
	/// extended work exactly as at `search_memory`. Null is no signal.
	memory_pressure: ?*MemoryPressure = null,
	reparse: bool = true,
	/// Whether a reparsing block search tries the fixed-code parse
	/// (`BlockSearch.fixedParse`). For tests that compare a search with and
	/// without it; not exposed by the CLI or the C ABI.
	fixed_parse: bool = true,
	/// Whether a block search tries a block without matches under the uniform
	/// distance codes (`BlockSearch.uniformDistance`). For the same tests.
	uniform_dist: bool = true,
	/// The same for `BlockSearch.fixedAsDynamic`.
	fixed_as_dynamic: bool = true,
	/// After the block search, search the block again from two other
	/// encodings of its bytes, all literals and the fixed-code parse, and keep
	/// a strictly cheaper result (`searchBlock`). Up to three times the work.
	multi_start: bool = false,
	boundary_search: bool = false,
	/// Also propose cutting each result into blocks of any kind at the
	/// positions `proposeSplits` estimates (`emitBlock`). Unset, it follows
	/// `reparse`: a search without reparsing is asked for to be quick, and
	/// splitting there costs about half as much CPU time again, so there it
	/// has to be asked for as well. Read it through `splits`.
	split: ?bool = null,
	/// `emitBlock` takes a cut that saves at least one bit in this many of
	/// the bits it sends back to the block search; 0 takes any strict gain.
	cut_worth: u32 = CUT_WORTH,
	boundary_slack: u32 = (boundary.Options{}).slack,
	/// Minimum codewords in rebuilt distance trees: 0, 1 or 2.
	/// Inherited trees remain eligible; the floor affects search costs too.
	min_dist_codes: u8 = 2,
	explore_read: ExploreRead = .{},
	feedback_policy: FeedbackPolicy = .{},
	feedback_session: ?*FeedbackSession = null,
	memo: ?*OptimizerMemo = null,
	/// Accumulate across calls when supplied; otherwise counters are discarded.
	stats: ?*ExploreStats = null,
	/// Threads the caller lends to this call, for work that divides: the
	/// output is the same with any number of them, including none (null).
	/// Unused when `memo` or `feedback_session` is supplied, since neither
	/// may be shared between threads.
	helpers: ?*pool.Pool = null,
	/// Diagnostic: repeat each offset-free search of the stream driver's
	/// block loop at the other seven offsets and panic unless every result is
	/// identical. Searches of cut pieces and joined runs are not repeated.
	/// Multiplies the work by up to eight and keeps the stream on one thread;
	/// outputs are unchanged.
	check_offset_free: bool = false,

	pub fn splits(options: Options) bool {
		return options.split orelse options.reparse;
	}

	pub fn encoder(options: Options) encoding.Builder {
		std.debug.assert(options.min_dist_codes <= 2);
		return (Polisher{ .floor = options.min_dist_codes, .memo = options.memo }).encoder();
	}
};

pub const Checksum = enum { none, crc32, adler32 };
pub const Result = struct {
	/// End of the first stream, rounded up to a byte. Any suffix is untouched.
	consumed: usize,
	decoded_size: u64,
	/// Zero for .none; otherwise the requested checksum of decoded bytes.
	checksum: u32,
};
pub const StreamError = deflasm.ParseError || error{VerificationFailed};

/// Append one optimized stream and independently verify decoded equality.
/// `in` must not alias `out`. On error, restore the output's original length.
/// Only encoded output lives in `a`; parse/search scratch is recycled per block
/// and verification uses fixed-size windows. No container or file-size policy.
pub fn optimize(a: std.mem.Allocator, out: *std.ArrayList(u8), in: []const u8, options: Options, checksum: Checksum) StreamError!Result {
	std.debug.assert(options.min_dist_codes <= 2);
	const start = out.items.len;
	errdefer out.shrinkRetainingCapacity(start);
	var consumed: usize = undefined;
	try optimizeDeflateFusedConsumed(options, a, out, in, &consumed);
	std.debug.assert(consumed <= in.len);
	return verify(in[0..consumed], out.items[start..], checksum);
}

/// Inspect one stream without optimizing it. Parse before invoking the
/// independent inflater, which assumes complete input. Used for opaque BGZF.
pub fn inspect(a: std.mem.Allocator, in: []const u8, checksum: Checksum) StreamError!Result {
	var scratch = std.heap.ArenaAllocator.init(a);
	defer scratch.deinit();
	var consumed: usize = undefined;
	_ = try deflasm.parseDeflateConsumed(scratch.allocator(), in, &consumed);
	return verify(in[0..consumed], null, checksum);
}

/// Bit-exact parse/assembly of one stream, reporting its consumed extent.
pub fn roundtrip(a: std.mem.Allocator, out: *std.ArrayList(u8), in: []const u8) deflasm.ParseError!usize {
	const start = out.items.len;
	errdefer out.shrinkRetainingCapacity(start);
	var scratch = std.heap.ArenaAllocator.init(a);
	defer scratch.deinit();
	var consumed: usize = undefined;
	const blocks = try deflasm.parseDeflateConsumed(scratch.allocator(), in, &consumed);
	try deflasm.assembleDeflate(a, out, blocks);
	return consumed;
}

/// Parsed input is required: Zig's independent inflater is not a safe parser
/// for arbitrary truncated streams. Collect integrity during the equality pass.
fn verify(orig: []const u8, opt: ?[]const u8, checksum: Checksum) StreamError!Result {
	const flate = std.compress.flate;
	var in1 = std.Io.Reader.fixed(orig);
	var win1: [flate.max_window_len]u8 = undefined;
	var d1 = flate.Decompress.init(&in1, .raw, &win1);
	var in2 = std.Io.Reader.fixed(opt orelse &.{});
	var win2: [flate.max_window_len]u8 = undefined;
	var d2 = flate.Decompress.init(&in2, .raw, &win2);
	var b1: [65536]u8 = undefined;
	var b2: [65536]u8 = undefined;
	var crc = Crc32.init();
	var adler = std.hash.Adler32{};
	var length: u64 = 0;
	while (true) {
		const n1 = d1.reader.readSliceShort(&b1) catch return error.Malformed;
		if (opt != null) {
			const n2 = d2.reader.readSliceShort(&b2) catch return error.VerificationFailed;
			if (n1 != n2 or !std.mem.eql(u8, b1[0..n1], b2[0..n2])) return error.VerificationFailed;
		}
		if (n1 == 0) break;
		switch (checksum) {
			.none => {},
			.crc32 => crc.update(b1[0..n1]),
			.adler32 => adler.update(b1[0..n1]),
		}
		length += n1;
	}
	return .{ .consumed = orig.len, .decoded_size = length,
		.checksum = switch (checksum) { .none => 0, .crc32 => crc.final(), .adler32 => adler.adler } };
}

fn optimizeDeflateBytes(options: Options, a: std.mem.Allocator, in: []const u8) StreamError![]u8 {
	var out: std.ArrayList(u8) = .empty;
	_ = try optimize(a, &out, in, options, .none);
	return out.items;
}

fn inflateEql(orig: []const u8, opt: []const u8) bool {
	_ = verify(orig, opt, .none) catch return false;
	return true;
}

test "stream interface owns extent, integrity, rollback and independent options" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const input = [_]u8{ 1, 3, 0, 0xfc, 0xff, 'a', 'b', 'c', 0xde, 0xad };
	for ([_]bool{ true, false }) |reparse_on| {
		for (0..3) |floor| {
			for ([_]Checksum{ .none, .crc32, .adler32 }) |checksum| {
				var out: std.ArrayList(u8) = .empty;
				try out.appendSlice(a, "prefix");
				const result = try optimize(a, &out, &input, .{
					.reparse = reparse_on, .min_dist_codes = @intCast(floor),
				}, checksum);
				try std.testing.expectEqual(8, result.consumed);
				try std.testing.expectEqual(3, result.decoded_size);
				try std.testing.expectEqual(@as(u32, switch (checksum) {
					.none => 0, .crc32 => Crc32.hash("abc"), .adler32 => 0x024d0127,
				}), result.checksum);
				try std.testing.expectEqualSlices(u8, "prefix", out.items[0..6]);

			}
		}
	}
	var out: std.ArrayList(u8) = .empty;
	try out.appendSlice(a, "prefix");
	const malformed = [_]u8{ 0, 1, 0, 0xfe, 0xff, 'a', 7 };
	try std.testing.expectError(error.Malformed, optimize(a, &out, &malformed, .{ .reparse = false, .min_dist_codes = 0 }, .none));
	try std.testing.expectEqualSlices(u8, "prefix", out.items);

	try std.testing.expectEqual(8, try roundtrip(a, &out, &input));
	try std.testing.expectEqualSlices(u8, input[0..8], out.items[6..]);
	const info = try inspect(a, &input, .crc32);
	try std.testing.expectEqual(8, info.consumed);
	try std.testing.expectEqual(3, info.decoded_size);
	try std.testing.expectEqual(Crc32.hash("abc"), info.checksum);
}

test "stream verifier refuses changed output" {
	const good = [_]u8{ 1, 3, 0, 0xfc, 0xff, 'a', 'b', 'c' };
	const changed = [_]u8{ 1, 3, 0, 0xfc, 0xff, 'a', 'b', 'd' };
	try std.testing.expectError(error.VerificationFailed, verify(&good, &changed, .crc32));
}

test "projection memo preserves results when a caller changes the distance floor" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var memo = try OptimizerMemo.init(a, 16);
	defer memo.deinit();
	var sub = std.heap.ArenaAllocator.init(a);
	defer sub.deinit();
	var states = [_]std.heap.ArenaAllocator{ std.heap.ArenaAllocator.init(a), std.heap.ArenaAllocator.init(a) };
	defer for (&states) |*state| state.deinit();
	var tokens: [52]Token = undefined;
	for (tokens[0..48], 0..) |*t, i| t.* = .{ .lit = @intCast(0x40 + i % 16) };
	for (tokens[48..]) |*t| t.* = .{ .match = .{ .length = 3, .distance = 5 } };
	const block = try (Options{}).encoder().complete(a, &tokens, true, .{});
	const program = try ir.Program.decode(a, block, &.{});
	for ([_]u8{ 2, 0, 1, 2 }) |floor| {
		const cold = try optimizeBlock(.{ .min_dist_codes = floor }, a, &sub, &states, block, program.prior(), 0);
		const warm = try optimizeBlock(.{ .min_dist_codes = floor, .memo = &memo }, a, &sub, &states, block, program.prior(), 0);
		try std.testing.expectEqualStrings(try blockBytes(a, cold.block), try blockBytes(a, warm.block));
	}
}


test "continuations retain Huffman input when stored wins initial polishing" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	// Uniform random bytes, then a copy of their first 256 as fixed literals.
	// Stored beats every literal encoding and the fixed parse with its one
	// match (fixed literals average 8.44 bits); only a dynamic reparse that
	// finds the match beats stored, and only extended work walks the input.
	var tokens: [6256]Token = undefined;
	var prng = std.Random.DefaultPrng.init(0x5704ed);
	for (tokens[0..6000]) |*token| token.* = .{ .lit = prng.random().int(u8) };
	for (tokens[6000..], tokens[0..256]) |*token, source| token.* = source;
	const block: Block = .{ .is_last = true, .body = .{ .huff = .{
		.is_fixed = true, .tokens = &tokens, .ll_lengths = &.{}, .dist_lengths = &.{},
		.cl_lengths = @splat(0), .cl_entries = &.{},
	} } };
	const input = try blockBytes(a, block);
	const stored = try optimizeDeflateBytes(.{}, a, input);
	const blocks = try deflasm.parseDeflate(a, stored);
	try std.testing.expectEqual(1, blocks.len);
	try std.testing.expect(blocks[0].body == .stored);

	var stats: ExploreStats = .{};
	const options: Options = .{ .search_budget = 1, .stats = &stats };
	const out = try optimizeDeflateBytes(options, a, input);
	try std.testing.expect(stats.frontier_steps > 0);
	try std.testing.expect(out.len < stored.len);
	try std.testing.expect(inflateEql(input, out));
	try std.testing.expectEqualSlices(u8, out, try optimizeDeflateBytes(options, a, out));
}

test "continuations explore losing candidates and close their improvements" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	// Corpus witness: padding makes 2351 bits beat a 2354-bit intermediate
	// whose continuation reaches 2345. A winner-only restart misses that path.
	const hex = "9d932f8ec24014c6bf6e07040d822b902a1c09b609962b20918021249c008221582ec00d0807d89e0133860202816a50c5f05b45537629dddd2f1935f3be3f6fde930a00843ce3b3a8e63b0187c3817abdce7abd06207bff51a42e49e3f158fbfd5ec6983f890b60bbdd228976bbfd8810be55cc864d9204dff731c6b0dbed7ed87fa9b8582cf03c8fe974ca7c3e471283c1a058fd41d0ed769184245cd7a55aad72b95c00e2a2e2304912acb56c361b7cdf47128ee3d0eff789e338ff0b1fd947a311c61886c321e7f399d96c86e77948623299e4f700c05a8bebbaa9fd5aadc672b9248a227abd1ec7e3f13dc16ab54a8bb3a7d96c72bfdf739b980e52abd552a954fa411e4591e238ed5fae8310200c433a9d0ee572f9c9451004586b5f4670b224920249ba5eaf3a9d4ebadd6e4f8f1b8d862a958aa322bcd8c0df0dd27ff005";
	var bytes: [hex.len / 2]u8 = undefined;
	const input = try std.fmt.hexToBytes(&bytes, hex);
	const options: Options = .{ .search_budget = 64 };
	const out = try optimizeDeflateBytes(options, a, input);
	try std.testing.expect(inflateEql(input, out));
	const blocks = try deflasm.parseDeflate(a, out);
	try std.testing.expectEqual(1, blocks.len);
	try std.testing.expect(try blockCost(0, blocks[0]) <= 2345);
	try std.testing.expectEqualSlices(u8, out, try optimizeDeflateBytes(options, a, out));
}


test "compatible winners retain constrained construction continuations" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const hex = "6dc1d716c1501040d1b993ab137da247102dd139ffff69786079b0b7fca53c9cfc222e5d9dfcc0820be0e44dc161c17036bfa0e0845e0696ec76c900b21e4258d86239e4c6a610229c2a3eb51c724b7de58c70acfab5d58b8dc0d6be7644087d8a2dbbfba691fa1021cac03aabd1d4208b1005c5fa8b38321454de1807ed726b827ce8edf07257f9525e54fe7a02";
	var bytes: [hex.len / 2]u8 = undefined;
	const input = try std.fmt.hexToBytes(&bytes, hex);
	const ordinary = try optimizeDeflateBytes(.{}, a, input);
	const extended = try optimizeDeflateBytes(.{ .search_budget = 64 }, a, input);
	const ordinary_bits = try blockCost(0, (try deflasm.parseDeflate(a, ordinary))[0]);
	const extended_bits = try blockCost(0, (try deflasm.parseDeflate(a, extended))[0]);
	try std.testing.expect(ordinary_bits <= 1093);
	try std.testing.expect(extended_bits <= ordinary_bits);
	try std.testing.expect(inflateEql(input, extended));
	try std.testing.expectEqualSlices(u8, extended, try optimizeDeflateBytes(.{ .search_budget = 64 }, a, extended));
}


test "a new record receives its own bounded search" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const hex = "05c1072302601440d1fbbd47114256484864ef555676baffffff38072054d502008477870bb5fade950580f83bce9c5f696476bf0a109ee4d283fadccc8e057c9c58be7db1843fedbc103ccafb7e6360c1d7ca86e05c5d07f51bd56665044e350dfbb3b5daa907390467162da1aa9b933fe06e3e09400cabab82d7b9fe6b81b09b6742d8cbf69bfabe9fadbf00e2bb97d55667673ab73f0380f072ab92936be7e3000042c71f230d0000000000fe01";
	var bytes: [hex.len / 2]u8 = undefined;
	const input = try std.fmt.hexToBytes(&bytes, hex);
	const options: Options = .{ .search_budget = 64 };
	const output = try optimizeDeflateBytes(options, a, input);
	try std.testing.expect(inflateEql(input, output));
	try std.testing.expectEqualSlices(u8, output, try optimizeDeflateBytes(options, a, output));
}


test "a search memory limit stops extended work, and bounds an unlimited budget" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	// The losing-candidate witness above: extended work finds and retains more.
	const hex = "9d932f8ec24014c6bf6e07040d822b902a1c09b609962b20918021249c008221582ec00d0807d89e0133860202816a50c5f05b45537629dddd2f1935f3be3f6fde930a00843ce3b3a8e63b0187c3817abdce7abd06207bff51a42e49e3f158fbfd5ec6983f890b60bbdd228976bbfd8810be55cc864d9204dff731c6b0dbed7ed87fa9b8582cf03c8fe974ca7c3e471283c1a058fd41d0ed769184245cd7a55aad72b95c00e2a2e2304912acb56c361b7cdf47128ee3d0eff789e338ff0b1fd947a311c61886c321e7f399d96c86e77948623299e4f700c05a8bebbaa9fd5aadc672b9248a227abd1ec7e3f13dc16ab54a8bb3a7d96c72bfdf739b980e52abd552a954fa411e4591e238ed5fae8310200c433a9d0ee572f9c9451004586b5f4670b224920249ba5eaf3a9d4ebadd6e4f8f1b8d862a958aa322bcd8c0df0dd27ff005";
	var bytes: [hex.len / 2]u8 = undefined;
	const input = try std.fmt.hexToBytes(&bytes, hex);
	var ordinary: ExploreStats = .{};
	_ = try optimizeDeflateBytes(.{ .stats = &ordinary }, a, input);
	var extended: ExploreStats = .{};
	_ = try optimizeDeflateBytes(.{ .search_budget = 64, .stats = &extended }, a, input);
	try std.testing.expect(ordinary.peak_search_bytes > 0);
	try std.testing.expect(extended.peak_search_bytes > ordinary.peak_search_bytes);

	// Any search already exceeds a zero limit, so no extended step may run.
	var refused: ExploreStats = .{};
	const unextended = try optimizeDeflateBytes(.{ .search_budget = 64, .search_memory = 0, .stats = &refused }, a, input);
	try std.testing.expect(inflateEql(input, unextended));
	try std.testing.expectEqual(0, refused.frontier_steps);
	try std.testing.expect(refused.frontier_limited > 0);
	try std.testing.expectEqual(0, refused.frontier_exhausted);
	try std.testing.expect(refused.peak_search_bytes < extended.peak_search_bytes);

	// Without a step budget the limit is what ends the search. Ordinary work
	// finishes after it, so the peak may pass the limit, but not by a search's
	// worth: the bounded run's peak is the yardstick here.
	const limit = ordinary.peak_search_bytes + (extended.peak_search_bytes - ordinary.peak_search_bytes) / 2;
	var bounded: ExploreStats = .{};
	const output = try optimizeDeflateBytes(.{ .search_budget = null, .search_memory = limit, .stats = &bounded }, a, input);
	try std.testing.expect(inflateEql(input, output));
	try std.testing.expect(bounded.frontier_steps > 0);
	try std.testing.expect(bounded.frontier_limited > 0);
	try std.testing.expect(bounded.peak_search_bytes > limit);
	try std.testing.expect(bounded.peak_search_bytes < 2 * extended.peak_search_bytes);
	try std.testing.expectEqual(1, bounded.memory_stops);
	try std.testing.expectEqual(0, extended.memory_stops);

	// A raised signal with no exemption refuses extended work like a zero limit.
	var pressure: MemoryPressure = .{ .high = .init(true) };
	var pressed: ExploreStats = .{};
	const shed = try optimizeDeflateBytes(.{ .search_budget = null, .memory_pressure = &pressure, .stats = &pressed }, a, input);
	try std.testing.expectEqualSlices(u8, unextended, shed);
	try std.testing.expectEqual(0, pressed.frontier_steps);
	try std.testing.expectEqual(1, pressed.memory_stops);
	// An exemption lets the search add that much extended state first, and
	// an unlimited search then ends on the signal alone.
	pressure.exempt = (extended.peak_search_bytes - ordinary.peak_search_bytes) / 2;
	var exempted: ExploreStats = .{};
	const partial = try optimizeDeflateBytes(.{ .search_budget = null, .memory_pressure = &pressure, .stats = &exempted }, a, input);
	try std.testing.expect(inflateEql(input, partial));
	try std.testing.expect(exempted.frontier_steps > 0);
	try std.testing.expectEqual(1, exempted.memory_stops);
	try std.testing.expect(exempted.peak_search_bytes < 2 * extended.peak_search_bytes);
	// A low signal changes nothing.
	pressure.high.store(false, .monotonic);
	var calm: ExploreStats = .{};
	const same = try optimizeDeflateBytes(.{ .search_budget = 64, .memory_pressure = &pressure, .stats = &calm }, a, input);
	try std.testing.expectEqual(extended.frontier_steps, calm.frontier_steps);
	try std.testing.expectEqual(0, calm.memory_stops);
	try std.testing.expect(inflateEql(input, same));
}

test "unchanged stored blocks preserve padding at their original offset" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	// Fixed literal A, then stored bytes beginning at bit offset 2.
	var input: [263]u8 = undefined;
	@memcpy(input[0..7], &[_]u8{ 0x72, 0x04, 0xe4, 0, 1, 0xff, 0xfe });
	for (input[7..], 0..) |*b, i| b.* = @intCast(i);
	const output = try optimizeDeflateBytes(.{ .reparse = false }, a, &input);
	try std.testing.expectEqualSlices(u8, &input, output);
}

/// `raw` cut into stored blocks of `sizes` (the last entry repeats), after
/// `lead` fixed nine-bit literals, which set the first header's bit offset.
/// `tail` 0 ends the stream on the run, 1 on an empty stored block after it,
/// 2 on a fixed block of one repeat.
fn storedRunStream(a: std.mem.Allocator, raw: []const u8, sizes: []const usize, lead: usize, tail: u2) ![]const u8 {
	var blocks: std.ArrayList(Block) = .empty;
	if (lead != 0) {
		const tokens = try a.alloc(Token, lead);
		for (tokens, 0..) |*t, i| t.* = .{ .lit = @intCast(144 + i) };
		try blocks.append(a, fixedHuffBlock(tokens, false));
	}
	var pos: usize = 0;
	var i: usize = 0;
	while (pos < raw.len) : (i += 1) {
		const end = @min(raw.len, pos + sizes[@min(i, sizes.len - 1)]);
		try blocks.append(a, .{ .is_last = tail == 0 and end == raw.len, .body = .{ .stored = raw[pos..end] } });
		pos = end;
	}
	switch (tail) {
		0 => {},
		1 => try blocks.append(a, .{ .is_last = true, .body = .{ .stored = &.{} } }),
		2 => {
			const tokens = try a.alloc(Token, 1);
			tokens[0] = .{ .match = .{ .length = 258, .distance = 1 } };
			try blocks.append(a, fixedHuffBlock(tokens, true));
		},
		3 => unreachable,
	}
	var out: std.ArrayList(u8) = .empty;
	try deflasm.assembleDeflate(a, &out, blocks.items);
	return out.items;
}

test "a stored run is rewritten with the fewest blocks its bytes need" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var prng = std.Random.DefaultPrng.init(0x570ed);
	const noise = try a.alloc(u8, 200_000);
	prng.random().bytes(noise);
	const full = [_]usize{StoredRun.LIMIT};
	const Case = struct { size: usize, sizes: []const usize, removed: usize };
	const cases = [_]Case{
		.{ .size = 200_000, .sizes = &.{30_000}, .removed = 3 }, // 7 blocks, 4 needed
		.{ .size = 137_070, .sizes = &.{ 65_535, 3_000, 65_535, 3_000 }, .removed = 1 },
		.{ .size = 65_535, .sizes = &.{ 2_000, 60_000, 3_535 }, .removed = 2 }, // one block exactly full
		.{ .size = 67_535, .sizes = &.{ 2_000, 65_535 }, .removed = 0 },
		.{ .size = 80_000, .sizes = &.{40_000}, .removed = 0 }, // already two: boundaries stay
		.{ .size = 200_000, .sizes = &.{ 65_535, 30_000 }, .removed = 2 }, // the first block stands
	};
	for (cases) |case| for (0..8) |lead| for (0..3) |tail| for ([_]bool{ true, false }) |discover| {
		// Every bit offset of the first header where the run becomes one block,
		// whose final flag then lies there; two offsets elsewhere.
		if (case.size != StoredRun.LIMIT and lead != 0 and lead != 5) continue;
		const options: Options = .{ .reparse = discover };
		const raw = noise[0..case.size];
		const input = try storedRunStream(a, raw, case.sizes, lead, @intCast(tail));
		const output = try optimizeDeflateBytes(options, a, input);
		errdefer std.debug.print("case size {} first {} lead {} tail {} reparse {}\n", .{ case.size, case.sizes[0], lead, tail, discover });
		try std.testing.expect(inflateEql(input, output));
		// The same bytes given at the fewest blocks: nothing to rewrite there,
		// so the two inputs must end as the same stream.
		const joined = try optimizeDeflateBytes(options, a, try storedRunStream(a, raw, &full, lead, @intCast(tail)));
		if (case.removed != 0) try std.testing.expectEqualSlices(u8, joined, output);
		try std.testing.expectEqual(joined.len, output.len);
		try std.testing.expectEqualSlices(u8, output, try optimizeDeflateBytes(options, a, output));
		// An empty final block gives its flag to the run's last block (three bytes
		// here); the fixed tail may be re-encoded, so only the run alone is exact.
		if (tail == 0 and lead == 0) try std.testing.expectEqual(input.len - 5 * case.removed, output.len);
		if (case.removed == 0 and tail == 0 and lead == 0) try std.testing.expectEqualSlices(u8, input, output);
	};
}

test "a stored run is rewritten in front of a stored result cut into pieces" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var prng = std.Random.DefaultPrng.init(0xc105e);
	const random = prng.random();
	// Two stored blocks where one would do, then one of sixteen byte values
	// in front of noise: its search answers stored, and the text is cut off.
	// The run is known to be over only once those pieces are written.
	const run = 10_000;
	const text = 1000;
	const sizes = [_]usize{ 5_000, 5_000, text + 20_000, 3_000 };
	for (0..3) |_| {
		const raw = try a.alloc(u8, run + text + 23_000);
		random.bytes(raw);
		for (raw[run..][0..text]) |*b| b.* = random.uintLessThan(u8, 16);
		for ([_]usize{ raw.len - 3_000, raw.len }) |size| for (0..8) |lead| for (0..3) |tail| for ([_]bool{ true, false }) |discover| {
			const options: Options = .{ .reparse = discover };
			const input = try storedRunStream(a, raw[0..size], &sizes, lead, @intCast(tail));
			errdefer std.debug.print("size {} lead {} tail {} reparse {}\n", .{ size, lead, tail, discover });
			const output = try optimizeDeflateBytes(options, a, input);
			try std.testing.expect(inflateEql(input, output));
			// About half of the text's bytes, and the header of the block the run loses.
			try std.testing.expect(output.len + 400 < input.len);
			try std.testing.expectEqualSlices(u8, output, try optimizeDeflateBytes(options, a, output));
		};
	}
}

test "a rewritten stored run is searched in the same call" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var prng = std.Random.DefaultPrng.init(0xb10c5);
	const random = prng.random();
	// Each 1,024-byte piece holds 64 byte values eight times, 64 four times
	// and 128 twice, shuffled: 7.75 bits a byte under its own best code, 32
	// bytes less than stored, which the code's header outweighs. Sixty
	// pieces share the code and pay for one header.
	var values: [256]u8 = undefined;
	for (&values, 0..) |*v, i| v.* = @intCast(i);
	random.shuffle(u8, &values);
	const pieces = 60;
	const raw = try a.alloc(u8, pieces * 1024);
	for (0..pieces) |p| {
		const piece = raw[p * 1024 ..][0..1024];
		var n: usize = 0;
		for (values, 0..) |v, i| {
			const count: usize = if (i < 64) 8 else if (i < 128) 4 else 2;
			@memset(piece[n..][0..count], v);
			n += count;
		}
		random.shuffle(u8, piece);
	}
	for ([_]bool{ true, false }) |discover| {
		const options: Options = .{ .reparse = discover };
		const one = try storedRunStream(a, raw[0..1024], &.{1024}, 0, 0);
		try std.testing.expectEqualSlices(u8, one, try optimizeDeflateBytes(options, a, one));
		const output = try optimizeDeflateBytes(options, a, try storedRunStream(a, raw, &.{1024}, 0, 0));
		try std.testing.expect(output.len < raw.len - 1024);
		try std.testing.expectEqualSlices(u8, output, try optimizeDeflateBytes(options, a, output));
		try std.testing.expectEqualSlices(u8, try optimizeDeflateBytes(options, a, try storedRunStream(a, raw, &.{StoredRun.LIMIT}, 0, 0)), output);
	}
}

test "bytes cheaper stored are cut out of a Huffman block" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var prng = std.Random.DefaultPrng.init(0xc07);
	const random = prng.random();
	const p: Polisher = .{};
	// Sixteen byte values: about four bits each under their own code.
	const text = try a.alloc(u8, 3000);
	for (text) |*b| b.* = random.uintLessThan(u8, 16);
	const noise = try a.alloc(u8, 100_000);
	random.bytes(noise);
	// Pieces in order. One dynamic block of literals is the input; the same
	// pieces as separate blocks, noise stored, is the encoding the cut
	// should reach. `again` repeats the text piece before it, so the piece
	// after a stored one is matches into bytes on the far side of it.
	const Part = struct { kind: enum { text, noise, again }, size: usize };
	const cases = [_][]const Part{
		&.{ .{ .kind = .text, .size = 400 }, .{ .kind = .noise, .size = 13_000 } },
		&.{ .{ .kind = .noise, .size = 13_000 }, .{ .kind = .text, .size = 400 } },
		&.{ .{ .kind = .text, .size = 1500 }, .{ .kind = .noise, .size = 5_000 }, .{ .kind = .text, .size = 1500 } },
		&.{ .{ .kind = .text, .size = 3000 }, .{ .kind = .noise, .size = 90_000 } }, // tail above one stored block
		&.{ .{ .kind = .noise, .size = 2_000 }, .{ .kind = .text, .size = 500 }, .{ .kind = .noise, .size = 2_000 } },
		&.{ .{ .kind = .text, .size = 1500 }, .{ .kind = .noise, .size = 5_000 }, .{ .kind = .again, .size = 1500 } },
	};
	for (cases) |pieces| for ([_]bool{ true, false }) |discover| {
		const options: Options = .{ .reparse = discover };
		var raw: std.ArrayList(u8) = .empty;
		var parts: std.ArrayList(Block) = .empty;
		var text_at: usize = 0;
		var noise_at: usize = 0;
		for (pieces, 0..) |piece, i| {
			const last = i == pieces.len - 1;
			if (piece.kind == .noise) {
				const bytes = noise[noise_at..][0..piece.size];
				noise_at += piece.size;
				try raw.appendSlice(a, bytes);
				var pos: usize = 0;
				while (pos < bytes.len) : (pos += StoredRun.LIMIT) {
					const end = @min(bytes.len, pos + StoredRun.LIMIT);
					try parts.append(a, .{ .is_last = last and end == bytes.len, .body = .{ .stored = bytes[pos..end] } });
				}
			} else {
				if (piece.kind == .again) text_at -= piece.size;
				const bytes = text[text_at..][0..piece.size];
				text_at += piece.size;
				try raw.appendSlice(a, bytes);
				try parts.append(a, try p.encoder().complete(a, try litTokens(a, bytes), last, .{}));
			}
		}
		const whole = try blockBytes(a, try p.encoder().complete(a, try litTokens(a, raw.items), true, .{}));
		var separate: std.ArrayList(u8) = .empty;
		try deflasm.assembleDeflate(a, &separate, parts.items);
		const want = try optimizeDeflateBytes(options, a, separate.items);
		const output = try optimizeDeflateBytes(options, a, whole);
		errdefer std.debug.print("pieces {} first {s} reparse {}: whole {} separate {} output {}\n", .{ pieces.len, @tagName(pieces[0].kind), discover, whole.len, want.len, output.len });
		try std.testing.expect(inflateEql(whole, output));
		// The cut is proposed from estimated prices and settled by bounded
		// exact moves; it may sit a few bytes from the piece boundary.
		try std.testing.expect(output.len <= want.len + 4);
		try std.testing.expectEqualSlices(u8, output, try optimizeDeflateBytes(options, a, output));
	};
}

/// `count` bytes drawn evenly from `values` consecutive byte values from `base`.
fn drawBytes(a: std.mem.Allocator, random: std.Random, count: usize, base: u8, values: u8) ![]u8 {
	const bytes = try a.alloc(u8, count);
	for (bytes) |*b| b.* = base + random.uintLessThan(u8, values);
	return bytes;
}

test "split proposals cut where the symbols change and nowhere in even data" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var prng = std.Random.DefaultPrng.init(0x5917);
	const random = prng.random();
	const Case = struct { sizes: []const usize };
	for ([_]Case{ .{ .sizes = &.{ 2000, 3000 } }, .{ .sizes = &.{ 500, 4000, 700 } }, .{ .sizes = &.{6000} } }) |case| {
		var raw: std.ArrayList(u8) = .empty;
		for (case.sizes, 0..) |size, i| try raw.appendSlice(a, try drawBytes(a, random, size, @intCast(60 * i), 24));
		const tokens = try litTokens(a, raw.items);
		const starts = try a.alloc(usize, tokens.len + 1);
		for (starts, 0..) |*s, i| s.* = i;
		const pieces = try proposeSplits(a, tokens, starts);
		if (case.sizes.len == 1) {
			try std.testing.expect(pieces == null);
			// Even data cut in four anyway: the exact prices must join it
			// back into one block, the final flag on it.
			var planner: CutPlanner = .{ .a = a, .options = .{ .split = true }, .block = try (Polisher{}).encoder().complete(a, tokens, true, .{}),
				.raw = raw.items, .tokens = tokens, .starts = starts, .offset = 0, .free = true };
			const quarters = try a.alloc(Piece, 4);
			for (quarters, 0..) |*piece, i| piece.* = .{ .stored = false, .first = i * 1500, .end = (i + 1) * 1500, .from = i * 1500, .to = (i + 1) * 1500 };
			try std.testing.expect(try planner.settle(quarters) == null);
			var made = try planner.plan(quarters);
			try planner.join(&made);
			try std.testing.expectEqual(1, made.pieces.len);
			try std.testing.expectEqual(6000, made.pieces[0].end);
			try std.testing.expect(made.parts[0].is_last);
			try std.testing.expectEqual(try blockCost(0, made.parts[0]), made.total);
			continue;
		}
		// Each change of alphabet has a proposed boundary within a few tokens.
		var at: usize = 0;
		for (case.sizes[0 .. case.sizes.len - 1]) |size| {
			at += size;
			var nearest: usize = std.math.maxInt(usize);
			for (pieces.?[1..]) |piece| nearest = @min(nearest, if (piece.first > at) piece.first - at else at - piece.first);
			try std.testing.expect(nearest <= 8);
		}
	}
}

test "Options.split writes pieces with codes of their own" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var prng = std.Random.DefaultPrng.init(0x5918);
	const random = prng.random();
	const p: Polisher = .{};
	// Three stretches over disjoint alphabets of 24 byte values, and a last
	// one of noise: one code for all of it wastes about a bit and a half on
	// every byte of the first three.
	const sizes = [_]usize{ 3000, 2000, 4000, 3000 };
	var raw: std.ArrayList(u8) = .empty;
	var parts: std.ArrayList(Block) = .empty;
	for (sizes, 0..) |size, i| {
		const bytes = if (i == 3) noise: {
			const bytes = try a.alloc(u8, size);
			random.bytes(bytes);
			break :noise bytes;
		} else try drawBytes(a, random, size, @intCast(60 * i), 24);
		try raw.appendSlice(a, bytes);
		try parts.append(a, try p.encoder().complete(a, try litTokens(a, bytes), i == 3, .{}));
	}
	const whole = try blockBytes(a, try p.encoder().complete(a, try litTokens(a, raw.items), true, .{}));
	var separate: std.ArrayList(u8) = .empty;
	try deflasm.assembleDeflate(a, &separate, parts.items);
	for ([_]bool{ true, false }) |discover| {
		const options: Options = .{ .reparse = discover, .split = true, .cut_worth = 0 };
		const want = try optimizeDeflateBytes(options, a, separate.items);
		const output = try optimizeDeflateBytes(options, a, whole);
		errdefer std.debug.print("reparse {}: whole {} separate {} output {}\n", .{ discover, whole.len, want.len, output.len });
		try std.testing.expect(inflateEql(whole, output));
		try std.testing.expect(output.len <= want.len + 4);
		try std.testing.expectEqualSlices(u8, output, try optimizeDeflateBytes(options, a, output));
		// Unset, the option follows `reparse`.
		try std.testing.expectEqual(discover, (Options{ .reparse = discover }).splits());
		// Without it only the noise is cut off: the three texts stay one
		// block, which is larger.
		var plain = options;
		plain.split = false;
		const unsplit = try optimizeDeflateBytes(plain, a, whole);
		try std.testing.expect(inflateEql(whole, unsplit));
		try std.testing.expect(unsplit.len > output.len + 500);
		try std.testing.expectEqual(2, (try deflasm.parseDeflate(a, unsplit)).len);
	}
}

test "a cached transition preserves another walk's remaining rounds" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var scratch = std.heap.ArenaAllocator.init(a);
	var sub = std.heap.ArenaAllocator.init(a);
	var states = [_]std.heap.ArenaAllocator{ .init(a), .init(a) };
	var memo = try OptimizerMemo.init(a, 16);
	defer memo.deinit();
	var session: FeedbackSession = .{ .a = a };
	var stats: ExploreStats = .{};
	var tokens: [512]Token = undefined;
	for (&tokens, 0..) |*token, i| token.* = .{ .lit = @truncate(i) };
	const input = fixedHuffBlock(&tokens, true);
	var search: BlockSearch = .{ .arena = &arena, .a = a, .scratch = &scratch, .options = .{},
		.input = input, .input_bits = try blockCost(0, input), .program = try ir.Program.decode(a, input, &.{}),
		.offset = 0, .sub = &sub, .polish_states = &states, .memo = &memo, .session = &session, .stats = &stats,
		.stored_in_reach = false };
	defer search.deinit();
	try search.start(0, null);
	_ = search.agenda().primary.pop(search.feedback_jobs.items); // Exercise the original Huffman seed directly.
	const short: BlockSearch.Walk = .{ .recipe = .{ .state = 0, .floor = 0 }, .seed = 0, .best = 0, .remaining = 1 };
	try std.testing.expect(try search.step(.{ .walk = short }, true));
	const first = search.agenda().primary.pop(search.feedback_jobs.items).?;
	try std.testing.expect(first == .polish);
	try std.testing.expect(first.polish.state != 0);

	var longer = short;
	longer.remaining = 2;
	try std.testing.expect(!try search.step(.{ .walk = longer }, true));
	const resumed = search.agenda().primary.pop(search.feedback_jobs.items);
	try std.testing.expect(resumed != null and resumed.? == .walk);
	try std.testing.expectEqual(first.polish.state, resumed.?.walk.recipe.state);
	try std.testing.expectEqual(1, resumed.?.walk.remaining);
}

/// Bytes for the fixed-parse tests: tiny alphabets at several code-length
/// ranges, runs, and copies of earlier stretches (some of them long).
fn fixedParseTestBytes(random: std.Random, out: []u8) void {
	const sizes = [_]usize{ 1, 2, 3, 4, 16, 256 };
	const bases = [_]u8{ 0, 100, 140, 250 };
	const size = sizes[random.uintLessThan(usize, sizes.len)];
	const base = bases[random.uintLessThan(usize, bases.len)];
	var i: usize = 0;
	while (i < out.len) {
		if (i >= 3 and random.uintLessThan(u8, 4) == 0) {
			const distance = 1 + random.uintLessThan(usize, i);
			const length = @min(out.len - i, 3 + random.uintLessThan(usize, if (random.boolean()) 12 else 300));
			for (0..length) |k| out[i + k] = out[i + k - distance];
			i += length;
		} else {
			out[i] = @truncate(@as(usize, base) +% random.uintLessThan(usize, size));
			i += 1;
		}
	}
}

/// The fewest fixed-code bits of any parse of `program`'s output: every
/// position, every distance into the window (history included), every length
/// from 3 to the match's own, by the RFC 1951 fixed code lengths.
fn bruteFixedBits(a: std.mem.Allocator, program: ir.Program) !i64 {
	const ll_bits = struct {
		fn of(sym: usize) i64 {
			return if (sym < 144) 8 else if (sym < 256) 9 else if (sym < 280) 7 else 8;
		}
	}.of;
	const bytes = program.bytes;
	const raw = program.raw();
	const best = try a.alloc(i64, raw.len + 1);
	@memset(best, std.math.maxInt(i64));
	best[0] = 0;
	for (0..raw.len) |i| {
		const here = best[i];
		best[i + 1] = @min(best[i + 1], here + ll_bits(raw[i]));
		const pos = program.history + i;
		for (1..@min(pos, common.WINDOW_SIZE) + 1) |distance| {
			var length: usize = 0;
			while (length < common.MAX_MATCH_LENGTH and i + length < raw.len and bytes[pos + length - distance] == bytes[pos + length]) length += 1;
			if (length < 3) continue;
			const dc = distCodeTable[distance];
			for (3..length + 1) |n| {
				const lc = lenCodeTable[n];
				best[i + n] = @min(best[i + n], here + ll_bits(lc.code) + lc.extra + 5 + dc.extra);
			}
		}
	}
	return 3 + ll_bits(common.EOB) + best[raw.len];
}

test "fixed-price parse costs the brute-force fixed-code shortest path" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var prng = std.Random.DefaultPrng.init(0xf1ced);
	const random = prng.random();
	var matched: usize = 0;
	// Up to 3000 decoded bytes the matcher keeps every prefix occurrence, so
	// its nearest longest source per distance symbol covers every (length,
	// distance symbol) a fixed-code parse can use: there, equality must hold.
	for (0..300) |trial| {
		const raw = try a.alloc(u8, 3 + random.uintLessThan(usize, 257));
		const history = try a.alloc(u8, if (trial % 3 == 0) 0 else random.uintLessThan(usize, 200));
		fixedParseTestBytes(random, history);
		fixedParseTestBytes(random, raw);
		const program = try ir.Program.init(a, raw, history);
		const tokens = try fixedPriceParse(a, try reparse.candidatesForProgram(a, program));
		program.check(fixedHuffBlock(tokens, true));
		try std.testing.expectEqual(try bruteFixedBits(a, program), fixedCost(tokens, false));
		for (tokens) |token| matched += @intFromBool(token == .match);
	}
	// Distances at the window's edge, through history only.
	for (0..4) |_| {
		const history = try a.alloc(u8, common.WINDOW_SIZE);
		random.bytes(history);
		const raw = try a.alloc(u8, 60);
		for (raw, 0..) |*b, i| b.* = history[i + 2 * random.uintLessThan(usize, 20)];
		const program = try ir.Program.init(a, raw, history);
		const tokens = try fixedPriceParse(a, try reparse.candidatesForProgram(a, program));
		program.check(fixedHuffBlock(tokens, true));
		try std.testing.expectEqual(try bruteFixedBits(a, program), fixedCost(tokens, false));
	}
	try std.testing.expect(matched > 500);
}

test "fixed-price parse inherits the matcher's prefix cap above 3000 bytes" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	// A two-letter string, 10,000 two-letter filler bytes, the string again.
	// Every three-byte prefix of the second copy has more than 1024 nearer
	// occurrences in the filler, which match about twenty bytes at most; the
	// first copy is older than all of them, so the graph omits it.
	var prng = std.Random.DefaultPrng.init(0xcab);
	const random = prng.random();
	const raw = try a.alloc(u8, 10400);
	for (raw) |*b| b.* = if (random.boolean()) 'a' else 'b';
	@memcpy(raw[10200..], raw[0..200]);
	const program = try ir.Program.init(a, raw, &.{});
	const tokens = try fixedPriceParse(a, try reparse.candidatesForProgram(a, program));
	// The graph's own parse of everything before the copy, then that copy.
	const head = try ir.Program.init(a, raw[0..10200], &.{});
	var direct: std.ArrayList(Token) = .empty;
	try direct.appendSlice(a, try fixedPriceParse(a, try reparse.candidatesForProgram(a, head)));
	try direct.append(a, .{ .match = .{ .length = 200, .distance = 10200 } });
	program.check(fixedHuffBlock(direct.items, true));
	try std.testing.expect(fixedCost(direct.items, false) + 100 < fixedCost(tokens, false));
}

/// A seeded test stream: an optional stored block of history, then the
/// block, stored, fixed or dynamic, of literals or of greedy longest nearest
/// matches as a fast encoder would choose (by `trial` modulo 5).
fn searchTestStream(a: std.mem.Allocator, random: std.Random, trial: usize) ![]u8 {
	const p: Polisher = .{};
	const history = try a.alloc(u8, if (trial % 2 == 0) 0 else 1 + random.uintLessThan(usize, 300));
	const raw = try a.alloc(u8, 3 + random.uintLessThan(usize, 300));
	fixedParseTestBytes(random, history);
	fixedParseTestBytes(random, raw);
	const literals = try litTokens(a, raw);
	const joined = try std.mem.concat(a, u8, &.{ history, raw });
	var greedy: std.ArrayList(Token) = .empty;
	var i: usize = 0;
	while (i < raw.len) {
		const pos = history.len + i;
		var best: Token = .{ .lit = raw[i] };
		var longest: usize = 2;
		for (1..@min(pos, common.WINDOW_SIZE) + 1) |distance| {
			var n: usize = 0;
			while (n < common.MAX_MATCH_LENGTH and i + n < raw.len and joined[pos + n - distance] == joined[pos + n]) n += 1;
			if (n > longest) {
				longest = n;
				best = .{ .match = .{ .length = @intCast(n), .distance = @intCast(distance) } };
			}
		}
		try greedy.append(a, best);
		i += if (best == .match) longest else 1;
	}
	const body: Block = switch (trial % 5) {
		0 => .{ .is_last = true, .body = .{ .stored = raw } },
		1 => fixedHuffBlock(literals, true),
		2 => try p.encoder().complete(a, literals, true, .{}),
		3 => fixedHuffBlock(greedy.items, true),
		else => try p.encoder().complete(a, greedy.items, true, .{}),
	};
	var blocks: std.ArrayList(Block) = .empty;
	if (history.len != 0) try blocks.append(a, .{ .is_last = false, .body = .{ .stored = history } });
	try blocks.append(a, body);
	var input: std.ArrayList(u8) = .empty;
	try deflasm.assembleDeflate(a, &input, blocks.items);
	return input.items;
}

/// A candidate the block search tries only after it has converged.
const LateStep = enum {
	fixed_parse,
	uniform_dist,
	fixed_as_dynamic,

	fn disable(step: LateStep, options: *Options) void {
		switch (step) {
			.fixed_parse => options.fixed_parse = false,
			.uniform_dist => options.uniform_dist = false,
			.fixed_as_dynamic => options.fixed_as_dynamic = false,
		}
	}

	fn records(step: LateStep, stats: ExploreStats) usize {
		return switch (step) {
			.fixed_parse => stats.fixed_parse_records,
			.uniform_dist => stats.uniform_dist_records,
			.fixed_as_dynamic => stats.fixed_as_dynamic_records,
		};
	}
};

const LateStepTally = struct {
	step: LateStep,
	/// Inputs on which each mode (default, extended, no reparsing) took it.
	taken: [3]usize = @splat(0),
	untaken: usize = 0,

	/// Optimize `input` with and without the step in each mode. Where it is
	/// not taken, the output and every counter must be the same. Where it
	/// is, the output must be a fixed point. It is also no longer than the
	/// other on every input here; that is not a law, since the two searches
	/// part at the step and the later steps see different records, but a
	/// step that ends larger than its absence is worth a look.
	fn compare(self: *LateStepTally, a: std.mem.Allocator, input: []const u8) !void {
		const modes = [_]Options{ .{}, .{ .search_budget = 4 }, .{ .reparse = false } };
		for (modes, 0..) |mode, m| {
			var stats: ExploreStats = .{};
			var stats_off: ExploreStats = .{};
			var with = mode;
			with.stats = &stats;
			var without = mode;
			self.step.disable(&without);
			without.stats = &stats_off;
			const on = try optimizeDeflateBytes(with, a, input);
			const off = try optimizeDeflateBytes(without, a, input);
			try std.testing.expect(inflateEql(input, on));
			if (self.step.records(stats) == 0) {
				try std.testing.expectEqualSlices(u8, off, on);
				try std.testing.expectEqualDeep(stats_off, stats);
				self.untaken += 1;
			} else {
				try std.testing.expect(on.len <= off.len);
				try std.testing.expectEqualSlices(u8, on, try optimizeDeflateBytes(mode, a, on));
				self.taken[m] += 1;
			}
		}
	}
};

test "a search that does not take the fixed-code parse is unchanged by it" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var tally: LateStepTally = .{ .step = .fixed_parse };
	// Targets on which the default search takes this parse, as stored blocks
	// and one as zlib level 9.
	const witnesses = [_][]const u8{ "0101c80100c800c8ffc8000101c800c8010000", "ffffff60ffffff5fffffff5effff",
		"e0f5f5f5f5e0f5f502e0e0f5e002e002f5", "6464db641717dbdb64176417171717db171717" };
	for (witnesses) |hex| {
		const raw = try std.fmt.hexToBytes(try a.alloc(u8, hex.len / 2), hex);
		try tally.compare(a, try blockBytes(a, .{ .is_last = true, .body = .{ .stored = raw } }));
	}
	const zlib9 = "63643cc1c87082e1c4ff130c8c8c409a91810100";
	try tally.compare(a, try std.fmt.hexToBytes(try a.alloc(u8, zlib9.len / 2), zlib9));
	try std.testing.expectEqual(witnesses.len + 1, tally.taken[0]);
	// Without reparsing there is no match graph to parse.
	try std.testing.expectEqual(@as(usize, 0), tally.taken[2]);

	var prng = std.Random.DefaultPrng.init(0xf1ed);
	const random = prng.random();
	for (0..60) |trial| {
		try tally.compare(a, try searchTestStream(a, random, trial));
	}
	try std.testing.expect(tally.untaken >= 150);
}

test "a search that does not take the uniform distance codes or the dynamic form of a fixed record is unchanged by them" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var uniform: LateStepTally = .{ .step = .uniform_dist };
	var dynamic: LateStepTally = .{ .step = .fixed_as_dynamic };
	for (uniform_dist_cases) |case| {
		const raw = try std.fmt.hexToBytes(try a.alloc(u8, case.hex.len / 2), case.hex);
		try uniform.compare(a, try blockBytes(a, .{ .is_last = true, .body = .{ .stored = raw } }));
	}
	for (uniform.taken) |n| try std.testing.expectEqual(uniform_dist_cases.len, n);
	for (fixed_as_dynamic_witnesses) |hex| {
		try dynamic.compare(a, try std.fmt.hexToBytes(try a.alloc(u8, hex.len / 2), hex));
	}
	for (dynamic.taken) |n| try std.testing.expectEqual(fixed_as_dynamic_witnesses.len, n);

	var prng = std.Random.DefaultPrng.init(0x0d15);
	const random = prng.random();
	for (0..40) |trial| {
		const input = try searchTestStream(a, random, trial);
		try uniform.compare(a, input);
		try dynamic.compare(a, input);
	}
	try std.testing.expect(uniform.untaken >= 60);
	try std.testing.expect(dynamic.untaken >= 60);
}

/// Two corpus blocks (SHA-256 0f3547635dbf197c… and 1caea08dc0e44910…; 506
/// and 600 bytes) that arrive and end as fixed blocks unless their tokens are
/// tried under polished dynamic codes: 622 to 592 bits and 629 to 613.
const fixed_as_dynamic_witnesses = [_][]const u8{
	"6360189c8049424282115358429085478c11ae020e7899993945c1e212c20208c0cfcacccc2e021297e06246039ce258853944300c610319c2846e251fc84a260c070ab1708b3161f50ed3e00a6100",
	"6360800226513060644007a21ccc40c0298a29c10a9260a58a041b48820d8b84301f1088604a409dcb844b028b3f7858808097b6fec029c1cf0e040254f1872037100891128854f4072748828bb03f00",
};

/// Each size is the proven minimum over every stream of complete codes, from
/// the exact solver deflmin, which is not among the exported sources.
const uniform_dist_cases = [_]struct { hex: []const u8, bits: usize }{
	// Four 2-bit distance codes beside four 2-bit literal/length codes:
	// HCLEN 16 and a two-symbol CL code. With [1, 1], 125.
	.{ .hex = "fdfefffffffdfefdfffffefdfd", .bits = 117 },
	// The same choice puts a dynamic block below the fixed one (143).
	.{ .hex = "af76afaf060676af06760606af767606", .bits = 139 },
	// The literal/length lengths that pay beside [2, 2, 2, 2] are found only
	// by polishing from it; polishing beside [1, 1] ends at 164.
	.{ .hex = "89c2c2c289c2c2434389c243c24389c2898989c243c2c243", .bits = 155 },
	// The fixed block (118) is the record until the polished dynamic block,
	// the shortest stream known to need one.
	.{ .hex = "fffffffefefffffdfdfdfeff", .bits = 115 },
};

test "a block without matches chooses its distance code with its literal/length code" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	for (uniform_dist_cases) |case| {
		const raw = try std.fmt.hexToBytes(try a.alloc(u8, case.hex.len / 2), case.hex);
		const input = try blockBytes(a, .{ .is_last = true, .body = .{ .stored = raw } });
		for ([_]Options{ .{}, .{ .reparse = false } }) |mode| {
			const out = try optimizeDeflateBytes(mode, a, input);
			try std.testing.expect(inflateEql(input, out));
			try std.testing.expectEqual(case.bits, try streamBits(a, out));
			// What we build is complete under the default floor.
			const blocks = try deflasm.parseDeflate(a, out);
			try std.testing.expectEqual(@as(usize, 1), blocks.len);
			var kraft: u32 = 0;
			for (blocks[0].body.huff.dist_lengths) |l| {
				if (l != 0) kraft += @as(u32, 1) << @intCast(15 - l);
			}
			try std.testing.expectEqual(@as(u32, 1 << 15), kraft);
		}
	}
}

/// Bits of a raw DEFLATE stream up to its end, before final byte padding.
fn streamBits(a: std.mem.Allocator, stream: []const u8) !usize {
	const blocks = try deflasm.parseDeflate(a, stream);
	var out: std.ArrayList(u8) = .empty;
	var writer = common.BitWriter.init(&out, a);
	for (blocks) |b| try deflasm.assembleBlock(&writer, b);
	return writer.totalBits();
}

test "multi-start keeps the first search and takes only strictly cheaper starts" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	var prng = std.Random.DefaultPrng.init(0x5747);
	const random = prng.random();
	var wins: [2]usize = @splat(0);
	var unchanged: usize = 0;
	var memo = try OptimizerMemo.init(std.testing.allocator, 64);
	defer memo.deinit();
	// Two 272-byte corpus blocks (SHA-256 071360ba… and 3c75cc41…): the
	// first ends smaller from all literals, the second from the fixed parse.
	const witnesses = [_][]const u8{
		"63609446010c0cd24c28409afe02a2fcac2802c252e2ccc802825252227cec080116612920104052c1c12d2625c1856c06a7a4140f8aa16c42bc206bd1bccf0800",
		"8dcdd10e80200805508ab26b1a16ffffb18db998d44bf7c5ed7011224f52d585866801248c0368ad47046077b07a00ad39b7008521e07962832472dac81bcff200bdeb2b7fe0f5875db944b6feacf4c90d",
	};
	for (0..witnesses.len + 100) |trial| {
		const input = if (trial < witnesses.len)
			try std.fmt.hexToBytes(try a.alloc(u8, witnesses[trial].len / 2), witnesses[trial])
		else try searchTestStream(a, random, trial);
		for ([_]Options{ .{}, .{ .search_budget = 4 } }) |mode| {
			var stats: ExploreStats = .{};
			var with = mode;
			with.multi_start = true;
			const off = try optimizeDeflateBytes(mode, a, input);
			with.stats = &stats;
			const on = try optimizeDeflateBytes(with, a, input);
			try std.testing.expect(inflateEql(input, on));
			if (stats.multi_start_literal + stats.multi_start_fixed == 0) {
				// The first search is the search without the option.
				try std.testing.expectEqualSlices(u8, off, on);
				unchanged += 1;
			} else try std.testing.expect(try streamBits(a, on) < try streamBits(a, off));
			with.stats = null;
			try std.testing.expectEqualSlices(u8, on, try optimizeDeflateBytes(with, a, on));
			// The searches may share a caller's memo, warm from earlier inputs:
			// it changes how fast, not what, they find.
			with.memo = &memo;
			try std.testing.expectEqualSlices(u8, on, try optimizeDeflateBytes(with, a, input));
			if (trial == 0) try std.testing.expectEqual(1, stats.multi_start_literal);
			if (trial == 1) try std.testing.expectEqual(1, stats.multi_start_fixed);
			wins[0] += stats.multi_start_literal;
			wins[1] += stats.multi_start_fixed;
		}
	}
	try std.testing.expect(wins[0] > 0 and wins[1] > 0 and unchanged > 100);
}
