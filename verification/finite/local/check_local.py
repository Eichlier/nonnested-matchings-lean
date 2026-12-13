"""Finite independent audit of PAPER_DRAFT §§4 and 5. Python 3.10+, NumPy 2+.

Run: python check_local.py --out rerun
Graph mask bit t is the t-th pair in combinations(range(n), 2), low bit first.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import platform
import sys

import numpy as np


def save(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, sort_keys=True, indent=2) + "\n",
                    encoding="utf-8")


def crossings_and_separations(matching):
    """Return geometric type, sorting edges by left endpoint; requires a matching."""
    types = []
    for (a, A), (b, B) in combinations(sorted(matching), 2):
        types.append("s" if A < b else "c" if A < B else "n")
    return {"sss": 1, "ssc": 2, "css": 3, "csc": 4, "ccc": 5}.get("".join(types))


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *tail = vertices
    for index, last in enumerate(tail):
        for rest in matchings(tail[:index] + tail[index + 1:]):
            yield ((first, last),) + rest


SHAPES = {crossings_and_separations(m): m for m in matchings(range(6))
          if crossings_and_separations(m) is not None}
assert set(SHAPES) == set(range(1, 6))


@lru_cache(None)
class Order:
    def __init__(self, n):
        self.n = n
        self.edges = list(combinations(range(n), 2))
        self.bits = {e: 1 << i for i, e in enumerate(self.edges)}
        self.sixes = list(combinations(range(n), 6))

    def encode(self, edges):
        return sum(self.bits[e] for e in set(edges))

    def decode(self, mask):
        return [e for e in self.edges if mask & self.bits[e]]

    def witness(self, six, typ):
        return self.encode((six[a], six[b]) for a, b in SHAPES[typ])

    def bit(self, a, b):
        return self.bits[tuple(sorted((a, b)))]


def contains(graphs, subset):
    return (graphs & subset) == subset


def occurs(graphs, order, types):
    answer = np.zeros(graphs.size, dtype=bool)
    for six, typ in product(order.sixes, types):
        answer |= contains(graphs, order.witness(six, typ))
    return answer


class Quotient:
    """Build adjacency by taking images of the original edges and discarding loops."""
    def __init__(self, src, target, vertex_map, mandatory=()):
        self.target = target
        self.fibers = [tuple(i for i, j in enumerate(vertex_map) if j == v)
                       for v in range(target.n)]
        self.mandatory = target.encode(mandatory)
        images = []
        for i, j in src.edges:
            a, b = vertex_map[i], vertex_map[j]
            images.append(0 if a == b else target.bit(a, b))
        self.tables = []
        for start in range(0, len(images), 8):
            block = images[start:start + 8]
            table = np.zeros(1 << len(block), dtype=np.uint32)
            for mask in range(1, len(table)):
                low = mask & -mask
                table[mask] = table[mask - low] | block[low.bit_length() - 1]
            self.tables.append((start, table))

    def apply(self, graphs):
        answer = np.full(graphs.size, self.mandatory, dtype=np.uint32)
        for start, table in self.tables:
            answer |= table[(graphs >> start) & (len(table) - 1)]
        return answer


def finish(condition, reason):
    if not condition:
        raise RuntimeError(reason)


class Failures:
    """Immediately save a reproducible witness; minimize by n, edge count, mask."""
    def __init__(self, out):
        self.out = out
        self.best = {}
        self.total = 0

    def check(self, where, bad, graphs, order, params=None):
        if not np.any(bad):
            return
        masks = graphs[bad]
        self.total += int(masks.size)
        counts = np.bitwise_count(masks)
        edges = int(counts.min())
        mask = int(masks[counts == edges].min())
        key = (order.n, edges, mask)
        if where not in self.best or key < self.best[where]:
            self.best[where] = key
            save(self.out / ("counterexample_" + where + ".json"), {
                "check": where, "n": order.n, "m": edges, "mask": mask,
                "edges": order.decode(mask), "parameters": params,
                "rerun": f"python check_local.py --case {order.n} {mask} --out replay",
            })


def count(arr):
    return int(np.count_nonzero(arr))


def record_hist(stat, prefix, numbers):
    for value, frequency in enumerate(np.bincount(numbers.astype(np.int64))):
        if frequency:
            stat[f"{prefix}_{value}"] += int(frequency)


def lift_occurrences(src, graphs, quotient, images, types, failures, params, stat, name):
    """Check each six-tuple in the image against actual preimages of that tuple."""
    for six, typ in product(quotient.target.sixes, types):
        child_witness = contains(images, quotient.target.witness(six, typ))
        lifted = np.zeros(graphs.size, dtype=bool)
        for reps in product(*(quotient.fibers[i] for i in six)):
            finish(tuple(sorted(reps)) == reps, "nonmonotone representatives")
            lifted |= contains(graphs, src.witness(reps, typ))
        failures.check(name + "_M" + str(typ), child_witness & ~lifted, graphs, src, params)
        stat["lifted_child_occurrences_M" + str(typ)] += count(child_witness)


class Cut:
    def __init__(self, src, b):
        n = src.n
        self.b = b
        self.P, self.Q = range(1, b), range(b + 1, n)
        self.cross = src.encode(product(self.P, self.Q))
        self.rows = [src.encode((i, j) for j in self.Q) for i in self.P]
        self.cols = [src.encode((i, j) for i in self.P) for j in self.Q]
        self.bad_pairs = [src.bit(i, j) | src.bit(k, l)
                          for i, k in combinations(self.P, 2)
                          for j, l in combinations(self.Q, 2)]
        self.A = src.encode(e for e in combinations([0, *self.P, b], 2) if e != (0, b))
        self.B = src.encode(e for e in combinations([0, b, *self.Q], 2) if e != (0, b))
        leftmap = [min(i, b + 1) for i in range(n)]
        rightmap = [0] + [1] * len(self.P) + list(range(2, len(self.Q) + 3))
        self.left = Quotient(src, Order(len(self.P) + 3), leftmap,
                             ((0, b + 1), (b, b + 1)))
        self.right = Quotient(src, Order(len(self.Q) + 3), rightmap, ((0, 1), (1, 2)))

    def inspect(self, src, graphs, free, stat, failures, padded):
        f = graphs | src.bit(1, src.n - 1) if padded else graphs
        params = {"b": self.b, "a": 0, "padded": padded}
        left, right = self.left.apply(f), self.right.apply(f)
        if padded:
            failures.check("padding_preservation", free & occurs(f, src, (5,)), graphs, src, params)
        x = np.bitwise_count(f & self.cross)
        rows = sum(((f & row) != 0).astype(np.int16) for row in self.rows)
        cols = sum(((f & col) != 0).astype(np.int16) for col in self.cols)
        valid = free & contains(f, src.bit(0, self.b))
        used = valid & (x != 0)
        stat["cut_present_M5_free"] += count(valid)
        stat["cross_layer_nonempty"] += count(used)
        stat["cross_layer_empty"] += count(valid & (x == 0))
        if padded:
            failures.check("padding_nonempty", valid & (x == 0), graphs, src, params)
        for diag in self.bad_pairs:
            failures.check("incidence_antichain", valid & contains(f, diag), graphs, src, params)
        failures.check("cut_rank", used & (x + 1 > rows + cols), graphs, src, params)
        le, re, fe = (np.bitwise_count(z).astype(np.int16) for z in (left, right, f))
        A, B = (np.bitwise_count(f & side).astype(np.int16) for side in (self.A, self.B))
        identity = ((fe == 1 + A + B + x) & (le == 1 + A + rows + 2) &
                    (re == 1 + B + cols + 2) & (le + re - fe == 5 + rows + cols - x))
        cut_present = contains(f, src.bit(0, self.b))
        failures.check("two_child_identity", cut_present & ~identity, graphs, src, params)
        stat["identity_present_cut_including_M5"] += count(cut_present)
        failures.check("two_child_gain", used & (le + re - fe < 6), graphs, src, params)
        record_hist(stat, "gain_nonempty_M5free", (le + re - fe)[used])
        for side, child, quotient in (("P", left, self.left), ("Q", right, self.right)):
            # Unconditional raw-graph lift also exercises children with M5 present.
            if not padded:
                lift_occurrences(src, f, quotient, child, (5,), failures, params, stat, "cut_lift_" + side)
            failures.check("child_free_" + side, valid & occurs(child, quotient.target, (5,)),
                           graphs, src, params)
        finish(5 <= self.left.target.n < src.n and 5 <= self.right.target.n < src.n
               and self.left.target.n + self.right.target.n == src.n + 4, "child orders")


class Audit:
    def __init__(self, n):
        self.src = src = Order(n)
        self.merges = [Quotient(src, Order(n - 1), [i - int(i > u) for i in range(n)])
                       for u in range(n - 1)]
        self.witnesses = [(l, p, q, r) for l, p, q, r in combinations(range(n), 4)
                          if p + 2 < q]
        self.cuts = [Cut(src, b) for b in range(3, n - 2)]
        self.stat = {name: Counter() for name in (
            "graphs", "merges", "exterior", "eight_short", "no_deep", "raw_cut", "padded_cut")}

    def batch(self, graphs, failures):
        src, n, st = self.src, self.src.n, self.stat
        rawcount = np.bitwise_count(graphs)
        forbidden123 = occurs(graphs, src, (1, 2, 3))
        m5 = occurs(graphs, src, (5,))
        used = ~forbidden123 & ~m5
        short = src.encode((a, b) for a, b in src.edges if b - a <= 2)
        eight = used & (np.bitwise_count(graphs & short) == 8)
        certified = np.zeros(graphs.size, dtype=bool)
        st["graphs"]["graphs"] += graphs.size
        st["graphs"]["M123free"] += count(~forbidden123)
        st["graphs"]["M5free"] += count(~m5)
        for u, quotient in enumerate(self.merges):
            v = u + 1
            merged = quotient.apply(graphs)
            common = [contains(graphs, src.bit(u, x) | src.bit(v, x))
                      for x in range(n) if x not in (u, v)]
            shared = sum((a.astype(np.int16) for a in common),
                         start=np.zeros(graphs.size, dtype=np.int16))
            internal = contains(graphs, src.bit(u, v))
            loss = rawcount.astype(np.int16) - np.bitwise_count(merged)
            failures.check("merge_count", loss != shared + internal, graphs, src, {"u": u})
            st["merges"]["graph_pair"] += graphs.size
            st["merges"]["internal_edge"] += count(internal)
            st["merges"]["multiple_common"] += count(shared >= 2)
            lift_occurrences(src, graphs, quotient, merged, (1, 2, 3, 4, 5), failures,
                             {"u": u}, st["merges"], "merge_lift")
            if u == 0 and self.cuts:
                nodeep = ~contains_any(graphs, [src.bit(0, cut.b) for cut in self.cuts])
                failures.check("no_deep_merge", nodeep & (loss > 4), graphs, src, {"u": u})
                failures.check("no_deep_free", nodeep & ~m5 & occurs(merged, Order(n - 1), (5,)),
                               graphs, src, {"u": u})
                st["no_deep"]["without_root_cut"] += count(nodeep)
                st["no_deep"]["M5free_without_root_cut"] += count(nodeep & ~m5)
                st["no_deep"]["cost_four_M5free"] += count(nodeep & ~m5 & (loss == 4))
            for l, p, q, r in self.witnesses:
                if p + 1 != u:
                    continue
                good = (~forbidden123 & contains(graphs, src.bit(l, p) | src.bit(q, r)))
                middle = src.encode(combinations(range(p + 1, q), 2))
                # Count bool arrays as integers even when several vertices qualify.
                left = sum(a.astype(np.int16) for a in common[:p + 1])
                right = sum(a.astype(np.int16) for a in common[q - 2:])
                failures.check("exterior", good & (((graphs & middle) != 0) | internal |
                               (left > 1) | (right > 1) | (shared > 2) | (loss > 2)),
                               graphs, src, {"l": l, "p": p, "q": q, "r": r})
                st["exterior"]["graph_witness"] += count(good)
                st["exterior"]["M5_present"] += count(good & m5)
                st["exterior"]["q_equals_p_plus_3"] += count(good & (q == p + 3))
                st["exterior"]["common_includes_p"] += count(good & contains(graphs, src.bit(u, p) | src.bit(v, p)))
                st["exterior"]["common_includes_q"] += count(good & contains(graphs, src.bit(u, q) | src.bit(v, q)))
                record_hist(st["exterior"], "common", shared[good])
                if l == p - 1 and r == q + 1:
                    runs = contains(graphs, src.bit(p, p + 1) | src.bit(q - 1, q))
                    certified |= good & runs & ~internal & (loss <= 2)
        failures.check("eight_short_step", eight & ~certified, graphs, src)
        st["eight_short"]["strong_free_S8"] += count(eight)
        for cut in self.cuts:
            cut.inspect(src, graphs, ~m5, st["raw_cut"], failures, padded=False)
            cut.inspect(src, graphs, ~m5, st["padded_cut"], failures, padded=True)


def contains_any(graphs, masks):
    result = np.zeros(graphs.size, dtype=bool)
    for mask in masks:
        result |= contains(graphs, mask)
    return result


def grid_checks(out, limit):
    """A separate test using only the crossing-incidence matrix of a cut."""
    records = []
    for p, q in product(range(1, limit + 1), repeat=2):
        cells = list(product(range(p), range(q)))
        total = 1 << (p * q)
        graphs = np.arange(total, dtype=np.uint32)
        inc = [((1 << i) | (1 << j)) for i, a in enumerate(cells)
               for j, b in enumerate(cells) if a[0] < b[0] and a[1] < b[1]]
        anti = ~contains_any(graphs, inc)
        rows = sum(((graphs & sum(1 << i for i, c in enumerate(cells) if c[0] == r)) != 0
                    ).astype(np.int16) for r in range(p))
        cols = sum(((graphs & sum(1 << i for i, c in enumerate(cells) if c[1] == s)) != 0
                    ).astype(np.int16) for s in range(q))
        x = np.bitwise_count(graphs)
        active = anti & (x != 0)
        bad = active & (x + 1 > rows + cols)
        if np.any(bad):
            cand = graphs[bad]
            mask = int(cand[np.bitwise_count(cand) == np.bitwise_count(cand).min()].min())
            save(out / f"counterexample_grid_{p}_{q}.json", {
                "p": p, "q": q, "mask": mask, "cells": [c for i, c in enumerate(cells) if mask >> i & 1],
                "rerun": f"python check_local.py --grid-only --grid-limit {limit} --out replay"})
        records.append({"p": p, "q": q, "all": total, "nonempty_antichain": count(active),
                        "equality": count(active & (x + 1 == rows + cols)), "failures": count(bad)})
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("rerun"))
    parser.add_argument("--max-n", type=int, choices=range(2, 8), default=7)
    parser.add_argument("--chunk", type=int, default=32768)
    parser.add_argument("--grid-limit", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--grid-only", action="store_true")
    parser.add_argument("--case", type=int, nargs=2, metavar=("N", "MASK"))
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    failures = Failures(args.out)
    data = {"python": platform.python_version(), "numpy": np.__version__, "platform": platform.platform(),
            "program_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "graph_max_n": args.max_n, "grid_limit": args.grid_limit, "chunk": args.chunk,
            "indexing": "0-based; pair bits lexicographic, low bit first", "case": args.case,
            "mode": "grid-only" if args.grid_only else ("one graph" if args.case else "full"),
            "patterns": SHAPES, "orders": {}}
    if not args.grid_only:
        for n in ([args.case[0]] if args.case else range(2, args.max_n + 1)):
            finish(2 <= n <= 7 and args.chunk > 0, "graph/order parameters")
            audit = Audit(n)
            total = 1 << len(audit.src.edges)
            if args.case:
                finish(0 <= args.case[1] < total, "graph mask out of bounds")
                audit.batch(np.array([args.case[1]], dtype=np.uint32), failures)
            else:
                for start in range(0, total, args.chunk):
                    audit.batch(np.arange(start, min(total, start + args.chunk),
                                          dtype=np.uint32), failures)
                finish(audit.stat["graphs"]["graphs"] == total, "graph coverage")
            data["orders"][n] = audit.stat
            print("checked", n, "graphs", audit.stat["graphs"]["graphs"], flush=True)
    data["grids"] = [] if args.case else grid_checks(args.out, args.grid_limit)
    data["total_failures"] = failures.total + sum(r["failures"] for r in data["grids"])
    save(args.out / "result.json", data)
    return bool(data["total_failures"])


if __name__ == "__main__":
    sys.exit(main())
