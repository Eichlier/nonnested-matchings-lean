"""Independent sparse edge-set checks. Python 3.10+, standard library only.

python check_boundary.py --out rerun_boundary
"""
import argparse
from collections import Counter
from functools import lru_cache
import hashlib
from itertools import combinations
import json
from pathlib import Path
import platform
import sys


# Number each endpoint 0..5 in its order in the chosen three-edge matching.
SHAPES = (
    ((0, 1), (2, 3), (4, 5)), ((0, 1), (2, 4), (3, 5)),
    ((0, 2), (1, 3), (4, 5)), ((0, 2), (1, 4), (3, 5)),
    ((0, 3), (1, 4), (2, 5)),
)
FORBID123, STRONG, WEAK = {1, 2, 3}, {1, 2, 3, 5}, {1, 2, 3, 4, 5}


def shape(triple):
    verts = sorted({x for edge in triple for x in edge})
    if len(verts) != 6:
        return 0
    rank = {x: i for i, x in enumerate(verts)}
    ranked = tuple(sorted((rank[x], rank[y]) for x, y in triple))
    return SHAPES.index(ranked) + 1 if ranked in SHAPES else 0


def avoids(edges, types):
    return all(shape(triple) not in types for triple in combinations(edges, 3))


def save(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="utf-8")


@lru_cache(None)
def bit_table(n):
    return {edge: 1 << i for i, edge in enumerate(combinations(range(n), 2))}


def mask_of(n, edges):
    bits = bit_table(n)
    return sum(bits[e] for e in edges)


def pair(u, v):
    return min(u, v), max(u, v)


def fold(edges, u):
    def image(x):
        return x if x <= u else x - 1
    return {(image(x), image(y)) for x, y in edges if image(x) != image(y)}


def eight_ok(n, edges):
    """Check the two runs, the selected quotient loss, and both classes."""
    starts = [i for i in range(n - 1) if (i, i + 1) in edges]
    if len(starts) != 4:
        return False, None
    a, b, c, d = starts
    if b != a + 1 or d != c + 1 or c < a + 3:
        return False, None
    u = b + 1
    merged = fold(edges, u)
    loss = len(edges) - len(merged)
    ok = ((u, u + 1) not in edges and loss <= 2 and avoids(merged, STRONG) and
          (not avoids(edges, WEAK) or avoids(merged, WEAK)))
    return ok, loss


def witnesses(n):
    return ((l, p, q, r) for l, p, q, r in combinations(range(n), 4) if p + 2 < q)


def witness_ok(edges, pars):
    _, p, q, _ = pars
    u, v = p + 1, p + 2
    nus = {x if y == u else y for x, y in edges if x == u or y == u}
    nvs = {x if y == v else y for x, y in edges if x == v or y == v}
    common = nus & nvs
    return (not any(p < x < y < q for x, y in edges)
            and len(common) <= 2
            and len([x for x in common if x <= p]) <= 1
            and len([x for x in common if x >= q]) <= 1)


def candidate_cores(n, pars):
    l, p, q, r = pars
    anchors = {(l, p), (q, r)}
    u, v = p + 1, p + 2
    for edge in combinations(range(p + 1, q), 2):
        yield "interior_edge", anchors | {edge}
    for side, vertices in [("two_left", range(p + 1)), ("two_right", range(q, n)),
                           ("three_common", [x for x in range(n) if x not in (u, v)])]:
        for neighbors in combinations(vertices, 3 if side == "three_common" else 2):
            yield side, anchors | {pair(x, y) for x in neighbors for y in (u, v)}


class Report:
    def __init__(self, out):
        self.out = out
        self.best = {}
        self.count = 0

    def fail(self, name, n, edges, params=None):
        self.count += 1
        mask = mask_of(n, edges)
        key = (n, len(edges), mask)
        if name not in self.best or key < self.best[name]:
            self.best[name] = key
            save(self.out / ("counterexample_" + name + ".json"), {
                "n": n, "m": len(edges), "mask": mask, "edges": sorted(edges),
                "params": params, "check": name,
                "rerun": f"python check_boundary.py --case {n} {mask} --out replay_boundary",
            })


def core_test(n, report):
    st = Counter()
    for pars in witnesses(n):
        for name, edges in candidate_cores(n, pars):
            st["attempted_" + name] += 1
            if witness_ok(edges, pars):
                raise AssertionError("candidate construction does not violate the proposed conclusion")
            if avoids(edges, FORBID123):
                report.fail("lemma41_core", n, edges, pars)
                st["satisfies_hypotheses"] += 1
    return st


def full_long_extensions_at_eight(base, long, report):
    """All 2^15 long-edge choices for each unpruned eight-short-edge skeleton."""
    n = 8
    pattern_masks = [(typ, mask_of(n, {(six[a], six[b]) for a, b in template}))
                     for six in combinations(range(n), 6)
                     for typ, template in enumerate(SHAPES, 1)]
    strong_masks = [mask for typ, mask in pattern_masks if typ in STRONG]
    m4_masks = [mask for typ, mask in pattern_masks if typ == 4]
    st = Counter()
    bits = bit_table(n)
    base_mask = mask_of(n, base)
    long_masks = [0] * (1 << len(long))
    for subset in range(len(long_masks)):
        if subset:
            low = subset & -subset
            long_masks[subset] = long_masks[subset ^ low] | bits[long[low.bit_length() - 1]]
        graph = base_mask | long_masks[subset]
        st["tested_extensions"] += 1
        if any(graph & f == f for f in strong_masks):
            continue
        weak = not any(graph & f == f for f in m4_masks)
        edges = {edge for edge, bit in bits.items() if graph & bit}
        ok, loss = eight_ok(n, edges)
        if not ok:
            report.fail("eight_short_branch", n, edges)
        if len(edges) > 2 * n:
            report.fail("eight_short_bound", n, edges)
        for mode in (("strong", "weak") if weak else ("strong",)):
            st[mode + "_accepted"] += 1
            st[f"{mode}_size_{len(edges)}"] += 1
            st[f"{mode}_merge_loss_{loss}"] += 1
            if len(edges) == 2 * n:
                st[mode + "_attains_2n"] += 1
    return st


def short_test(n, report):
    st = Counter()
    short = [e for e in bit_table(n) if e[1] - e[0] <= 2]
    long = [e for e in bit_table(n) if e[1] - e[0] >= 3]
    densebits = {e: 1 << i for i, e in enumerate(short)}
    shortpatterns = []
    for triple in combinations(short, 3):
        if shape(triple) in STRONG:
            shortpatterns.append(sum(densebits[e] for e in triple))
    first = None
    extensions = Counter()
    for base in combinations(short, 8):
        st["eight_short_subsets"] += 1
        mask = sum(densebits[e] for e in base)
        if any(mask & forbidden == forbidden for forbidden in shortpatterns):
            continue
        if n == 8:
            extensions.update(full_long_extensions_at_eight(set(base), long, report))
        for extra in [None, *long]:
            edges = set(base)
            if extra:
                edges.add(extra)
            st["candidates_after_short_filter"] += 1
            if not avoids(edges, STRONG):
                continue
            st["strong_free_zero_long" if extra is None else "strong_free_one_long"] += 1
            if avoids(edges, WEAK):
                st["weak_free"] += 1
            ok, loss = eight_ok(n, edges)
            if not ok:
                report.fail("eight_short_branch", n, edges)
            else:
                st["loss_" + str(loss)] += 1
                if first is None and extra is None:
                    first = sorted(edges)
    rec = {"counts": st, "first_strong_free_eight_short": first}
    if n == 8:
        rec["complete_long_extensions_of_unpruned_skeletons"] = extensions
        rec["raw_candidate_graphs_S8_before_pruning"] = st["eight_short_subsets"] * 2 ** len(long)
    return rec


def check_one(n, mask, report):
    edges = {e for e, b in bit_table(n).items() if mask & b}
    if len([1 for a, b in edges if b - a <= 2]) == 8 and avoids(edges, STRONG):
        if len(edges) > 2 * n:
            report.fail("eight_short_bound", n, edges)
        if not eight_ok(n, edges)[0]:
            report.fail("eight_short_branch", n, edges)
    if avoids(edges, FORBID123):
        for pars in witnesses(n):
            l, p, q, r = pars
            if {(l, p), (q, r)} <= edges and not witness_ok(edges, pars):
                report.fail("lemma41_core", n, edges, pars)
    return {"n": n, "mask": mask, "edges": sorted(edges)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("rerun_boundary"))
    parser.add_argument("--core-max", type=int, default=10, choices=range(8, 11))
    parser.add_argument("--short-max", type=int, default=12, choices=range(8, 13))
    parser.add_argument("--case", type=int, nargs=2, metavar=("N", "MASK"))
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    report = Report(args.out)
    data = {"python": platform.python_version(), "platform": platform.platform(),
            "program_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "core_orders": {}, "short_orders": {}, "case": None}
    if args.case:
        n, mask = args.case
        if not (2 <= n <= 12 and 0 <= mask < (1 << (n * (n - 1) // 2))):
            raise ValueError("case outside search bounds")
        data["case"] = check_one(n, mask, report)
    else:
        for n in range(8, args.core_max + 1):
            data["core_orders"][n] = core_test(n, report)
        for n in range(8, args.short_max + 1):
            data["short_orders"][n] = short_test(n, report)
            print("checked short-edge sets at n =", n, flush=True)
    data["total_failures"] = report.count
    save(args.out / "boundary_result.json", data)
    return bool(report.count)


if __name__ == "__main__":
    sys.exit(main())
