"""Independent ordered matching census. Python 3.10+, standard library only.
Run: python -B check_global.py NEW_OUTPUT_DIR
Replay a graph saved on failure: python -B check_global.py --replay FILE
All stored vertices are zero-based. Each graph retains its natural linear order.
"""
import argparse
import json
import math
import platform
from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import and_
from pathlib import Path


def matchings(vertices):
    if not vertices:
        yield ()
        return
    a, *rest = vertices
    for i, b in enumerate(rest):
        for tail in matchings(rest[:i] + rest[i + 1:]):
            yield ((a, b),) + tail


def classify(edges):
    # The inputs here have disjoint ends, oriented and sorted by their left ends.
    relations = []
    for (a, b), (c, d) in combinations(edges, 2):
        relations.append("separate" if b < c else "nest" if d < b else "cross")
    weak = "nest" not in relations
    # All five set partitions of three objects, written as block labels.
    partitions = ((0, 1, 2), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 0, 0))
    strong = any(all(rel == ("cross" if u == v else "separate")
                     for rel, (u, v) in zip(relations, combinations(groups, 2)))
                 for groups in partitions)
    return weak, strong, all(rel == "cross" for rel in relations)


TABLE = [
    ((0, 1), (2, 3), (4, 5)), ((0, 1), (2, 4), (3, 5)),
    ((0, 2), (1, 3), (4, 5)), ((0, 2), (1, 4), (3, 5)),
    ((0, 3), (1, 4), (2, 5)),
]
CLASSES = ("weak", "strong", "M5")


def shapes():
    rows = []
    for edges in matchings(range(6)):
        weak, strong, m5 = classify(edges)
        rank = TABLE.index(edges) + 1 if edges in TABLE else 0
        if (weak, strong, m5) != (rank > 0, rank in (1, 2, 3, 5), rank == 5):
            raise AssertionError((edges, rank))
        rows.append(dict(edges=edges, weak=weak, strong=strong, M5=m5, paper_pattern=rank or None))
    # Test the strict orders in Pattern.shape on all ordered tuples (ties included).
    spellings = [(0, 1, 2, 3, 4, 5), (0, 1, 2, 4, 3, 5), (0, 2, 1, 3, 4, 5),
                 (0, 2, 1, 4, 3, 5), (0, 2, 4, 1, 3, 5)]
    for point in product(range(6), repeat=6):
        e = tuple(zip(point[::2], point[1::2]))
        valid = (len(set(point)) == 6 and all(a < b for a, b in e)
                 and point[0] < point[2] < point[4])
        ref = classify(e) if valid else (False,) * 3
        hit = [all(point[a] < point[b] for a, b in zip(s, s[1:])) for s in spellings]
        if ref != (any(hit), any(hit[i] for i in (0, 1, 2, 4)), hit[4]):
            raise AssertionError(point)
    return rows


def pattern_families(n):
    families = {key: [] for key in CLASSES}
    for six in combinations(range(n), 6):
        for edges in matchings(six):
            for key, is_forbidden in zip(CLASSES, classify(edges)):
                if is_forbidden:
                    families[key].append(edges)
    return families


def bit_columns(m):
    # The k-th big integer has bit i set iff edge k belongs to core graph i.
    cols = []
    for k in range(m):
        width = 1 << k
        word = ((1 << width) - 1) << width
        span = 2 * width
        while span < 1 << m:
            word |= word << span
            span *= 2
        cols.append(word)
    return cols


def count_layers(weights):
    # layer[t] has one bit per core graph with weighted edge count exactly t.
    layers = [1]
    for k, weight in enumerate(weights):
        shift = 1 << k
        if weight:
            layers = [*layers, 0]
            for t in range(len(layers) - 1, 0, -1):
                layers[t] |= layers[t - 1] << shift
        else:
            layers = [word | (word << shift) for word in layers]
    return layers


def description(n, edges, key, metric, family=None):
    edges = set(tuple(e) for e in edges)
    if family is None:
        family = pattern_families(n)[key]
    witnesses = [w for w in family if all(e in edges for e in w)]
    count = len(edges) if metric == "total" else sum(b - a >= 3 for a, b in edges)
    bound = (4*n - 10 if key == "M5" else 2*n) if metric == "total" else 2*n - 7
    return dict(n=n, edges=sorted(edges), avoidance=key, metric=metric, count=count, bound=bound,
                forbidden_occurrences=len(witnesses), violates=not witnesses and count > bound)


def fail(out, n, edges, key, metric):
    case = description(n, edges, key, metric)
    (out / "counterexample_first.json").write_text(json.dumps(case, indent=2))
    if not case["violates"]:
        raise AssertionError("Internal checker disagreement; graph saved")
    # Edge deletion preserves avoidance. For long-count delete every short edge too.
    edges = [tuple(e) for e in case["edges"] if metric == "total" or e[1] - e[0] >= 3]
    minimal = description(n, edges[:case["bound"] + 1], key, metric)
    assert minimal["violates"]
    (out / "counterexample_min_edges.json").write_text(json.dumps(minimal, indent=2))
    raise AssertionError("Counterexample saved; replay with --replay")


def census(n, out):
    # Split each graph uniquely into a core on n-1 vertices and a star at n-1.
    core = list(combinations(range(n - 1), 2))
    star = [(v, n - 1) for v in range(n - 1)]
    patterns = pattern_families(n)
    bits = dict(zip(core, bit_columns(len(core))))
    all_cores = (1 << (1 << len(core))) - 1
    totals = count_layers([1] * len(core))
    longs = count_layers([int(b-a >= 3) for a, b in core])
    shorts = count_layers([int(b-a <= 2) for a, b in core])
    assert [x.bit_count() for x in totals] == [math.comb(len(core), k) for k in range(len(core)+1)]
    result = dict(n=n, all_graphs=1 << math.comb(n, 2), classes={})
    for key, family in patterns.items():
        forbidden_core = 0
        forbidden_with = [0] * len(star)
        for triple in family:
            old = [bits[e] for e in triple if e in bits]
            present = reduce(and_, old)
            if len(old) == 3:
                forbidden_core |= present
            else:
                edge, = [e for e in triple if e not in bits]
                forbidden_with[edge[0]] |= present
        hist = Counter()
        hist_long = Counter()
        eight_short = Counter()
        for s in range(1 << len(star)):
            extra = [e for k, e in enumerate(star) if (s >> k) & 1]
            bad = forbidden_core
            for a, _ in extra:
                bad |= forbidden_with[a]
            good = all_cores ^ bad
            need = 8 - sum(b-a <= 2 for a, b in extra)
            if key != "M5" and 0 <= need < len(shorts):
                eight = good & shorts[need]
                if eight:
                    for k, layer in enumerate(totals):
                        size = (eight & layer).bit_count()
                        if size:
                            eight_short[len(extra) + k] += size
            for metric, levels, offset, table, bound in [
                ("total", totals, len(extra), hist, 4*n-10 if key == "M5" else 2*n),
                ("long", longs, sum(b-a >= 3 for a, b in extra), hist_long, 2*n-7),
            ]:
                if metric == "long" and (n < 6 or key != "M5"):
                    continue
                for k, mask in enumerate(levels):
                    match = good & mask
                    if match:
                        count = offset + k
                        table[count] += match.bit_count()
                        if count > bound and (key == "M5" or n >= 6):
                            idx = (match & -match).bit_length() - 1
                            edges = extra + [e for j, e in enumerate(core) if idx >> j & 1]
                            fail(out, n, edges, key, metric)
        result["classes"][key] = dict(avoiding=sum(hist.values()), maximum=max(hist),
            attaining=hist[max(hist)], total_histogram=dict(sorted(hist.items())),
            long_histogram=dict(sorted(hist_long.items())))
        if key != "M5":
            result["classes"][key]["eight_short_histogram"] = dict(sorted(eight_short.items()))
        if hist_long:
            assert sum(hist.values()) == sum(hist_long.values())
    return result


def perturb(n, out):
    edges = list(combinations(range(n), 2))
    base = {e for e in edges if e[1] < 5 or e[0] < 2}
    families = pattern_families(n)
    assert len(base) == 2*n and not any(set(t) <= base for t in families["weak"])
    # All one-edge additions and every one-deletion/two-addition move at this witness.
    absent = sorted(set(edges) - base)
    positions = {e: 1 << i for i, e in enumerate(edges)}
    strong = [sum(positions[e] for e in t) for t in families["strong"]]
    baseline = sum(positions[e] for e in base)
    tested = 0
    for remove in [None, *sorted(base)]:
        size = 1 if remove is None else 2
        for additions in combinations(absent, size):
            g = (baseline ^ positions.get(remove, 0)) | sum(positions[e] for e in additions)
            tested += 1
            if not any((g & need) == need for need in strong):
                fail(out, n, [e for e in edges if positions[e] & g], "strong", "total")
    return dict(n=n, base_size=len(base), one_addition=len(absent),
                one_deletion_two_additions=tested-len(absent), distinct_graphs=tested,
                edges_in_every_candidate=2*n+1, containing_strong_pattern=tested)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path)
    parser.add_argument("--replay", type=Path)
    a = parser.parse_args()
    if a.replay:
        c = json.loads(a.replay.read_text())
        print(json.dumps(description(c["n"], c["edges"], c["avoidance"], c["metric"]), indent=2))
        return
    a.output.mkdir(parents=True, exist_ok=False)
    data = dict(python=platform.python_version(), zero_based=True, random_seed=None,
                shapes=shapes(), endpoint_tuples=6**6, census=[], perturbation=[])
    for n in range(5, 9):
        data["census"].append(census(n, a.output))
    for n in range(9, 13):
        data["perturbation"].append(perturb(n, a.output))
    (a.output / "results.json").write_text(json.dumps(data, indent=2) + "\n")
    print("All configured graph checks passed.")


if __name__ == "__main__":
    main()
