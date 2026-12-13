"""Small explicit edge-set controls and a scalar check of the bit-parallel census."""
import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path


def classify(triple):
    if len({v for e in triple for v in e}) != 6:
        return False, False, False
    rel = [0 if b < c else 1 if b < d else 2
           for (a, b), (c, d) in combinations(sorted(triple), 2)]
    weak = 2 not in rel
    # With three edges, the only nontransitive crossing graph is the two-edge path.
    return weak, weak and rel.count(1) != 2, rel.count(1) == 3


def merge(graph, u):
    f = lambda v: v - int(v > u)
    return {(f(a), f(b)) for a, b in graph if f(a) != f(b)}


def split(graph, n, b):
    P, Q = range(1, b), range(b + 1, n)
    marker = n
    x = [(i, j) for i in P for j in Q if (i, j) in graph]
    children = []
    for arc, active in [(P, {i for i, _ in x}), (Q, {j for _, j in x})]:
        keep = {0, b, *arc}
        child = {e for e in graph if set(e) <= keep}
        child.update((v, marker) for v in {0, b, *active})
        children.append(len(child))
    return dict(crossing=len(x), children=children, gain=sum(children)-len(graph))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("census", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    source = json.loads(args.census.read_text())
    scalar = {}
    for n in (5, 6):
        pairs = list(combinations(range(n), 2))
        triples = [(sum(1 << pairs.index(e) for e in t), classify(t)) for t in combinations(pairs, 3)]
        tests = [[mask for mask, result in triples if result[i]] for i in range(3)]
        groups = {s: Counter() for s in ("weak", "strong", "M5")}
        for g in range(1 << len(pairs)):
            for key, codes in zip(groups, tests):
                if all(g & mask != mask for mask in codes):
                    groups[key][g.bit_count()] += 1
        official = next(x["classes"] for x in source["census"] if x["n"] == n)
        for key, hist in groups.items():
            assert dict(hist) == {int(k):v for k,v in official[key]["total_histogram"].items()}
        scalar[n] = {s:sum(h.values()) for s, h in groups.items()}
    outer = {(0, 1), (4, 5), (0, 3), (1, 4), (2, 5)}
    hits = [classify(t) for t in combinations(outer, 3)]
    assert sum(x[0] for x in hits) == sum(x[2] for x in hits) == 1
    empty = split({(0, 3)}, 6, 3)
    padded = split({(0, 3), (1, 5)}, 6, 3)
    assert (empty["gain"], padded["gain"]) == (5, 6)
    m4 = ((0, 2), (1, 4), (3, 5))
    assert classify(m4) == (True, False, False)
    assert not merge({(0, 1)}, 0)
    # Crossing of a matching is invariant when changing the starting point on the circle.
    rotations = 0
    for n in range(6, 10):
        for six in combinations(range(n), 6):
            for t in combinations(combinations(six, 2), 3):
                if len({k for e in t for k in e}) < 6:
                    continue
                expected = classify(t)[2]
                for start in range(n):
                    moved = [tuple(sorted(((a-start)%n,(b-start)%n))) for a,b in t]
                    assert classify(moved)[2] == expected
                    rotations += 1
    args.output.write_text(json.dumps(dict(full_scalar_census=scalar,
        outer_M5_only=sorted(outer), witness_l_p_q_r=[0,1,4,5], raw_cut=empty,
        padded_cut=padded, weak_only_M4=m4, cyclic_M5_checks=rotations), indent=2)+"\n")
    print("Scalar control histograms and boundary examples passed.")


if __name__ == "__main__":
    main()
