"""Replay the finite collision reduction, midpoint rigidity and the free triple faces."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

from pinned_triples import construct, exact_rank

HERE = Path(__file__).resolve().parent


def frame(t):
    assert t >= 4 and t % 2 == 0
    b = 3*t+40
    c = b*2**t
    numerators = [c+3*i-(-1)**i*b*2**(t-i) for i in range(t+1)]
    numerators += [c-4, 2*c+1]
    assert all(x % 9 == 0 for x in numerators)
    xs = [x//9 for x in numerators]
    chain, middle, length = xs[:-2], xs[-2], xs[-1]
    assert chain[0] == 0 and 2*middle == length-1 and 2*chain[1] == middle+length+1
    assert all(2*z == a+b+1 and min(a, b) < z < max(a, b)
               for a, b, z in zip(chain, chain[1:], chain[2:]))
    assert middle-chain[-1] == 4 and min(chain[1:])*4 > length
    return sorted(xs+[2, 3])


def finite_check():
    pairs = 0
    for t in range(4, 209, 2):
        marks = frame(t)
        sums = [a+b for a, b in combinations_with_replacement(marks, 2)]
        assert len(sums) == len(set(sums))
        distances = sorted(b-a for a, b in combinations(marks, 2))
        assert distances[0] >= 1 and all(b>a for a, b in zip(distances, distances[1:]))
        pairs += len(sums)
    return pairs


def face(p):
    # An already-thinned subset of the previous induced triples is sufficient.
    old = construct(p)["triples"]
    candidates = [tuple(x-1 for x in triple) for triple in old]
    t = 4
    while frame(t)[-1] < 512*p*p:
        t += 2
    fixed = frame(t)
    length = fixed[-1]
    points = sorted(x for triple in candidates for x in triple)
    assert max(points)*16 < length
    fe = {b-a for a, b in combinations(fixed, 2)}
    near = {d+t for d in fe for t in (-1, 0, 1)}
    near_sum = {a+b+t for a, b in combinations_with_replacement(fixed, 2) for t in (-1, 0, 1)}
    forbidden = {f+s*d+t for f in fixed for d in fe | {0} for s in (-1, 1) for t in (-1, 0, 1)}
    bad = set(points) & forbidden
    for x, y in combinations_with_replacement(points, 2):
        if (x != y and y-x in near) or x+y in near_sum:
            bad.update((x, y))
    triples = [g for g in candidates if bad.isdisjoint(g)]
    assert triples
    moves = {x: () for x in fixed}
    for k, (x, y, z) in enumerate(triples):
        assert z == x+y-1 and all(v not in moves for v in (x, y, z))
        moves.update({x: (2*k,), y: (2*k+1,), z: (2*k, 2*k+1)})
    marks = sorted(moves)
    edges = [(0, 0, 0)] + sorted((b-a, a, b) for a, b in combinations(marks, 2))
    tight = []
    for (d, a, b), (e, c, f) in zip(edges, edges[1:]):
        row = Counter([f, a])
        row.subtract([b, c])
        sensitivity = Counter()
        for j, weight in row.items():
            for i in moves[j]:
                sensitivity[i] += weight
        assert 8*(e-d-1) >= sum(map(abs, sensitivity.values()))
        if e == d+1:
            tight.append({j: x for j, x in row.items() if j not in (0, length)})
    rank = exact_rank(tight)
    dimension = len(marks)-2-rank
    assert dimension == 2*len(triples)
    return dict(prime=p, depth=t, length=length, marks=len(marks), dimension=dimension,
                edges=len(edges)-1, tight_rank=rank, triples=triples)


if __name__ == "__main__":
    count = finite_check()
    examples = [face(p) for p in (127, 251, 509, 1009)]
    data = dict(finite_even_depths=103, maximum_depth=208, unordered_sums_with_repetition=count,
                examples=examples)
    (HERE/"pinned_second_order.json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
    print(count, [(w["marks"], w["dimension"], w["length"], w["edges"]) for w in examples])
