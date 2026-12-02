"""Construct quadratic-length pinned faces and replay their full edge order exactly."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path


def construct(p, extra_frame=0):
    values = [2*p*i + i*i % p for i in range(p)]
    fibres = defaultdict(list)
    for i in range(1, p//2):
        for j in range(i+1, p-i):
            a, b, c = values[i], values[j], values[i+j]
            fibres[a+b-c].append((a, b, c))
    h, candidates = max(fibres.items(), key=lambda item: len(item[1]))
    # Include every Schur relation on positive offsets, including doubled inputs.
    pool = {x-h for x in values if x > h}
    neighbours = defaultdict(set)
    for x, y in combinations_with_replacement(sorted(pool), 2):
        if x+y in pool:
            relation = {x, y, x+y}
            for vertex in relation:
                neighbours[vertex].update(relation)
    blocked = set()
    triples = []
    for candidate in candidates:
        triple = tuple(x-h for x in candidate)
        if blocked.isdisjoint(triple):
            triples.append(tuple(2 + 8*x for x in triple))
            for x in triple:
                blocked.update(neighbours[x])

    minimum_power = 32*p*p + 16*p + 8
    depth = (minimum_power - 1).bit_length() + extra_frame
    frame = [2**i-1 for i in range(depth+1)]
    lengths = {b-a for a, b in combinations(frame, 2)}
    near_length = {d+t for d in lengths for t in (-1, 0, 1)}
    near_sum = {a+b+t for a, b in combinations_with_replacement(frame, 2)
                for t in (-1, 0, 1)}
    bad_single = {f+s*d+t for f in frame for d in lengths | {0}
                  for s in (-1, 1) for t in (-1, 0, 1)}
    points = sorted(x for triple in triples for x in triple)
    bad = set(points) & bad_single
    for x, y in combinations_with_replacement(points, 2):
        if (x != y and y-x in near_length) or x+y in near_sum:
            bad.update((x, y))
    keep = [triple for triple in triples if bad.isdisjoint(triple)]
    return dict(prime=p, fibre=h, fibre_size=len(candidates),
                induced_triples=len(triples), frame_depth=depth, triples=keep)


def exact_rank(rows):
    pivots = {}
    for row in rows:
        row = {i: Fraction(x) for i, x in row.items() if x}
        while row:
            i = min(row)
            a = row[i]
            if i not in pivots:
                pivots[i] = {j: x/a for j, x in row.items()}
                break
            for j, x in pivots[i].items():
                row[j] = row.get(j, 0) - a*x
                if not row[j]:
                    del row[j]
    return len(pivots)


def verify(depth, triples):
    # Reconstruct the chamber from physical coordinates alone.
    frame = [2**i-1 for i in range(depth+1)]
    moves = {f: () for f in frame}
    directions = 2*len(triples)
    for k, (x, y, z) in enumerate(triples):
        assert 3 < x < y < z < frame[-1] and z == x+y-2
        assert all(u not in moves for u in (x, y, z))
        moves.update({x: (2*k,), y: (2*k+1,), z: (2*k, 2*k+1)})
    marks = sorted(moves)
    edges = [(0, 0, 0)] + sorted((b-a, a, b) for a, b in combinations(marks, 2))
    tight_rows = []
    smallest_scaled_margin = None
    for (d, a, b), (e, c, f) in zip(edges, edges[1:]):
        row = Counter([f, a])
        row.subtract((c, b))
        coeff = Counter()
        for u, weight in row.items():
            for j in moves[u]:
                coeff[j] += weight
        # Exact minimum slack on [-1/8,1/8]^directions, multiplied by eight.
        margin = 8*(e-d-1) - sum(abs(v) for v in coeff.values())
        assert margin >= 0, (a, b, c, f, margin)
        smallest_scaled_margin = margin if smallest_scaled_margin is None else min(
            smallest_scaled_margin, margin)
        if e-d == 1:
            tight_rows.append({i: w for i, w in row.items() if i not in (0, marks[-1])})
    rank = exact_rank(tight_rows)
    assert len(marks)-2-rank == directions
    # Every frame recurrence and every bracket is present at unit separation.
    by_length = {d: (a, b) for d, a, b in edges}
    assert by_length[1] == (0, 1)
    for j in range(1, depth):
        d = frame[j]
        assert by_length[d] == (0, d) and by_length[d+1] == (d, frame[j+1])
    for x, y, z in triples:
        d = z-x
        assert [by_length[d+t] for t in (-1, 0, 1)] == [(3, y), (x, z), (1, y)]
    return dict(marks=len(marks), length=marks[-1], dimension=directions,
                positive_edges=len(edges)-1, tight_rows=len(tight_rows), rank=rank,
                minimum_scaled_cube_slack=smallest_scaled_margin)


def main():
    records = []
    for p, extra in ((127, 0), (251, 1), (509, 2), (1009, 0)):
        record = construct(p, extra)
        record.update(verify(record["frame_depth"], record["triples"]))
        records.append(record)
        print(p, record["marks"], record["length"], record["dimension"], record["positive_edges"])
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(records, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
