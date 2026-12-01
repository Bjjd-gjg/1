"""Exact LP-certificate replay and vertex enumeration on every short optimal face."""

import gzip
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from cover import PAIRS, cover

CERTS = Path(__file__).with_name("global-certificates.json.gz")


def comparison_rows(order):
    # Variables are consecutive gaps; total length is their sum.
    previous = (0,) * 7
    rows = []
    for pair in order:
        i, j = PAIRS[pair]
        interval = tuple(int(i <= k < j) for k in range(7))
        rows.append(tuple(a-b for a, b in zip(interval, previous)))
        previous = interval
    return rows


def affine_system(equations, n):
    """Return expressions x_j = constant + sum(coeff_i * free_i); None if inconsistent."""
    mat = [list(map(Q, row)) for row in equations]
    pivots = []
    for col in range(n):
        i = len(pivots)
        pivot = next((j for j in range(i, len(mat)) if mat[j][col]), None)
        if pivot is None:
            continue
        mat[i], mat[pivot] = mat[pivot], mat[i]
        mat[i] = [v / mat[i][col] for v in mat[i]]
        for j, row in enumerate(mat):
            if j != i and row[col]:
                factor = row[col]
                mat[j] = [a-factor*b for a, b in zip(row, mat[i])]
        pivots.append(col)
    if any(row[-1] for row in mat[len(pivots):]):
        return None
    free = [j for j in range(n) if j not in pivots]
    result = [[Q(0)] * (1+len(free)) for _ in range(n)]
    for j, row in zip(pivots, mat):
        result[j] = [row[-1]] + [-row[k] for k in free]
    for i, j in enumerate(free):
        result[j][1+i] = Q(1)
    return result


def face_vertices(rows, support):
    # Every positively weighted row is tight on the entire optimal face.
    affine = affine_system([(*rows[i], 1) for i in support], 7)
    if affine is None:
        raise ValueError("inconsistent dual support")
    dim = len(affine[0])-1
    cuts = {}
    for row in rows:
        constant, *normal = [sum(a*b for a, b in zip(row, col)) for col in zip(*affine)]
        if not any(normal):
            if constant < 1:
                raise ValueError("empty optimal face")
            continue
        scale = abs(next(v for v in normal if v))
        key = tuple(v/scale for v in normal)
        rhs = (1-constant)/scale
        cuts[key] = max(rhs, cuts.get(key, rhs))
    vertices = set()
    for basis in combinations(cuts, dim):
        solved = affine_system([(*v, cuts[v]) for v in basis], dim)
        if solved is None or any(len(a) != 1 for a in solved):
            continue
        point = tuple(a[0] for a in solved)
        if any(sum(a*b for a, b in zip(v, point)) < rhs for v, rhs in cuts.items()):
            continue
        vertices.add(tuple(c+sum(a*b for a, b in zip(v, point)) for c, *v in affine))
    return vertices


def verify_dual(rows, cert):
    den, entries = cert
    if type(den) is not int or den <= 0 or not entries:
        raise ValueError("invalid dual denominator or empty support")
    weights = dict(entries)
    if len(weights) != len(entries) or any(type(i) is not int or not 0 <= i < len(rows)
            or type(w) is not int or w <= 0 for i, w in entries):
        raise ValueError("invalid dual weight")
    if any(sum(w*rows[i][j] for i, w in entries) != den for j in range(7)):
        raise ValueError("weighted rows do not equal the length objective")
    return Q(sum(weights.values()), den), weights


def replay(orders):
    with gzip.open(CERTS, "rt", encoding="ascii") as stream:
        evidence = json.load(stream)
    if len(orders) != len(evidence):
        raise ValueError("coverage and certificate lengths differ")
    counts, sizes, lengths = Counter(), Counter(), Counter()
    smallest = None
    for order, record in zip(orders, evidence, strict=True):
        code, cert = record
        if bytes.fromhex(code) != order:
            raise ValueError("missing or disordered chamber certificate")
        rows = comparison_rows(order)
        bound, support = verify_dual(rows, cert)
        if bound >= 40:
            counts["lower bound >= 40"] += 1
            continue
        vertices = face_vertices(rows, support)
        if not vertices:
            raise ValueError("lower bound not attained")
        for v in vertices:
            if sum(v) != bound or any(sum(a*b for a,b in zip(row,v)) < 1 for row in rows):
                raise ValueError("invalid vertex reconstruction")
            if any(a.denominator != 1 for a in v):
                smallest = min((bound, v), smallest) if smallest else (bound, v)
        counts["short optimal faces"] += 1
        sizes[len(vertices)] += 1
        lengths[str(bound)] += 1
    print("Chambers:", counts, "vertices per short face:", sizes, "short lengths:", lengths)
    if smallest is not None:
        raise ValueError(f"shorter fractional optimal vertex (length, gaps): {smallest}")
    return counts, sizes, lengths


if __name__ == "__main__":
    count, orders = cover()
    print("Rounded candidates and distinct orders:", count, len(orders), flush=True)
    replay(orders)
