"""Classify entire optimal faces of chambers whose minimum length is exactly 40."""

import argparse
from collections import Counter
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import accumulate, combinations
import json
from math import lcm
from pathlib import Path

from check import rank
from cover import PAIRS
from global_check import CERTS, comparison_rows, face_vertices, verify_dual

HERE = Path(__file__).resolve().parent
SUPPLEMENT = HERE / "boundary-certificates.json.gz"


def boundary_orders():
    """Round to an integer ruler with fixed endpoints 0 and 80, keeping one orientation."""
    orders = set()
    representatives = 0

    def visit(prefix, distances):
        nonlocal representatives
        k = len(prefix)
        low = max(a + (k-i)*(k-i+1) for i, a in enumerate(prefix))
        high = 80 - (7-k)*(8-k)
        if k == 6:
            high = min(high, 79-prefix[1])
        for y in range(low, high+1):
            ds = sorted((*distances, *(y-a for a in prefix), 80-y))
            # Packing applies to the subset consisting of the prefix and the fixed endpoint.
            # Sorted ranks r<s require D_r>=2r and (D_s-2s)>=(D_r-2r)-1.
            largest = 0
            for r, value in enumerate(ds, 1):
                offset = value - 2*r
                if offset < 0 or offset < largest-1:
                    break
                largest = max(largest, offset)
            else:
                extended = prefix + (y,)
                if k < 6:
                    visit(extended, ds)
                else:
                    marks = (*extended, 80)
                    lengths = [marks[j]-marks[i] for i, j in PAIRS]
                    orders.add(bytes(sorted(range(28), key=lengths.__getitem__)))
                    representatives += 1

    visit((0,), (80,))
    return representatives, sorted(orders)


def read_archive(path):
    with gzip.open(path, "rt", encoding="ascii") as f:
        records = json.load(f)
    mapping = {bytes.fromhex(code): cert for code, cert in records}
    if len(mapping) != len(records):
        raise ValueError(f"Duplicate record in {path.name}")
    return mapping


def discover(orders):
    import numpy as np
    from scipy.optimize import linprog

    records = []
    for order in orders:
        rows = comparison_rows(order)
        result = linprog(np.ones(7), A_ub=-np.array(rows), b_ub=-np.ones(28),
                         bounds=(None, None), method="highs")
        if not result.success:
            raise ValueError(result.message)
        weights = [(i, Fraction(-a).limit_denominator(10000))
                   for i, a in enumerate(result.ineqlin.marginals) if a < -1e-8]
        den = lcm(*(v.denominator for _, v in weights))
        cert = [den, [[i, int(v*den)] for i, v in weights]]
        verify_dual(rows, cert)
        records.append((order.hex(), cert))
    tmp = SUPPLEMENT.with_suffix(".tmp")
    tmp.write_bytes(gzip.compress(json.dumps(records, separators=(",", ":")).encode("ascii"), mtime=0))
    tmp.replace(SUPPLEMENT)


def classify(orders, archive, supplement):
    faces, vertex_sets = Counter(), Counter()
    fractional_faces = []
    short = long = 0
    for order in orders:
        rows = comparison_rows(order)
        cert = archive[order] if order in archive else supplement[order]
        bound, support = verify_dual(rows, cert)
        if bound > 40:
            long += 1
            continue
        vertices = sorted(face_vertices(rows, support))
        if not vertices:
            raise ValueError("Unattained dual value")
        for point in vertices:
            if sum(point) != bound or any(sum(a*b for a,b in zip(row,point)) < 1 for row in rows):
                raise ValueError("Infeasible vertex or unexpected length")
        if bound < 40:
            short += 1
            continue
        base = vertices[0]
        directions = []
        for v in vertices[1:]:
            delta = [b-a for a,b in zip(base,v)]
            den = lcm(*(entry.denominator for entry in delta))
            directions.append([int(entry*den) for entry in delta])
        dimension = rank(directions)
        count_fractional = sum(any(v.denominator != 1 for v in point) for point in vertices)
        faces[dimension] += 1
        vertex_sets[(len(vertices), count_fractional)] += 1
        if count_fractional:
            marks = [[str(q) for q in accumulate(gaps, initial=Fraction(0))] for gaps in vertices]
            fractional_faces.append({"order":order.hex(), "vertices":marks})
    return {"candidates_with_lower_bound_above_40": long, "candidates_with_minimum_below_40": short,
            "chambers_at_40":sum(faces.values()), "dimensions":dict(sorted(faces.items())),
            "vertex_counts":[{"vertices": n, "fractional_vertices": f, "chambers": c}
                             for (n,f),c in sorted(vertex_sets.items())],
            "chambers_with_fractional_vertices":fractional_faces}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--discover", action="store_true", help="Generate missing LP certificates with SciPy")
    args = p.parse_args()
    count, orders = boundary_orders()
    archive = read_archive(CERTS)
    missing = sorted(set(orders)-archive.keys())
    print(f"Endpoint 80: {count} representatives, {len(orders)} orders, {len(missing)} new", flush=True)
    if args.discover:
        discover(missing)
    supplement = read_archive(SUPPLEMENT)
    if set(missing) != supplement.keys():
        raise ValueError("Supplement does not cover precisely the missing boundary records")
    result = {"representatives":count, "orders":len(orders), "supplementary_certificates":len(missing),
              "order_sha256":sha256(b"".join(orders)).hexdigest(), **classify(orders, archive, supplement)}
    payload = json.dumps(result, indent=2)+"\n"
    (HERE/"boundary-result.json").write_text(payload, encoding="utf-8")
    print(payload, flush=True)


if __name__ == "__main__":
    main()
