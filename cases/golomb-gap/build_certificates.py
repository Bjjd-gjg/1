"""Locate sparse dual certificates with SciPy; replay uses only exact arithmetic."""

import argparse
import gzip
import json
from fractions import Fraction
from math import lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

from global_check import CERTS, comparison_rows, cover, verify_dual
from check import rank


def spanning_weights(rows, solution, dual):
    if solution.fun >= 40-1e-8 or rank([rows[i] for i, _ in dual]) == 7:
        return dual
    # A unique optimum admits a dual strictly positive on all its tight rows.
    active = np.flatnonzero(np.abs(np.array(rows) @ solution.x-1) < 1e-8)
    basis = np.asarray(rows)[active]
    dim = len(active)
    augmented = linprog([0.]*dim+[-1.],
        A_ub=np.column_stack((-np.eye(dim), np.ones(dim))), b_ub=np.zeros(dim),
        A_eq=np.column_stack((basis.T, np.zeros(7))), b_eq=np.ones(7),
        bounds=(0, None), method="highs")
    if augmented.success and augmented.x[-1] > 1e-8:
        return [(int(i), Fraction(v).limit_denominator(10000))
                for i, v in zip(active, augmented.x[:-1])]
    return dual


def generate(orders):
    data = []
    for order in orders:
        rows = comparison_rows(order)
        solution = linprog(np.ones(7), A_ub=-np.array(rows), b_ub=-np.ones(28),
                           bounds=(None, None), method="highs")
        if not solution.success:
            raise ValueError(solution.message)
        dual = [(i, Fraction(-v).limit_denominator(10000))
                for i, v in enumerate(solution.ineqlin.marginals) if v < -1e-8]
        dual = spanning_weights(rows, solution, dual)
        den = lcm(*(v.denominator for _, v in dual))
        cert = (den, [(i, int(den*v)) for i, v in dual])
        verify_dual(rows, cert)
        data.append((order.hex(), cert))
    payload = json.dumps(data, separators=(",",":")).encode("ascii")
    tmp = CERTS.with_suffix(".tmp")
    tmp.write_bytes(gzip.compress(payload, mtime=0))
    tmp.replace(CERTS)
    print("Wrote certificates:", len(data), CERTS.stat().st_size)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--orders", type=Path, help="Optional discovery cache of 28-byte orders")
    args = parser.parse_args()
    if args.orders:
        blob = args.orders.read_bytes()
        orders = [blob[i:i+28] for i in range(0,len(blob),28)]
    else:
        _, orders = cover()
    generate(orders)
