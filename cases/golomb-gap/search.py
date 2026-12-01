"""Find short strictly fractional chamber minima near integer eight-mark rulers.
Install scipy for the search. Exact validation and Lean are independent of scipy."""
from itertools import combinations
from math import inf
import numpy as np
from scipy.optimize import linprog


def integer_rulers(order, cap):
    def grow(marks, occupied):
        if len(marks) == order:
            if marks[1] < marks[-1] - marks[-2]:
                yield tuple(marks)
            return
        for x in range(marks[-1] + 1, cap - (order - len(marks) - 1) + 1):
            extra = sum(1 << (x - a) for a in marks)
            if not occupied & extra:
                yield from grow(marks + [x], occupied | extra)
    yield from grow([0], 0)


def solve(ordering, interval, objective):
    matrix = np.diff(interval[ordering], axis=0, prepend=np.zeros((1, len(objective))))
    opt = linprog(objective, A_ub=-matrix, b_ub=-np.ones(len(ordering)), bounds=(1,None))
    if not opt.success:
        return None
    marks = np.cumsum(np.r_[0., opt.x])
    if np.max(abs(marks - np.rint(marks))) < 1e-7:
        return None
    active = abs(matrix @ opt.x - 1.) < 1e-7
    if np.linalg.matrix_rank(matrix[active]) < len(objective):
        return None
    return marks


def main():
    rng = np.random.default_rng(20261130)
    n = 8
    pairs = list(combinations(range(n), 2))
    interval = np.array([[int(i <= k < j) for k in range(n - 1)] for i,j in pairs])
    objective = np.ones(n - 1)
    # Find distinct orders by perturbing gaps of near-optimal integer seeds.
    seen = set()
    best = inf
    seeds = list(integer_rulers(n, 37))
    print("seeds",len(seeds),flush=True)
    for iteration in range(10000):
        seed = seeds[iteration % len(seeds)]
        g = np.diff(seed) + rng.normal(0, (0.4, 0.9, 1.8)[iteration%3], n-1)
        ordering = tuple(np.argsort(interval @ np.maximum(g,.05)).tolist())
        if ordering in seen:
            continue
        seen.add(ordering)
        x = solve(list(ordering), interval, objective)
        if x is None:
            continue
        if x[-1] < best - 1e-7:
            best=x[-1]
            print(iteration,len(seen),x.tolist(),flush=True)
    print("orders",len(seen),flush=True)

if __name__=="__main__":
    main()
