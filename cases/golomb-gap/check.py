"""Exact chamber certificates and exhaustive finite-denominator checks."""

from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import re

from grid import enumerate_grid


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(row, point):
    return sum(a * b for a, b in zip(row, point, strict=True))


def chamber_rows(marks):
    """Successive distance comparisons, in the seven unanchored mark coordinates."""
    pairs = sorted(combinations(range(8), 2), key=lambda p: marks[p[1]] - marks[p[0]])
    previous = [0] * 7
    rows = []
    for i, j in pairs:
        row = [int(k == j) - int(k == i) for k in range(1, 8)]
        rows.append(tuple(a - b for a, b in zip(row, previous)))
        previous = row
    return pairs, rows


def rank(rows):
    """Gaussian elimination using only integer row operations."""
    basis = {}
    for row in rows:
        row = list(row)
        for i in range(7):
            if not row[i]:
                continue
            if i not in basis:
                basis[i] = row
                break
            other = basis[i]
            row = [other[i] * a - row[i] * b for a, b in zip(row, other)]
            scale = gcd(*row)
            if scale > 1:
                row = [v // scale for v in row]
    return len(basis)


W40 = (0, 4, 6, 30, 44, 52, 63, 80)
W46 = (0, 8, 14, 43, 54, 70, 74, 92)


def check_witness(marks, weights, extra_row, lean_list):
    names = "0abcdefz"
    pairs, rows = chamber_rows(marks)
    expected = [names[j] if i == 0 else f"{names[j]}-{names[i]}" for i, j in pairs]
    source = Path(__file__).with_name("Proof.lean").read_text(encoding="utf-8")
    match = re.search(rf"def {lean_list}\b[^\n]*:=\s*\[([^\]]+)\]", source)
    require(match and [s.strip() for s in match[1].split(",")] == expected,
            "Lean distance order mismatch")
    require(min(dot(row, marks[1:]) for row in rows) >= 2, "invalid witness")
    require(any(x % 2 for x in marks), "expected fraction")
    require(all(w > 0 for w in weights.values()), "dual weights must be positive")
    dual = [sum(weight * rows[i][j] for i, weight in weights.items()) for j in range(7)]
    require(dual == [0] * 6 + [1], "wrong dual combination")
    require(2 * sum(weights.values()) == marks[-1], "dual length mismatch")
    contacts = [rows[i] for i in weights]
    if extra_row is not None:
        contacts.append(rows[extra_row])
    require(all(dot(row, marks[1:]) == 2 for row in contacts), "contact not tight")
    require(rank(contacts) == 7, "contact point not isolated")
    print(f"Exact chamber witness at length {marks[-1] // 2}, active rank 7.")


def classify_grid(q):
    counts, candidates = enumerate_grid(40, q)
    labels = Counter()
    unresolved = []
    for marks in candidates:
        _, rows = chamber_rows(marks)
        active = [row for row in rows if dot(row, marks[1:]) == q]
        if rank(active) < 7:
            labels["rank deficient"] += 1
            continue
        unresolved.append(marks)
    expected = set()
    if q % 2 == 0:
        witness = tuple(x * (q // 2) for x in W40)
        expected.update((witness, tuple(witness[-1] - x for x in reversed(witness))))
    require(set(unresolved) == expected, f"unresolved: {unresolved[:10]} ({len(unresolved)})")
    print(f"Grid 1/{q}, length <= 40, both orientations:", dict(counts))
    print("Fractional classification:", dict(labels), "certified optimal vertices:", len(unresolved))


if __name__ == "__main__":
    check_witness(W40, {0: 18, 1: 7, 3: 6, 9: 2, 11: 4, 15: 3}, 7, "distances")
    check_witness(W46, {1: 10, 2: 5, 5: 4, 6: 2, 10: 12, 11: 12, 14: 1}, None, "orderedDistances")
    for q in (2, 3, 4):
        classify_grid(q)
    from global_check import cover, replay
    count, orders = cover()
    print("Rounded candidates and distinct orders:", count, len(orders), flush=True)
    replay(orders)
