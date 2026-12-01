"""Exhaust rulers on a 1/q grid and flag points with enough tight inequalities."""
import argparse
from collections import Counter
from itertools import combinations

# A segment with s marks has s(s-1)/2 positive, unit-separated distances.
def segment_bound(s):
    return s * (s - 1) // 2


def enumerate_grid(cap, q):
    if q < 1 or cap < 0:
        raise ValueError("The denominator must be positive and the cap nonnegative")
    bound = q * cap
    counts = Counter()
    candidates = []
    pairs = list(combinations(range(8), 2))

    def visit(marks, forbidden):
        k = len(marks)
        if k == 8:
            counts["valid"] += 1
            if not any(x % q for x in marks):
                return
            counts["fractional"] += 1
            distances = sorted(marks[j] - marks[i] for i, j in pairs)
            tight = sum(b - a == q for a, b in zip([0] + distances, distances))
            if tight < 7:
                return
            counts["seven_tight"] += 1
            candidates.append(tuple(marks))
            return
        # Both the segment ending at the new mark and its suffix inherit separation.
        upper = bound - q * segment_bound(8-k)
        lower = max(a + q * segment_bound(k-i+1) for i, a in enumerate(marks))
        if upper < lower:
            return
        choices = ((1 << (upper + 1)) - 1) ^ ((1 << lower) - 1)
        for a in marks:
            choices &= ~(forbidden << a)
        while choices:
            bit = choices & -choices
            choices ^= bit
            x = bit.bit_length() - 1
            extra = sum(1 << (x - a) for a in marks)
            # New distances differ by prior mark separations of at least q.
            enlarged = forbidden | extra
            for delta in range(1, q):
                enlarged |= (extra << delta) | (extra >> delta)
            visit(marks + [x], enlarged)
    visit([0], 0)
    return counts, candidates


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cap", type=int, default=36)
    p.add_argument("--denominator", type=int, default=2)
    args = p.parse_args()
    counts, candidates = enumerate_grid(args.cap, args.denominator)
    print(counts)
    if candidates:
        print("Shortest with at least seven tight rows (scaled marks):", min(candidates, key=lambda x:x[-1]))
