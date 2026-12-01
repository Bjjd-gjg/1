"""Generate a complete superset of distance orders for real rulers of length < 40."""

from bisect import insort
from itertools import combinations

PAIRS = tuple(combinations(range(8), 2))


def cover():
    orders = set()
    count = 0

    def visit(marks, distances):
        nonlocal count
        k = len(marks)
        # A segment containing m marks has real span >= m(m-1)/2.
        low = max(a + (k-i+1)*(k-i) for i, a in enumerate(marks))
        high = 79 - (8-k)*(7-k)
        if k == 7:
            low = max(low, marks[-1]+marks[1]+1)
        for y in range(low, high+1):
            extra = [y-a for a in marks]
            if any(d in distances for d in extra):
                continue
            ordered = list(distances)
            for d in extra:
                insort(ordered, d)
            # For sorted rounded distances d_r, d_r >= 2r and
            # d_r-d_s >= 2(r-s)-1 for r>s, with ranks starting at one.
            maximum = 0
            for r, d in enumerate(ordered, 1):
                offset = d - 2*r
                if offset < 0 or offset < maximum-1:
                    break
                maximum = max(maximum, offset)
            else:
                point = marks + (y,)
                if k < 7:
                    visit(point, ordered)
                else:
                    count += 1
                    lens = [point[j]-point[i] for i, j in PAIRS]
                    orders.add(bytes(sorted(range(28), key=lens.__getitem__)))

    visit((0,), [])
    return count, sorted(orders)


if __name__ == "__main__":
    from hashlib import sha256
    count, orders = cover()
    print(count, len(orders), sha256(b"".join(orders)).hexdigest())
