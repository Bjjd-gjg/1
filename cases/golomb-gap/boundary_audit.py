"""Second boundary proof. Enumerate from the right and solve in mark coordinates."""

from collections import Counter
from fractions import Fraction as Q
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(8), 2))


def candidates():
    # s is the already placed suffix, starting just to the right of mark i.
    def visit(i, s):
        if i == 0:
            yield (0, *s)
            return
        low = i*(i+1)
        high = min(a-(j+1)*(j+2) for j, a in enumerate(s))
        if i == 1:
            high = min(high, 79-s[-2])
        for y in range(low, high+1):
            pts = (0,y,*s)
            ds = sorted(b-a for a,b in combinations(pts,2))
            # Choose twice each doubled real distance, on a half-unit grid:
            # 2D-1 <= v <= 2D+1, v>=4 initially, steps of at least 4.
            value = 0
            for d in ds:
                value = max(value+4, 2*d-1)
                if value > 2*d+1:
                    break
            else:
                yield from visit(i-1, pts[1:])
    return visit(6, (80,))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def mark_rows(order):
    rows = []
    prev = [0]*7
    for pair in order:
        i,j = PAIRS[pair]
        current = [int(k==j)-int(k==i) for k in range(1,8)]
        rows.append([a-b for a,b in zip(current,prev)])
        prev = current
    return rows


def optimal_endpoints(rows, active):
    """Exact solution of the tight equations, intersected with all 28 halfspaces."""
    matrix = [[Q(a) for a in rows[i]]+[Q(1)] for i in active]
    pivots = []
    for k in range(7):
        r = len(pivots)
        s = next((s for s in range(r,len(matrix)) if matrix[s][k]), None)
        if s is None:
            continue
        matrix[r],matrix[s] = matrix[s],matrix[r]
        v = [a/matrix[r][k] for a in matrix[r]]
        for s,row in enumerate(matrix):
            if s != r and row[k]:
                matrix[s] = [a-row[k]*b for a,b in zip(row,v)]
        matrix[r] = v
        pivots.append(k)
    if any(row[-1] for row in matrix[len(pivots):]) or len(pivots)<6:
        raise ValueError("Inconsistent support or more than one free coordinate")
    origin = [Q(0)]*7
    for i,k in enumerate(pivots):
        origin[k] = matrix[i][-1]
    free = set(range(7))-set(pivots)
    if not free:
        if any(dot(row,origin)<1 for row in rows):
            raise ValueError("Infeasible optimal point")
        return {tuple(origin)}
    f, = free
    direction = [Q(int(k==f)) for k in range(7)]
    for i,k in enumerate(pivots):
        direction[k] = -matrix[i][f]
    lo,hi = [],[]
    for row in rows:
        bias, slope = dot(row,origin),dot(row,direction)
        if slope:
            (lo if slope>0 else hi).append((1-bias)/slope)
        elif bias<1:
            raise ValueError("Infeasible line")
    if not lo or not hi or max(lo)>min(hi):
        raise ValueError("Empty or unbounded optimal face")
    return {tuple(a+t*b for a,b in zip(origin,direction)) for t in (max(lo),min(hi))}


def main():
    count, orders = 0, set()
    for p in candidates():
        lengths = [p[j]-p[i] for i,j in PAIRS]
        if len(set(lengths)) != 28 or not p[1] < p[7]-p[6]:
            raise ValueError("Invalid representative")
        orders.add(bytes(sorted(range(28), key=lengths.__getitem__)))
        count += 1
    archive = {}
    for name in ("global-certificates.json.gz", "boundary-certificates.json.gz"):
        with gzip.open(HERE/name, "rt", encoding="ascii") as src:
            for key, cert in json.load(src):
                code = bytes.fromhex(key)
                if code in archive:
                    raise ValueError("Repeated certificate")
                archive[code] = cert
    counts = Counter()
    spectrum = Counter()
    exceptional = []
    for o in sorted(orders):
        den, terms = archive[o]
        rows = mark_rows(o)
        if den<=0 or any(w<=0 or not 0<=i<28 for i,w in terms):
            raise ValueError("Invalid dual data")
        if [sum(w*rows[i][k] for i,w in terms) for k in range(7)] != [0]*6+[den]:
            raise ValueError("Dual identity failed in physical mark coordinates")
        value = Q(sum(w for _,w in terms),den)
        if value > 40:
            counts["above"] += 1
            continue
        points = optimal_endpoints(rows, [i for i,_ in terms])
        if any(p[-1] != value for p in points):
            raise ValueError("Wrong endpoint length")
        spectrum[str(value)] += 1
        if value < 40:
            if len(points)!=1 or any(q.denominator!=1 for p in points for q in p):
                raise ValueError("Non-singleton or nonintegral optimum below threshold")
            counts["below"] += 1
        elif len(points)==1 and all(q.denominator==1 for p in points for q in p):
            counts["integer_singleton"] += 1
        else:
            exceptional.append([[str(q) for q in (0,*p)] for p in sorted(points)])
    result = {"representatives":count, "orders":len(orders),
              "order_sha256":sha256(b"".join(sorted(orders))).hexdigest(),
              "classes":dict(counts), "minimum_length_spectrum":dict(sorted(spectrum.items())),
              "exceptional_faces":exceptional}
    reference = json.loads((HERE/"boundary-result.json").read_text(encoding="utf-8"))
    if (count != reference["representatives"] or len(orders) != reference["orders"] or
        result["order_sha256"] != reference["order_sha256"] or
        counts["above"] != reference["candidates_with_lower_bound_above_40"] or
        counts["below"] != reference["candidates_with_minimum_below_40"] or
        counts["integer_singleton"] != reference["dimensions"]["0"] or
        counts["integer_singleton"]+len(exceptional) != reference["chambers_at_40"] or
        exceptional != [r["vertices"] for r in reference["chambers_with_fractional_vertices"]]):
        raise ValueError("The two boundary calculations disagree")
    log = json.dumps(result, indent=2)+"\n"
    (HERE/"boundary-audit.json").write_text(log, encoding="utf-8")
    print(log)


if __name__ == "__main__":
    main()
