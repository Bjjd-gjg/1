"""Check every compressed four-label collision equation for the delayed midpoint frame."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
import json
from pathlib import Path


def reason(coefficients, rhs):
    if rhs % 6:
        return "residue_mod_6"
    target = rhs//6
    coeff = sorted(set(coefficients) - {0})
    if not coeff:
        return "zero_coefficients" if target else "collision"
    if (coeff[0] > 0 and target < 0) or (coeff[-1] < 0 and target > 0):
        return "one_sided_sign"
    return "unresolved"


def check():
    counts = Counter()
    by_depth = {}
    for t in range(4, 25, 2):
        # Tuple fields are the high term, low term, exponent and chain membership.
        labels = [(-(-1)**i * 2**(t-i), 3*i, t-i, True) for i in range(t+1)]
        labels.extend([(0, -4, None, False), (2**t, 1, t, False),
                       (-2**t, 18, t, False), (-2**t, 27, t, False)])
        buckets = defaultdict(list)
        subtotal = 0
        for pair in combinations_with_replacement(range(len(labels)), 2):
            high = sum(labels[i][0] for i in pair)
            for carry in (-1, 0, 1):
                for other in buckets[high-carry]:
                    terms = [(*labels[i], sign) for indices, sign in ((pair, 1), (other, -1))
                             for i in indices]
                    exps = sorted({0, t} | {e for _, _, e, _, _ in terms if e is not None})
                    spans = list(zip(exps, exps[1:]))
                    if any(b-a > 4 for a, b in spans):
                        continue
                    cuts = [b for a, b in spans if b-a >= 3]
                    assert all(sum(h*sign for h, _, e, _, sign in terms
                                   if e is not None and e < cut) == carry for cut in cuts)
                    coefficients = [carry + sum(sign for _, _, e, chain, sign in terms
                                                if chain and e < cut) for cut in cuts]
                    constant = (3*t+40)*carry + sum(u*sign for _, u, _, _, sign in terms)
                    verdict = reason(coefficients, -constant)
                    assert verdict in {"zero_coefficients", "residue_mod_6", "one_sided_sign"}, (
                        t, pair, other, cuts, coefficients, constant)
                    counts[verdict] += 1
                    subtotal += 1
            buckets[high].append(pair)
        by_depth[t] = subtotal
    return dict(templates=sum(counts.values()), ruled_out=dict(counts), by_base_depth=by_depth)


if __name__ == "__main__":
    data = check()
    print(data)
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
