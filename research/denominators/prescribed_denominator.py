"""Construct unique chamber minimizers with any prescribed endpoint denominator.

Exact labelled-distance replay. Unique minimality follows from the lemmas in
PRESCRIBED-DENOMINATORS.md, independently of a floating-point optimizer.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations, pairwise
import json
from math import gcd, lcm
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def left(marks, count=1):
    length = marks[-1]-marks[0]
    if count == 3 and marks[1]-marks[0] < 3:
        raise ValueError("Three-gap extension requires a sufficient end gap")
    first = marks[0]
    new = []
    for j in range(1,count+1):
        first -= length+j
        new.append(first)
    marks[:0] = reversed(new)


def right(marks):
    marks.append(2*marks[-1]-marks[0]+1)


def seed(a):
    marks = [-2,-1,1]
    if not a:
        return marks, None
    length = 3
    for _ in range(4*a+12):
        marks[:0] = [1-(3*length+3),1-(2*length+2)]
        length = 3*length+3
    end = length+2
    b = Q(end,2**a)
    marks.extend(Q(end,2**j) for j in reversed(range(a+1)))
    right(marks)
    return marks,b


def odd_ladder(marks, m):
    k = 3
    while pow(2,k,m)!=1:
        k += 1
    mod = 2**k-1
    R = int(marks[-1])
    C = R+1
    while marks[1]-marks[0]<3 or R-marks[0]+1<2*C+3:
        left(marks)
    def span():
        return int(R-marks[0]+1)
    g = mod//m
    common = gcd(3,mod)
    if common==3:
        if (C+g)%3==0:
            g = -g
        if span()%3 != (C+g)%3:
            left(marks)
    delta = C+g-span()
    if delta%common:
        raise ArithmeticError("Tuning residue unreachable")
    reduced = mod//common
    z = ((delta//common)*pow(3//common,-1,reduced))%reduced
    digits = [(z >> (2*i))%4 for i in range(k)]
    for j in reversed(range(3*k)):
        if j//k < digits[j%k]:
            left(marks,3)
        else:
            left(marks)
            left(marks)
    A = span()
    if (A-C-g)%mod:
        raise ArithmeticError("Incorrect length tuning")
    h = 12*k
    P = (2**h)*A
    G = P-C
    for _ in range(h):
        left(marks)
    if marks[0]!=-G:
        raise ArithmeticError("Missing bracket center")
    left(marks)
    # At this point the last two new marks are C-2P and C-P.
    right(marks)
    if marks[-1]!=R+2*P:
        raise ArithmeticError("Incorrect enclosing endpoint")
    ladder = [Q((2**j)*G,mod) for j in range(k+1)]
    if ladder[0].denominator!=m or not R+2 <= ladder[0] < ladder[-1] < marks[-1]:
        raise ArithmeticError("Incorrect odd seed")
    marks.extend(ladder)
    marks.sort()
    return ladder[0],k


def clip(marks, v, extra=0):
    """Append a sufficient chain of exposed endpoints and a final interleaved gap."""
    i = marks.index(v)
    if i==0 or i==len(marks)-1 or marks[i]-marks[i-1]<2:
        raise ValueError("The selected mark needs two units of clearance on the left")
    # The coordinate error bound is 3**(n-2). This many doublings dominates it.
    s = 2*len(marks)+extra
    for _ in range(s):
        right(marks)
    marks.append(2*marks[-1]-v+1)
    return s


def construct(q, extra=0):
    if q < 2 or extra < 0:
        raise ValueError("Expected q >= 2 and a nonnegative number of extra marks")
    a = (q & -q).bit_length()-1
    m = q >> a
    marks, b = seed(a)
    k = 0
    selected = []
    if m>1:
        v,k = odd_ladder(marks,m)
        selected.append(v)
    if b is not None:
        selected.append(b)
    anchor = marks[0]
    marks = [x-anchor for x in marks]
    stages = [clip(marks,v-anchor,extra if i==len(selected)-1 else 0)
              for i,v in enumerate(selected)]
    if Q(marks[-1]).denominator!=q:
        raise ArithmeticError("Incorrect final denominator")
    return marks,k,stages


def verify(q, extra=0):
    marks,k,stages = construct(q,extra)
    scale = lcm(*(Q(x).denominator for x in marks))
    nums = [int(x*scale) for x in marks]
    ds = sorted(y-x for x,y in combinations(nums,2))
    if (nums[0] or ds[0]<scale or any(b-a<scale for a,b in pairwise(ds))
            or scale//gcd(nums[-1],scale)!=q):
        raise ValueError(f"Unit-separation or denominator check failed for q={q}")
    return dict(q=q,k=k,extra=extra,marks=len(marks),pairs=len(ds),doublings=stages,
                endpoint_numerator=str(Q(marks[-1]).numerator))


def verify_lean():
    sys.path.insert(0,str(HERE.parents[1]))
    from math_agent import LEAN_PIN,lean_binary
    lean = Path(lean_binary()).resolve()
    log = subprocess.check_output([lean,"--version"],encoding="utf-8")
    if f"version {LEAN_PIN}," not in log:
        raise ValueError(log)
    for module,names in [("PrescribedCore",("closedChain","transfer")),
                         ("SixEndpoint",("all_edges","feasible","unique","endpoint"))]:
        output = subprocess.check_output([lean,"-DwarningAsError=true",module+".lean"],
                                         cwd=HERE,encoding="utf-8")
        for name in names:
            line = f"'{module}.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if line not in output.splitlines():
                raise ValueError(output)
        log += output
    (HERE/"Prescribed-verification.txt").write_text(log,encoding="utf-8")
    print(log,end="")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q",nargs="*",type=int)
    parser.add_argument("--extra",type=int,default=0)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--lean",action="store_true")
    args=parser.parse_args()
    results=[]
    for q in args.q or range(2,22):
        row=verify(q,args.extra)
        results.append(row)
        print(q,row["marks"],row["pairs"],flush=True)
    dest = args.output or (HERE/"prescribed-audit.json" if not args.q and not args.extra else None)
    if dest:
        dest.write_text(json.dumps(results,indent=2)+"\n",encoding="utf-8")
    if args.lean:
        verify_lean()
