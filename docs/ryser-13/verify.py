"""Integer-only verifier for the order 13, line sum 4 permanent bound."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path
import json

L = 10**15

def freeze(a):
    return tuple(map(freeze, a)) if isinstance(a, list) else a

weights = {freeze(k): v for k, v in json.loads(
    Path(__file__).with_name("weights.json").read_text())}
if not all(type(v) is int for v in weights.values()):
    raise ValueError("Non-integer weight")

def W(*key):
    return weights.get(key, 0)

@cache
def picks(h):
    # Ways to select <= 6 rows, grouped by number selected and sum of degrees.
    counts = Counter()
    for a in product(*(range(min(6, n)+1) for n in h)):
        if sum(a) <= 6:
            counts[sum(a), sum(i*n for i,n in enumerate(a))] += prod(
                comb(n,k) for n,k in zip(h,a))
    return counts

def vertex(s,h):
    # Contribution of one column subset to the weighted left sides.
    v = W("n",s) + (s-13)*W("out",s,h) - s*W("in",s,h)
    for j,n in enumerate(h):
        v -= n*((4-j)*W("edge",s,h,j) + j*W("back",s,h,j))
    if s == 2:
        v += comb(h[2],2)*weights["C"]
    if s == 4:
        v += h[4]*W("star",h)
    if s >= 2:
        for (t,w),n in picks(h).items():
            if t >= 2 and t != s:
                v += (1 if s<t else -1)*n*W("rect",min(s,t),max(s,t),w)
    return v

def step(s,h,x):
    # Append a column. Its four ones occur at rows with degree counts x.
    g = tuple(a+b-c for a,b,c in zip(h,(0,)+x,x+(0,)))
    v = W("out",s,h) + W("prof",s,x)
    v += sum(n*W("edge",s,h,j) for j,n in enumerate(x))
    if s < 6:
        v += W("in",s+1,g)
        v += sum(n*W("back",s+1,g,j+1) for j,n in enumerate(x))
    else:
        a,b = (h,x),(g[::-1],x[::-1])
        if a != b:
            v += (1 if a<b else -1)*W("sym",tuple(sorted((a,b))))
    if s < 5:
        v -= W("shape",("t",s,h,x))
    if s == 3:
        v += x[3]*W("starback",h,x)
    if s:
        # One incident row is marked and excluded from the rectangle.
        outside = tuple(a-b for a,b in zip(h,x+(0,)))
        for j,m in enumerate(x):
            if not m:
                continue
            inside = list(x)
            inside[j] -= 1
            for (q,u),a in picks(tuple(inside)).items():
                for (r,w),b in picks(outside).items():
                    t = q+r
                    if 1 <= t <= 6:
                        v += m*a*b*(W("mark",s,j,t,q,1,u+w)
                                    - W("mark",t,q,s,j,1,u+w))
    return v

def hist(seq,n):
    c = Counter(seq)
    return tuple(c[i] for i in range(n))

def deletion(r,b):
    # Restrict to the other columns and record where column b was incident.
    z = tuple((a>>b)&1 for a in r)
    rows = tuple((a & ((1<<b)-1)) | ((a>>(b+1))<<b) for a in r)
    d = tuple(a.bit_count() for a in rows)
    return rows,z,hist(d,5),hist((j for j,t in zip(d,z) if t),4)

def profile(r):
    # A row of four ones in a four-column pattern is the central vertex.
    others = list(r)
    others.remove(15)
    v = -W("star",hist(map(int.bit_count,r),5))
    for b in range(4):
        _,_,h,x = deletion(r,b)
        v -= W("starback",h,x)
    # Dynamic program over subsets of the twelve other vertices.
    counts = Counter({(0,(0,0,0,0)):1})
    for a in others:
        for (s,d),n in list(counts.items()):
            if s < 6:
                e = tuple(j+((a>>k)&1) for k,j in enumerate(d))
                counts[s+1,e] += n
    for (s,d),n in counts.items():
        v -= n*W("prof",s,hist(d,4))
    return v

@cache
def maps(k):
    return [tuple(sum(((a>>i)&1)<<j for i,j in enumerate(p))
                  for a in range(1<<k)) for p in permutations(range(k))]

@cache
def canonical(k,r):
    # Minimize under row sorting and all permutations of k columns.
    images = [(tuple(sorted(p[x] for x in r)),p) for p in maps(k)]
    best = min(images)[0]
    ties = [p for t,p in images if t==best]
    orbit = {x:min(p[x] for p in ties) for x in set(r)}
    return best,orbit

def additions(k,prev):
    # No test on overlap, connectivity, or four-cycle count.
    for r in sorted(prev):
        for chosen in combinations([i for i in range(13)
                                    if r[i].bit_count()<4],4):
            # Among equal rows take a prefix. Any selection is equivalent.
            if any(i and r[i]==r[i-1] and i-1 not in chosen for i in chosen):
                continue
            yield tuple(sorted(a+((i in chosen)<<(k-1)) for i,a in enumerate(r)))

def pattern(k,r):
    v = 0
    if k < 5:
        key,orb = canonical(k,r)
        v -= (13-k)*W("extend",key,-1)
        v -= sum((4-a.bit_count())*W("extend",key,orb[a]) for a in r)
    for b in range(k):
        rows,z,h,x = deletion(r,b)
        v += W("shape",("t",k-1,h,x))
        if k > 1:
            key,orb = canonical(k-1,tuple(sorted(rows)))
            v += W("extend",key,-1)
            v += sum(W("extend",key,orb[a]) for a,t in zip(rows,z) if t)
    return v

def check():
    lower = sum(comb(13,s)*W("n",s) for s in range(7))
    def account(label,mass,residuals):
        nonlocal lower
        worst = min(residuals)
        lower += mass*worst
        print(label,len(residuals),mass,worst)
    print("family size checked mass minimum_residual")
    for s in range(7):
        vs,ts = [],[]
        for h in product(range(14),repeat=5):
            if sum(h)!=13 or sum(i*n for i,n in enumerate(h))!=4*s:
                continue
            if any(h[s+1:]):
                continue
            c = 2*(-1)**s*prod((2-j)**n for j,n in enumerate(h))
            vs.append(L*c-vertex(s,h))
            for x in product(*(range(min(4,n)+1) for n in h[:4])):
                if sum(x)==4:
                    ts.append(-step(s,h,x))
        account("N"+str(s),comb(13,s),vs)
        account("T"+str(s),(13-s)*comb(13,s),ts)
    prev = {(0,)*13}
    for k in range(1,6):
        rs = additions(k,prev)
        if k < 5:
            prev = {canonical(k,r)[0] for r in rs}
            rs = sorted(prev)
        account("F"+str(k),comb(13,k),[-pattern(k,r) for r in rs])
        if k==4:
            account("P",13,[-profile(r) for r in prev if 15 in r])
    slope = weights["C"]
    print("Lower numerator:", lower, "+", slope, "* C. Denominator:", L)
    if 50*slope <= 37*L or 50*(lower+slope) <= (50*3852+37)*L:
        raise ArithmeticError("Insufficient bound")
    print("Verified: per(A) > 3852 + (37/50)*C for every C >= 1.")

if __name__=="__main__":
    check()
