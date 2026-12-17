"""Additional consistency checks. No part of the proof needs these samples."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random
from verify import weights, step, vertex, pattern, profile, hist

def transpose(rows):
    return [sum(((a >> j) & 1) << i for i,a in enumerate(rows)) for j in range(13)]

def permanent(rows):
    dp = Counter({0:1})
    for row in rows:
        nxt = Counter()
        for mask,v in dp.items():
            free = row & ~mask
            while free:
                bit = free & -free
                nxt[mask|bit] += v
                free -= bit
        dp = nxt
    return dp[8191]

def project(rows,S):
    return tuple(sum(((x >> j) & 1) << i for i,j in enumerate(S)) for x in rows)

def totals(rows):
    from functools import lru_cache
    edge = lru_cache(None)(step)
    val = lru_cache(None)(vertex)
    events = Counter()
    pats = Counter()
    for k in range(7):
        for S in combinations(range(13),k):
            mask = sum(1<<j for j in S)
            deg = [(r & mask).bit_count() for r in rows]
            h = hist(deg,5)
            events['vertex'] += val(k,h)
            if k and k<=5:
                r = project(rows,S)
                pats[k,tuple(sorted(r))] += 1
            for j in range(13):
                if j not in S:
                    x = hist((d for r,d in zip(rows,deg) if r>>j&1),4)
                    events['step'] += edge(k,h,x)
    for (k,r),count in pats.items():
        events['pattern'] += count*pattern(k,r)
    for r in rows:
        S = [j for j in range(13) if r>>j&1]
        events['profile'] += profile(project(rows,S))
    return sum(events.values())

def test(name,rows):
    cols = transpose(rows)
    assert all(x.bit_count()==4 for x in rows+cols)
    cycles = sum(comb((r&s).bit_count(),2) for r,s in combinations(rows,2))
    b = sum(comb(13,k)*weights.get(('n',k),0) for k in range(7))
    lhs = totals(rows)+totals(cols)
    rhs = 2*(b + cycles*weights["C"])
    assert lhs==rhs,(name,lhs-rhs)
    p = permanent(rows)
    assert 50*(p-3852)>=37*cycles
    print(name,cycles,p,'identity OK',flush=True)

def plane():
    v = [x for x in product(range(3),repeat=3) if next(filter(bool,x),0)==1]
    return [sum(1<<i for i,y in enumerate(v) if sum(a*b for a,b in zip(x,y))%3==0)
            for x in v]

if __name__=='__main__':
    a = plane()
    test('plane',a)
    b = a[:]
    u,v = b[0]&~b[1],b[1]&~b[0]
    swap = (u&-u)|(v&-v)
    b[0]^=swap
    b[1]^=swap
    test('switch',b)
    test('blocks',[15]*4+[240]*4+[(31^(1<<i))<<8 for i in range(5)])
    test('asymmetric',[15,15,30,108,418,3585,3585,1616,1920,4208,4208,6528,6528])
    rng=Random(20261217)
    for i in range(100):
        j,k=rng.sample(range(13),2)
        u,v=a[j]&~a[k],a[k]&~a[j]
        if u:
            swap=sum(1<<rng.choice([t for t in range(13) if m>>t&1]) for m in (u,v))
            a[j]^=swap
            a[k]^=swap
    test('shuffled',a)
