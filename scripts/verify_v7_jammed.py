#!/usr/bin/env python3
"""Deterministic finite checks for Section 30 (jammed-phase CLT, exact G(n,m) identity,
top-layer conditioning, and fractional dual prices). Standard library only.
Run: python3 -B -W error scripts/verify_v7_jammed.py (Python 3.10+ native bit_count; 3.9 supported via fallback).
Exact integers and rationals drive all combinatorial tests and LP certificates.
Seeds describe finite samples. Phase displays are numerical, never evidence of a CLT.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, log
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")



def _bit_count(x):
    return x.bit_count() if hasattr(x, 'bit_count') else bin(x).count('1')


def bits(mask):
    while mask:
        v = mask & -mask
        yield v
        mask ^= v


def blocks(n, s):
    return [sum(1 << i for i in c) for c in combinations(range(n), s)]


def positions(mask):
    return [v.bit_length() - 1 for v in bits(mask)]


def graph_test():
    n, a, b = 6, 3, 2
    full = (1 << n) - 1
    pairs = blocks(n, 2)
    req = [sum(1 << i for i, e in enumerate(pairs) if e & w == e)
           for w in range(full + 1)]
    wins = Counter()
    hit = Counter()
    jammed = Counter()
    winners_b, hit_b = Counter(), Counter()
    triples, fours = blocks(n, 3), blocks(n, 4)
    dist = Counter()
    sub = [[] for _ in range(full + 1)]
    for v in range(1, full + 1):
        w = v
        while w:
            if w & (v & -v):
                sub[v].append(w)
            w = (w - 1) & v
    # A 1 bit means absent edge. Fix a toy layer size, independent of n.
    for g in range(1 << len(pairs)):
        indep = [r & g == r for r in req]
        if any(indep[w] for w in fours):
            alpha_ok = False
        else:
            alpha_ok = True
        choices = [w for w in triples if indep[w]]
        match = next(((w, full ^ w) for w in choices if indep[full ^ w]),
                     tuple(choices[:1]))
        residual = full ^ sum(match)
        wins[match] += 1
        for i, e in enumerate(pairs):
            if not e & ~residual:
                hit[match, e] += (g >> i) & 1
        chi = [0] * (1 << n)
        for v in range(1, full+1):
            chi[v] = 1 + min(chi[v ^ w] for w in sub[v] if indep[w])
        f = (n - len(match) + b - 1) // b
        if alpha_ok:
            assert chi[full] >= f
            dist[len(match), chi[full]-f, chi[residual] > (_bit_count(residual)+1)//2] += 1
        # Same underlying graph, different law and weights. For a=4,b=3
        # on six vertices the best packing uses 1 four or up to 2 triples.
        four = next((w for w in fours if indep[w]), None)
        winner = (four,) if four else match
        wstar = 2 if four else len(match)
        weight = 9**(len(pairs)-_bit_count(g))
        winners_b[winner] += weight
        for i, edge in enumerate(pairs):
            if not edge & sum(winner):
                hit_b[winner, edge] += weight*((g >> i) & 1)
        if not any(indep[full ^ v] for v in bits(full)):
            gap=chi[full]-(n-wstar+1)//2
            assert gap >= 0
            jammed[gap]+=weight
    assert sum(winners_b.values()) == 10**len(pairs)
    assert all(10*count <= winners_b[match] for (match,e),count in hit_b.items())
    print("B exact G(6,9/10) toy a=4, winner inequalities",len(hit_b),
          "alpha<=4 gap masses /10^15",sorted(jammed.items()))
    for (match, e), count in hit.items():
        assert 2 * count <= wins[match]  # winner can only suppress a disjoint label
    failed = sum(u for (_, gap, _), u in dist.items() if gap > 0)
    assert failed > 0 and any(j and bad and u for (j, gap, bad), u in dist.items())
    print("A exhaustive G(6,1/2), toy a=3, graphs", sum(wins.values()),
          "winner-residual inequalities", len(hit))
    print("  alpha<=3", sum(dist.values()), "chi>F", failed,
          "residual fails", sum(u for (_, _, bad), u in dist.items() if bad))
    print("  (nu,chi-F,residual_failure):", sorted(dist.items()))


def powers():
    print("A exact overlap sums and residual first moments")
    for den, a, top, bot in [(2, 18, 1, 50), (2, 18, 1, 2), (2, 18, 9, 10),
                             (2, 80, 1, 50), (2, 80, 1, 2), (2, 80, 9, 10),
                             (10, 42, 1, 10), (10, 90, 1, 10)]:
        # First integer crossing mu_a >= n^(top/bot), found with integer powers.
        base = den ** comb(a, 2)
        def reached(n):
            return comb(n, a)**bot >= base**bot * n**top
        lo, hi = a, 2*a
        while not reached(hi):
            hi *= 2
        while hi-lo > 1:
            mid = (hi+lo)//2
            if reached(mid):
                hi = mid
            else:
                lo = mid
        n = hi
        assert not reached(n-1) and reached(n)
        def mu(s):
            return F(comb(n, s), den**comb(s, 2))
        def overlaps(s):
            return sum(mu(s)*comb(s,i)*comb(n-s,s-i) /
                       den**(comb(s,2)-comb(i,2)) for i in range(2, s))
        b = a - 1
        aa, bb = overlaps(a), overlaps(b)
        contain = F(n-b, den**b)
        assert mu(a)*a == mu(b)*contain
        if a == 80 and top == 9:
            assert aa > 1  # the asymptotic small error is not uniform in layer size
        if a >= 80 and top*2 <= bot:
            assert aa < 1 and bb > 1
        def pretty(v):
            return "%.5g" % float(v)
        print("  q=1/%d a=%d x=%d/%d n=%d aa=%s bb=%s containment=%s" %
              (den,a,top,bot,n,pretty(aa),pretty(bb),pretty(contain)))
        if den == 2 and a == 18:
            r = n - a * min(mu(a).__ceil__(), n//(4*a))
            r += (-r) % b
            j = r//b
            num, divisor = factorial(r), factorial(j)*(factorial(b)*2**comb(b,2))**j
            assert num < divisor
            print("    padded R=%d perfect mean < 2^(-%d)" %
                  (r, divisor.bit_length()-num.bit_length()-1))


def prefix_test():
    # Every prefix set is equally likely conditional on length. The fixed
    # 3-label is an independent synthetic bonus option, not a graph constraint.
    n, b = 6, 2
    labels = blocks(n, b)
    k = len(labels)
    total = 1 << k
    full = (1 << n)-1
    bonus = 7
    opt, base = [], []
    one = residual_hits = gains = alternatives = 0
    by_count = Counter()
    for state in range(total):
        avail = [labels[i] for i in positions(state)]
        @lru_cache(None)
        def solve(v):
            if not v:
                return 0, (0,)
            first = v & -v
            score, pools = solve(v ^ first)
            pools = {r | first for r in pools}
            for w in avail:
                if w & first and w & v == w:
                    sc, ps = solve(v ^ w)
                    if sc+1 > score:
                        score, pools = sc+1, set(ps)
                    elif sc+1 == score:
                        pools.update(ps)
            return score, tuple(sorted(pools))
        raw, rp = solve(full)
        sc, ps = solve(full ^ bonus)
        val = max(raw, sc+2)
        pools = set(rp if raw == val else ()) | set(ps if sc+2 == val else ())
        base.append((raw, rp))
        opt.append((val, sorted(pools)))
        by_count[_bit_count(state)] += val
    for state, (val, pools) in enumerate(opt):
        for i, w in enumerate(labels):
            if state & (1 << i):
                continue
            nxt = state | (1 << i)
            gain = opt[nxt][0] - val
            assert gain == int(any(w & p == w for p in pools))
            assert base[nxt][0] - base[state][0] == int(any(w & p == w for p in base[state][1]))
            fixed = int(w & pools[0] == w)
            one += 1
            residual_hits += fixed
            gains += gain
            alternatives += gain - fixed
    assert alternatives > 0
    print("B all weighted prefix transitions", one, "one pool", residual_hits,
          "actual gains", gains, "extra", alternatives)
    # Two-sided thinning identity at u=1/2 with deletion probability 1/2.
    # For every Y subset X the probability times 4^k is 2^(k-|X|).
    # Equivalent reverse kernel at bias 1/4 adds each absent bit with prob 1/3.
    for i in range(k+1):
        for j in range(i+1):
            assert F(1, 2**(k+i)) == F(3**(k-j), 4**k)*F(2**(k-i), 3**(k-j))
    # Integer Walsh transform exactly checks the covariance projection/noise integral.
    for name, arr in (("V", base), ("weighted", opt)):
        vals = [item[0] for item in arr]
        coeff = vals[:]
        for bit in range(k):
            d = 1 << bit
            for j in range(total):
                if not j & d:
                    coeff[j], coeff[j+d] = coeff[j]+coeff[j+d], coeff[j]-coeff[j+d]
        var = F(sum(v*v for v in vals), total)-F(sum(vals), total)**2
        assert var == F(sum(c*c for c in coeff[1:]), total**2)
        cov = F(sum((2*_bit_count(i)-k)*v for i, v in enumerate(vals)), 2*total)
        assert cov == -F(sum(coeff[1 << j] for j in range(k)), 2*total)
        assert cov**2 <= var*F(k, 4)
        if name == "V":
            assert len({coeff[1 << i] for i in range(k)}) == 1
        print("  projection", name, "Var", var, "Cov(count)", cov,
              "explained fraction", F(4, k)*cov**2/var)


def sparse_simplex(n, columns):
    """Exact primal packing simplex with slack variables. Bland's rule."""
    k = len(columns)
    rows = [{i+k:F(1)} for i in range(n)]
    rhs = [F(1)]*n
    basis = list(range(k,k+n))
    objective = {}
    for j, (w,c) in enumerate(columns):
        objective[j] = F(-c)
        for i in positions(w):
            rows[i][j] = F(1)
    def subtract(row, factor, pivot):
        for key, v in pivot.items():
            value = row.get(key, 0)-factor*v
            if value:
                row[key] = value
            else:
                row.pop(key, None)
    count = 0
    while True:
        col = min((j for j,v in objective.items() if v < 0), default=None)
        if col is None:
            break
        _, _, i = min((rhs[i]/r[col], basis[i], i) for i,r in enumerate(rows)
                      if r.get(col, 0)>0)
        t = rows[i][col]
        rhs[i] /= t
        rows[i] = {j:v/t for j,v in rows[i].items()}
        basis[i] = col
        for h, r in enumerate(rows):
            if h != i and col in r:
                rhs[h] -= r[col]*rhs[i]
                subtract(r, r[col], rows[i])
        subtract(objective, objective[col], rows[i])
        count += 1
    x = dict(zip(basis, rhs))
    y = [objective.get(k+i, F(0)) for i in range(n)]
    assert min(y) >= 0 and min(rhs)>=0
    loads = [F(0)] * n
    primal = F(0)
    for j,(w,c) in enumerate(columns):
        ids = positions(w)
        assert sum(y[i] for i in ids)>=c
        for i in ids:
            loads[i] += x.get(j,0)
        primal += c*x.get(j,0)
    assert max(loads)<=1 and primal==sum(y)
    return y, count


def lp_test(n, seed):
    rng = Random(seed)
    adj = [0]*n
    for i,j in combinations(range(n),2):
        if rng.randrange(10)==0:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    # Enumerate cliques of the complement, i.e. present labels.
    def cliques(pool, size, w=0):
        if size==0:
            yield w
            return
        for v in bits(pool):
            pool ^= v
            yield from cliques(pool & adj[v.bit_length()-1], size-1, w | v)
    a=4 if n<100 else 5
    b=a-1
    aa,bb = (list(cliques((1 << n)-1,s)) for s in [a,b])
    y, steps = sparse_simplex(n, [(w,2) for w in aa]+[(w,1) for w in bb])
    hist = Counter(y)
    # Count every b-set of vertices by exact price, not just observed cliques.
    mass = [Counter() for _ in range(b+1)]
    mass[0][F(0)]=1
    for price, mult in hist.items():
        for j in range(b-1,-1,-1):
            for cost, freq in mass[j].items():
                for i in range(1,min(b-j,mult)+1):
                    mass[j+i][cost+i*price] += freq*comb(mult,i)
    assert sum(mass[b].values())==comb(n,b)
    cheap = sum(freq for cost, freq in mass[b].items() if cost<1)
    mean = F(comb(n,a), 10**comb(a,2))
    print("  n=%d seed=%d mu_a=%s x=%.6f N_a=%d N_b=%d pivots=%d LP=%s" %
          (n,seed,mean,log(float(mean),n),len(aa),len(bb),steps,sum(y)))
    print("    y histogram", " ".join("%s*%d" % (key,hist[key]) for key in sorted(hist)))
    print("    cheap present=0, all=%s, benchmark 1/mu_a=%s" % (F(cheap,comb(n,b)),1/mean))



# Rational log enclosures, the tail after m terms is at most
# 2*z^(2*m+1)/((2*m+1)*(1-z*z)) for 0 <= z < 1.
def ln_unit(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    z2, term, s = z*z, z, F(0)
    for i in range(30):
        s += 2*term/(2*i+1)
        term *= z2
    return s, s+2*term/(61*(1-z2))


def ln_pos(x):
    a, b = ln_unit(F(2))
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    u, v = ln_unit(x)
    return u+min(k*a, k*b), v+max(k*a, k*b)


def phase_test():
    # J(t)=x iff 2*I(t) = x*t*ln(1/q). K(t_-)=t_-.
    def bracket(den, x):
        l, h = ln_pos(F(den))
        def sign(t):
            a, b = ln_pos(1-t)
            if x is None:
                u, v = -2*b-t*h, -2*a-t*l
            else:
                u, v = 2*(t+(1-t)*a)-x*t*h, 2*(t+(1-t)*b)-x*t*l
            assert u>0 or v<0
            return u>0
        lo, hi = F(1,100000), F(99999,100000)
        assert not sign(lo) and sign(hi)
        for _ in range(45):
            mid = (lo+hi)/2
            if sign(mid):
                hi = mid
            else:
                lo = mid
        return lo, hi
    def show(l, h):
        unit = 10**10
        return "[%d,%d]/10^10" % (l*unit//1, -((-h*unit)//1))
    l, h = ln_pos(F(10))
    lo, hi = bracket(10, None)
    xl, xh = 2/h+lo-1, 2/l+hi-1
    print("B p=.9 x_minus",show(xl,xh))
    assert F(119,1000)<xl<xh<F(12,100)
    for den, x in [(2,F(1,50)),(2,F(1,2)),(2,F(9,10)),
                   (10,F(1,100)),(10,F(1,20)),(10,F(1,10)),(10,F(119,1000))]:
        lo, hi = bracket(den,x)
        l, h = ln_pos(F(den))
        gl = -2*ln_pos(1-lo)[1]/h-x
        gh = -2*ln_pos(1-hi)[0]/l-x
        assert gl>x
        if den == 10:
            assert x<xl and gh<1-2/l
        print("  q=1/%d x=%s t=%s gamma=%s" % (den,x,show(lo,hi),show(gl,gh)))


def hybrid_test():
    # Split a single common pair into private copies. All other modes common.
    n=6
    edges = blocks(n,2)
    triples=blocks(n,3)
    pivot=edges[0]
    req = {w:sum(1 << i for i,e in enumerate(edges[1:]) if e & w == e)
           for w in triples}
    def score(menu):
        return int(bool(menu))+int(any((63 ^ w) in menu for w in menu))
    total = 0
    hist=Counter()
    for g in range(1 << (len(edges)-1)):
        ready = {w for w in triples if g & req[w] == req[w]}
        active = sorted(w for w in ready if w & pivot == pivot)
        rest = ready.difference(active)
        v = score(rest)
        t = sum(score(rest | {w}) > v for w in active)
        hist[t] += 1
        private = sum(score(rest | {w for i,w in enumerate(active) if mask >> i & 1})
                      for mask in range(1 << len(active)))
        excess = F(private, 1 << len(active))-F(v+score(ready), 2)
        assert excess == (F(1,2)-F(1,1 << t) if t else F(0))
        total += excess
    print("B common-to-private pivot useful counts",sorted(hist.items()),
          "exact mean increment",total/(1 << (len(edges)-1)))


def exact_batches():
    # Enumerate Y subset X for ten triple labels on six vertices.
    labels = blocks(6,3)
    labels = labels[:5]+[63 ^ v for v in labels[:5]]
    k = len(labels)
    def value(mask):
        return int(bool(mask))+int(bool(mask & (mask >> 5)))
    sums=Counter()
    for x in range(1<<k):
        y=x
        while True:
            d=value(x)-value(y)
            forward=1 << (k-_bit_count(x))
            backward=3**(k-_bit_count(y)) * F(1,3)**(_bit_count(x)-_bit_count(y)) * F(2,3)**(k-_bit_count(x))
            assert forward==backward
            sums[d]+=forward
            if not y:
                break
            y=(y-1)&x
    assert sum(sums.values())==4**k
    # Check independently via mean value at both biases.
    def expected(z):
        return sum(value(i)*z**_bit_count(i)*(1-z)**(k-_bit_count(i)) for i in range(1<<k))
    assert F(sum(j*v for j,v in sums.items()),4**k)==expected(F(1,2))-expected(F(1,4))
    print("B batch drop histogram denominator",4**k,sorted(sums.items()))



# Outward-rounded integer logarithms in units 10^-21. Reduce to a 90-bit
# mantissa, rounding to both sides. ln_unit supplies the rigorous tail.
UNIT = 10**21
LOG2 = ln_unit(F(2))

@lru_cache(None)
def ilog(v):
    assert v>=1
    e = v.bit_length()-1
    m = min(90,e)
    w = v >> (e-m)
    l = ln_unit(F(w,1 << m))[0]+e*LOG2[0]
    h = ln_unit(F(w+int(m<e),1 << m))[1]+e*LOG2[1]
    return l*UNIT//1, -((-h*UNIT)//1)


def isub(x,y):
    return x[0]-y[1], x[1]-y[0]


def iadd(x,y):
    return x[0]+y[0], x[1]+y[1]


def imul(x,k):
    assert k>=0
    return x[0]*k,x[1]*k


def lfac(v):
    if v<=2000:
        return ilog(factorial(v))
    l,h=ilog(v)
    return v*l-(v-1)*UNIT,(v+1)*h-(v-1)*UNIT


def boundary_check():
    from decimal import Decimal as D, localcontext
    print("B boundary signs, intervals scaled as indicated")
    for a in (100, 300, 900):
        b,d = a-1,a-2
        for target in ("0.1193609558","0.095"):
            # Decimal proposes n only. All subsequent certificates use integers.
            with localcontext() as ctx:
                ctx.prec=52
                n=int(((D(factorial(a)).ln()+comb(a,2)*D(10).ln())/(a-D(target))).exp())
            def lmu(N,i):
                z = (i*ilog(N-i+1)[0],i*ilog(N)[1])
                return isub(isub(z,lfac(i)),imul(ilog(10),comb(i,2)))
            lo,hi=lmu(n,a)
            xlo,xhi = lo*10**11//ilog(n)[1],-((-hi*10**11)//ilog(n)[0])
            assert 0<xlo<=xhi<11936095590 and lmu(n,a+1)[1]<-10*UNIT
            def moment(j):
                z=isub(isub(lfac(n),lfac(n-b*j)),lfac(j))
                return isub(z,imul(iadd(lfac(b),imul(ilog(10),comb(b,2))),j))
            left,right=n//(100*b),n//(2*b)
            assert moment(left)[0]>0 and moment(right)[1]<0
            for _ in range(32):
                mid = (left+right)//2
                low,high=moment(mid)
                assert low>0 or high<0
                if low>0:
                    left=mid
                else:
                    right=mid
            def surplus(j):
                N=n-b*j
                return iadd(isub(iadd(lmu(N,d),ilog(d)),ilog(N)),((1-d)*UNIT,)*2)
            low,high=surplus(right)[0],surplus(left)[1]
            assert high<0 if target.startswith("0.119") or a==100 else low>0
            print("  a=%d digits(n)=%d x in [%d,%d]/10^11 C_n+1 in [%d,%d]/10^5" %
                  (a,len(str(n)),xlo,xhi,low*10**5//UNIT,-((-high*10**5)//UNIT)))



def half_transition():
    # At q=1/2 the discrete deficit tilt has masses proportional
    # to z^i * 2^(-i(i-1)/2). Test the stated crossing J(B)=A-m.
    l,h=ln_unit(F(2))
    def tilted(z):
        w = [z**i / 2**comb(i,2) for i in range(41)]
        # From i=40 the weight ratio is < 1/2 even after multiplying by i.
        total, moment = sum(w[:40]),sum(i*w[i] for i in range(40))
        upper = total+2*w[40]
        ml,mh=moment/upper,(moment+80*w[40])/total
        # Enclose ln(1-1/total) after outward rounding.
        scale=10**22
        u=(1-1/total)*scale//1
        v=-((1/upper-1)*scale//1)
        left,right=ln_pos(F(u,scale))[0],ln_pos(F(v,scale))[1]
        low = 2*(upper-1)*left+ml*l
        high = 2*(total-1)*right+mh*h
        assert low>0 or high<0
        return low>0,ml,mh
    lo,hi=F(5),F(6)
    assert not tilted(lo)[0] and tilted(hi)[0]
    for _ in range(45):
        mid=(lo+hi)/2
        if tilted(mid)[0]:
            hi=mid
        else:
            lo=mid
    l0=2/h-tilted(hi)[2]
    h0=2/l-tilted(lo)[1]
    assert F(29054391866,10**12)<l0<h0<F(29054391867,10**12)
    print("A p=.5 crossing x_c in [0.029054391866,0.029054391867]")


if __name__ == "__main__":
    half_transition()
    boundary_check()
    phase_test()
    hybrid_test()
    exact_batches()
    powers()
    graph_test()
    prefix_test()
    print("B exact LP certificates for finite G(n,9/10) samples")
    # A finite exact optimum with no subunit potential triple. In the
    # complement use K4 plus a complete tripartite graph on 9 vertices.
    columns=[(15,2)]+[(w,1) for w in blocks(4,3)]
    columns += [((1<<i)|(1<<j)|(1<<k),1) for i in range(4,7)
                for j in range(7,10) for k in range(10,13)]
    y0 = [F(1,2)]*4+[F(1,3)]*9
    optimum, _ = sparse_simplex(13,columns)
    assert sum(optimum)==sum(y0)==5 and all(sum(y0[i] for i in positions(w))>=1 for w in blocks(13,3))
    print("  constructed n=13 optimal cost 5, cheap triples 0/286 for displayed prices")
    for size in (74, 80, 271, 294):
        for seed in ((17, 29, 63) if size < 100 else (63,)):
            lp_test(size,seed)
    print("PASS")
