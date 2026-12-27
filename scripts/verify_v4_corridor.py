#!/usr/bin/env python3
"""
Deterministic Verification Suite 5 (Paper 13 v4):
the range c/ln ln n <= p <= p_* = 1 - exp(-1/6) (Sections 13-17).

  1. E[Z/R_gen] <= 1 for the normalized count, and the total variation distance of
     a planted one-class partition, by exact enumeration on five vertices.
  2. The one- and two-field tilts and the reverse sampling identity of
     Section 14.4, in exact rational arithmetic on all edge types.
  3. Lemma 14.1 (pinning, mixed differences, replacement of permutation hits by
     independent bits) over all permutations and pins of small sets, and
     Lemma 14.2: both directions of the link (160) and the constant 8, on
     complete matching sums.
  4. The cell expansion of Lemma 15.1 and the cancellation of the four diverging
     terms in Lemma 15.2 for disjoint, intersecting and coincident labels.
  5. The numerical margins at H = 6: saddle, shortening, moments, entropy of
     large cells (Lemma 15.3), and the column estimates of Lemma 15.4.
  6. Lemma 16.2 (averaged insertion, entropy, moment generating function) and the
     two-copy expansion behind Lemma 16.3, on complete small examples.
  7. The two scales A and A-hat of Section 13.1 at H = 3, 6, 9.
  8. The packing bound and the variance estimates on both sides of the endpoint
     window of Theorem 1.12(a), and the explicit sequences of Remark 17.1 with
     H near ell/2, ell/4 (phase near 1) and (ln ell)/4 (phase near 0), where
     ell = ln ln n.
  9. The crossing argument of Theorem 1.12(b) at fixed c_0 = 2, 2.01, 3, 10.

Checks with Fraction are exact. The others use high-precision floating point.
They test formulas, constants and signs on finite examples, some of them with
parameters outside the range of the theorems, and prove no asymptotic statement.

Requires Python 3 and mpmath. No files, network access or randomness.
Run: python3 -B -W error verify_v4_corridor.py
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial
from collections import Counter
from mpmath import mp


def subsets(seq):
    items = tuple(seq)
    for k in range(len(items) + 1):
        for s in combinations(items, k):
            yield frozenset(s)


def pairs(s):
    return frozenset(combinations(sorted(s), 2))


def bernoulli(k, n, p):
    return p**k * (1 - p)**(n - k)


def planting():
    p = Q(2, 5)
    E = pairs(range(5))
    # Residual count for k=2 with a 3-label and one 2-class.
    # Each valid 3-set is a matching. Add a positive empty baseline to R.
    labels = [(pairs(W), pairs(set(range(5)) - set(W)))
              for W in combinations(range(5), 3)]
    mean = Q(0)
    prob = Q(0)
    tv = Q(0)
    for G in subsets(E):
        mass = bernoulli(len(G), len(E), p)
        I = sum(not (G & M) for M, _ in labels)
        Z = sum(not (G & (M | U)) for M, U in labels)
        mean += mass * Z / (1 + I * (1 - p))
        density = Q(int(not G), 1) / (1 - p)**len(E)
        prob += mass * density
        tv += mass * abs(density - 1) / 2
    assert 0 < mean < 1 and prob == 1 and tv == 1 - (1 - p)**10
    print("exact planting: E[Z/R_gen] =", mean, "one-class TV =", tv)


def tilt_and_reverse():
    p = Q(1, 3)
    f1, f2 = Q(1, 7), Q(2, 9)
    # Odds multipliers e^theta and lambda(theta) are rational.
    def field(f):
        return (1 - p) / (1 - p - f)
    def lam(t):
        return 1 - p + p * t
    def shifted(t):
        return p * t / lam(t)
    assert shifted(field(f1)) * (1 - f1) == p
    assert shifted(field(f2)) * (1 - f2) == p
    assert shifted(field(f1) * field(f2)) * (1-f1)*(1-f2) == (
        p * (1-p) * (1-f1) * (1-f2) / ((1-p)*(1-f1-f2)+f1*f2))
    pplus = Q(3, 4)
    assert shifted(field(f1)*field(f2)) < pplus
    # All allowed local pair types, including a common forced matching edge.
    # 0 outside, 1 matching, 2 free residual, 3 forced residual.
    for i, j in product(range(4), repeat=2):
        T = (field(f1) if i >= 2 else 1)*(field(f2) if j >= 2 else 1)
        den = (lam(field(f1)) if i == 2 else 1)*(lam(field(f2)) if j == 2 else 1)
        forced = i in (1, 3) or j in (1, 3)
        raw = sum(bernoulli(bit, 1, p) * T**bit / den
                  for bit in (0, 1) if not (forced and bit))
        B0 = int(i == 1 or j == 1)
        F = int(i == 3) + int(j == 3)
        C = B0 + F - int(forced)
        factored = (1-p)**(B0+F-C)* (1 if forced else lam(T)) / den
        assert raw == factored
    # Verify (9) as equality of joint atom masses, not just graph marginals.
    E = pairs(range(4))
    for B0 in (frozenset(), pairs([0, 1, 2]), pairs([0, 1]) | pairs([2, 3])):
        free = E - B0
        for base in subsets(free):
            for out in subsets(base):
                left = ((1-p)**len(B0) * bernoulli(len(base), len(free), pplus)
                        * bernoulli(len(out), len(base), p/pplus))
                right = (bernoulli(len(out), len(E), p)
                         * bernoulli(len(base-out), len(free-out), (pplus-p)/(1-p)))
                assert left == right
    print("exact tilt: 16 pair types, three conditioned base menus, all reverse atoms")


def permutation_test():
    # Unequal classes. The pair hits are deliberately dependent.
    vertices = tuple(range(6))
    slots = (0, 0, 0, 1, 1, 2)
    rows = list(permutations(vertices))
    targets = [(i, j) for i, j in permutations(vertices, 2) if slots[i] == slots[j]]
    f = Q(len(targets), 30)
    assert f == Q(4, 15)
    def force(row, i, j):
        row = list(row)
        for v, dest in ((0, i), (1, j)):
            old = row.index(v)
            row[old], row[dest] = row[dest], row[old]
        return tuple(row)
    forced = Counter(force(r, i, j) for r in rows for i, j in targets)
    assert set(forced.values()) == {30}
    assert set(forced) == {r for r in rows if slots[r.index(0)] == slots[r.index(1)]}
    # A small matching menu, including a shared owner and blocking.
    groups = [({0, 1}, Q(1, 10)), ({0, 2}, Q(1, 8)), ({3, 4}, Q(1, 7)),
              ({2, 5}, Q(1, 13)), ({0, 1, 5}, Q(1, 11))]
    edges = ((0, 1), (0, 2), (3, 4), (2, 5))
    owners = (0, 1, 2, 3, 0)
    for (label, _), owner in zip(groups, owners):
        assert pairs(label).intersection(edges) == {edges[owner]}
    h = [min(1, 2*sum(w for (_, w), o in zip(groups, owners) if o == e))
         for e in range(4)]
    def kernel(S, power):
        R = Q(0)
        for J in subsets([i for i, o in enumerate(owners) if o in S]):
            covered = set()
            weight = Q(1)
            for i in J:
                W, value = groups[i]
                if covered & W:
                    break
                covered |= W
                weight *= value
            else:
                R += weight
        return 1 / (R + Q(1, 4))**power
    for power in (1, 2):
        K = {S: kernel(S, power) for S in subsets(range(4))}
        for S in K:
            for e, g in permutations(set(range(4))-S, 2):
                diff = K[S] - K[S | {e}]
                mixed = diff - K[S | {g}] + K[S | {g, e}]
                assert 0 <= diff <= h[e] * K[S]
                assert abs(mixed) <= 8 * h[e] * h[g] * K[S]
        table = Counter(frozenset(i for i, (a, b) in enumerate(edges)
                                  if slots[r.index(a)] == slots[r.index(b)]) for r in rows)
        corr = sum(K[S] * count for S, count in table.items()) / factorial(6)
        iid = sum(K[S] * bernoulli(len(S), 4, f) for S in K)
        assert corr != iid
        # All four successive hybrids, verifying the sign and probability factors.
        current = corr
        for e in range(4):
            after = Q(0)
            change = Q(0)
            for S, count in table.items():
                for J in subsets(range(e)):
                    weight = Q(count, len(rows))*bernoulli(len(J), e, f)
                    rest = J | (S - set(range(e+1)))
                    after += weight*((1-f)*K[rest] + f*K[rest | {e}])
                    change += weight*(int(e in S)-f)*(K[rest]-K[rest | {e}])
            assert after-current == change
            current = after
        assert current == iid
        print("exact swaps and hybrids, power", power, "finite ratio", float(corr/iid))


def component_checks():
    # Exact rational no-isolate expansion, evaluated via support counts.
    z = Q(2, 3)
    A = [Q(1)]
    for h in range(1, 7):
        vertices = set(range(h))
        A.append(sum((z**len(F) for F in subsets(pairs(vertices))
                      if set().union(*F) == vertices), Q(0)))
        assert sum(comb(h, j)*A[j] for j in range(h+1)) == (1+z)**comb(h, 2)
    assert A[2] == z
    # A fixed residual histogram (3,2,1) on six vertices. Project to
    # a five-name candidate, and check the component slot bound for each graph.
    slot = (0, 0, 0, 1, 1, 2)
    perms = list(permutations(range(6)))
    weights = Counter(frozenset(e for e in pairs(range(5))
                                if slot[row.index(e[0])] == slot[row.index(e[1])])
                      for row in perms)
    for G in subsets(pairs(range(5))):
        components = [{v} for v in range(5)]
        for x, y in G:
            cx = next(c for c in components if x in c)
            cy = next(c for c in components if y in c)
            if cx != cy:
                cx.update(cy)
                components.remove(cy)
        sizes = [len(c) for c in components if len(c) >= 2]
        bound = factorial(6-sum(sizes))
        for h in sizes:
            bound *= factorial(h)*sum(comb(v, h) for v in (3, 2, 1))
        assert sum(count for S, count in weights.items() if G <= S) <= bound
    print("exact cells: h <= 6, all 1024 component graphs on five names")


def exponent_checks():
    kappa = Q(1, 500)
    assert Q(106, 100)+Q(61, 100) < 2
    assert Q(1, 4)+Q(61, 100) < 1
    assert 1+2*kappa < 2*Q(56, 100)
    assert -1+2*kappa < 0
    assert 2*kappa < Q(1, 4)
    # Exact piecewise-affine identity: all breakpoints are included.
    for x in (Q(0), Q(1, 2), Q(1)):
        beta = max(x, 1-x)/2
        assert max(min(t, 1)-t/2 for t in (x, x+1)) == beta
        assert [2-x-r for r in (1, 2, 3)] == [1-x, -x, -1-x]


def endpoint(ell, kind):
    # n is specified by its logarithm. Rounding n and replacing log (n)_u by
    # u log n cost O(u^2 exp(-L)); the error is much smaller than the tolerance.
    with mp.workdps(int(2*ell/2.302585)+100):
        L = mp.exp(ell)
        top = kind != "ln(ell)/4"
        H0 = {"ell/2": mp.mpf(ell)/2, "ell/4": mp.mpf(ell)/4, "ln(ell)/4": mp.log(ell)/4}[kind]
        logT = L-2*H0-ell-mp.mpf('1.5')*mp.log(H0)
        def B(w):
            return w*(w-1)/2
        def lc(w):
            return w*L-mp.loggamma(w+1)
        # Newton near the upper crossing, with an explicit nearest-integer check.
        y = 2*H0*(L-mp.log(2*H0*L)+1)
        for _ in range(5):
            y -= (lc(y)-B(y)/H0-logT)/(L-mp.digamma(y+1)-(y-mp.mpf('.5'))/H0)
        u = mp.nint(y)
        for off, sign in ((mp.mpf('-.5'), 1), (mp.mpf('.5'), -1)):
            assert sign*(lc(u+off)-B(u+off)/H0-logT) > 0
        q = (lc(u)-logT)/B(u)
        H = 1/q
        assert q < mp.log(2)
        assert abs(H-H0)*L < 2
        assert abs(lc(u)-q*B(u)-logT) < mp.mpf('1e-50')
        assert 2*mp.log(u+2)-L < -10000
        nextlog = lc(u+1)-q*B(u+1)
        assert (nextlog < -mp.log(ell)) == top
        assert lc(u+2)-q*B(u+2) < -mp.log(ell)
        logP = logT-L+2*mp.log(u)
        # log P = ell - 2H + (ln H)/2 + ln 4 + o(1). At H = ell/2 only the
        # square root is left, and P diverges like sqrt(ell).
        assert abs(logP-(ell-2*H+mp.log(H)/2+mp.log(4))) < mp.mpf('.01')
        assert logP > (4 if kind == "ell/2" else 10)
        print("endpoint", "x->1" if top else "x->0", "ell", ell, "H ~", kind,
              "H", mp.nstr(H, 8), "log(ell mu_next)", mp.nstr(nextlog+mp.log(ell), 8),
              "log P", mp.nstr(logP, 8))


def fixed_c0_crossing():
    """Theorem 1.12(b): on p = c_0/ln ln n solve mu_j = T in the variable
    L = ln n between two consecutive integer values of the large root of mu_i = 1.
    Replacing ln (n)_j by j L and rounding n cost O(j^2 exp(-L))."""
    def H_approx(ell, c0):
        return ell/c0-mp.mpf('.5')
    for c0 in map(mp.mpf, ('2', '2.01', '3', '10')):
        for ell0 in (80, 120):
            with mp.workdps(220):
                def data(L):
                    ell = mp.log(L)
                    q = -mp.log1p(-c0/ell)
                    H = 1/q
                    return ell, q, H, L-2*H-ell-mp.mpf('1.5')*mp.log(H)
                def logmu(i, L):
                    return i*L-mp.loggamma(i+1)-data(L)[1]*i*(i-1)/2
                def root(L):
                    _, _, H, _ = data(L)
                    y = 2*H*(L-mp.log(2*H*L)+1)
                    for _ in range(60):
                        step = logmu(y, L)/(L-mp.digamma(y+1)-(y-mp.mpf('.5'))/H)
                        y -= step
                        if abs(step) < mp.mpf('1e-60'):
                            return y
                    raise AssertionError("root did not converge")
                L0 = mp.exp(ell0)
                j = int(mp.floor(root(L0)))
                def bisect(f, lo, hi):
                    assert f(lo) < 0 < f(hi)
                    for _ in range(420):
                        mid = (lo+hi)/2
                        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
                    return (lo+hi)/2
                width = mp.mpf(3)/2         # one cycle has length about 1/(2H) in L
                lminus = bisect(lambda L: logmu(j, L), L0-width, L0+width)
                lplus = bisect(lambda L: logmu(j+1, L), L0-width, L0+width)
                assert lminus < lplus < lminus+1/H_approx(ell0, c0)
                gap = lambda L: logmu(j, L)-data(L)[3]
                assert gap(lminus) < -L0/2 and gap(lplus) > 0
                L = bisect(gap, lminus, lplus)
                ell, q, H, logT = data(L)
                assert abs(logmu(j, L)-logT) < mp.mpf('1e-40')
                # H = ell/c_0 - 1/2 + O(1/ell); the -1/2 matters by a factor e
                assert abs(H-(ell/c0-mp.mpf('.5'))) < c0/ell
                # alpha_+ = j: the next mean is far below the cutoff 1/ell and
                # the ratios of successive means decrease.
                nxt, nxt2 = logmu(j+1, L), logmu(j+2, L)
                assert logT > L/2 and nxt < -mp.log(ell) and nxt2-nxt < -L/2
                pred_next = -2*H-mp.log(H)/2+mp.log(2)-2
                assert abs(nxt-pred_next) < mp.mpf('.02')
                logP = logT-L+2*mp.log(j)
                pred = mp.log(4)+1+mp.log(ell/c0)/2+(1-2/c0)*ell
                assert abs(logP-pred) < 2*c0/ell
                # both strict margins of (15) at mu_u = T: 1/h_P and h_P^(-1/2)
                assert logP-mp.log(logP) > mp.mpf('2.5')
                print("fixed c_0", mp.nstr(c0, 4), "ell", ell0, "H", mp.nstr(H, 8),
                      "ln(ell mu_{j+1})", mp.nstr(nxt+mp.log(ell), 6),
                      "ln P", mp.nstr(logP, 6), "predicted", mp.nstr(pred, 6))


def packing_check():
    for n, u, r in ((28, 4, 5), (90, 7, 10), (300, 11, 22)):
        ratio = Q(1)
        for i in range(r):
            ratio *= Q(comb(n-i*u, u), comb(n, u))
        with mp.workdps(90):
            assert mp.log(ratio.numerator) - mp.log(ratio.denominator) < -mp.mpf(u*u*r*(r-1))/(2*n)
    print("packing: three finite exact ratios below the exponential bound")



def matching_link():
    """Lemma 14.2 on complete matching sums: the many-to-one removal of a label,
    both directions of (160), the one-step bound and the constant 8."""
    from math import log
    # Labels on eight points. Labels with the same unique defect intersect.
    defects = ((0, 1), (2, 3), (4, 5))
    menu = [(0, 1, 6), (0, 1, 7), (0, 1, 2), (2, 3, 6), (2, 3, 7),
            (2, 3, 4), (4, 5, 6), (4, 5, 7), (3, 6, 7), (1, 4, 6)]
    owner = [next((i for i, d in enumerate(defects) if set(d) <= set(W)), None) for W in menu]
    assert [owner.count(i) for i in (0, 1, 2)] == [3, 3, 2] and owner.count(None) == 2
    matchings = [J for J in subsets(range(len(menu)))
                 if len(set().union(*(menu[i] for i in J))) == 3*len(J)]
    worst = 0.
    many = 0
    for denom in (3, 10, 100, 5000):
        v = [Q(i % 4+1, denom) for i in range(len(menu))]
        gain, u = [], []
        for e in range(3):
            prod = Q(1)
            for i, o in enumerate(owner):
                if o == e:
                    prod *= 1+v[i]
            gain.append(prod-1)             # e^{u_e} - 1, exactly
            u.append(log(prod))
            assert sum(v[i] for i, o in enumerate(owner) if o == e) <= gain[e]
        h = [min(1., 2*t) for t in u]
        def weight(J):
            w = Q(1)
            for i in J:
                w *= v[i]
            return w
        def terms(S):
            return [J for J in matchings if all(owner[i] is None or owner[i] in S for i in J)]
        R = {S: sum(map(weight, terms(S))) for S in subsets(range(3))}
        for floor in (Q(1, 100), Q(1), Q(50)):
            for S in R:
                base = R[S]+floor
                for e, g in permutations(set(range(3))-S, 2):
                    de = (R[S | {e}]-R[S])/base
                    dg = (R[S | {g}]-R[S])/base
                    deg = (R[S | {e, g}]-R[S | {e}]-R[S | {g}]+R[S])/base
                    assert 0 <= de <= gain[e] and 0 <= dg <= gain[g]
                    # both directions of (160)
                    assert 0 <= deg <= gain[g]*de and deg <= gain[e]*dg
                    # the fibres of the removal map
                    fibres = {}
                    for J in terms(S | {e, g}):
                        if {owner[i] for i in J} >= {e, g}:
                            drop = next(i for i in J if owner[i] == g)
                            fibres.setdefault(J-{drop}, []).append(weight(J))
                    assert sum(map(sum, fibres.values()))/base == deg
                    many = max(many, max(map(len, fibres.values())))
                    for image, preimages in fibres.items():
                        assert sum(preimages) <= gain[g]*weight(image)
                    for power in (1, 2):
                        K = {T: base**power/(R[S | T]+floor)**power
                             for T in map(frozenset, ((), (e,), (g,), (e, g)))}
                        one = 1-K[frozenset((e,))]
                        assert 0 <= one <= h[e]
                        mixed = abs(1-K[frozenset((e,))]-K[frozenset((g,))]+K[frozenset((e, g))])
                        worst = max(worst, float(mixed)/(h[e]*h[g]))
                        assert mixed <= 8*h[e]*h[g]
    assert many >= 2
    print("Lemma 14.2: link (160) in both directions, largest fibre", many,
          "largest mixed ratio", round(worst, 4), "<= 8")


def pin_and_scale():
    """Lemma 14.1: pinning, mixed differences, relative error in one and two rows."""
    edges = [(0, 1), (1, 2), (2, 3), (4, 5)]
    labels = [set(e) | {w} for e, w in zip(edges, (3, 4, 5, 0))]
    masks = list(subsets(range(4)))
    valid = [J for J in masks if len(set().union(*(labels[i] for i in J))) == 3*len(J)]
    maximum = Q(0)
    for slots in ((0, 0, 0, 1, 1, 2), (0, 0, 1, 1, 2, 2, 3),
                  (0, 0, 0, 1, 1, 1, 2, 2)):
        n = len(slots)
        a = max(Counter(slots).values())
        f = Q(sum(comb(t, 2) for t in Counter(slots).values()), comb(n, 2))
        # Each permutation maps names to slots.
        counts, pins = Counter(), {}
        for row in permutations(range(n)):
            S = frozenset(i for i, (x, y) in enumerate(edges) if slots[row[x]] == slots[row[y]])
            counts[S] += 1
            for r in (1, 2):
                omit = frozenset(i for i in S if min(edges[i]) >= r)
                pins.setdefault(row[:r], Counter())[omit] += 1
        for denom in (10000, 1000, 100, 10):
            price = [Q(i+1, denom) for i in range(4)]
            h = [min(1, 2*t) for t in price]
            delta = max(sum(h[i] for i, e in enumerate(edges) if v in e) for v in range(n))
            for power in (1, 2):
                K = {}
                for S in masks:
                    total = Q(1, 5)
                    for J in valid:
                        if J <= S:
                            term = Q(1)
                            for i in J:
                                term *= price[i]
                            total += term
                    K[S] = total**(-power)
                for S, e, g in product(masks, range(4), range(4)):
                    if e != g:
                        mixed = K[S]-K[S | {e}]-K[S | {g}]+K[S | {e, g}]
                        assert abs(mixed) <= 8*h[e]*h[g]*K[S]
                free = sum(K[S]*c for S, c in counts.items())/factorial(n)
                for key, hist in pins.items():
                    r = len(key)
                    factor = 1-Q(r*r, n)-10*r*a*delta/(n-2*r-1)
                    if denom == 10000:
                        assert factor > 0
                    if factor > 0:
                        pinned = sum(K[S]*c for S, c in hist.items())/factorial(n-r)
                        assert factor*pinned <= free
                for copies in (1, 2):
                    # An additional independent bit deletes edge 0 with probability 1/7.
                    def extra(S):
                        return (6*K[S]+K[S | {0}])/7
                    prob = 1-(1-f)**copies
                    iid = sum(extra(S)*bernoulli(len(S), 4, prob) for S in masks)
                    corr = sum(extra(frozenset().union(*rows)) *
                               counts[rows[0]]*(counts[rows[-1]] if copies == 2 else 1)
                               for rows in product(counts, repeat=copies))/factorial(n)**copies
                    scale = Q(a*a, n*n)*delta*sum(h)
                    err = abs(corr/iid-1)/scale
                    maximum = max(maximum, err)
                    assert 0 < err < 1
    print("Lemma 14.1: all pins of names 0 and 0,1; maximum normalized hybrid error", float(maximum))


def four_terms():
    # Enumerate *distinct* pair patterns so the cancellation is checked
    # against the joint law, independently of the intensity formulas.
    z = Q(3, 11)
    for first, second in [((0, 1), (2, 3)), ((0, 1), (0, 2)), ((0, 1), (0, 1))]:
        B = pairs(first) | pairs(second)
        V = [set(range(8))-set(J) for J in (first, second)]
        A = [pairs(v) for v in V]
        common = len(A[0] & A[1])
        patterns = [Counter(pairs(row[:3]) | pairs(row[3:5]) for row in permutations(V[0])),
                    Counter(pairs(row[:2]) | pairs(row[2:4]) | pairs(row[4:]) for row in permutations(V[1]))]
        f, g = Q(4, len(A[0])), Q(3, len(A[1]))
        double = z*f*g*common
        match = -z*(f*len(A[0] & B)+g*len(A[1] & B))
        cross, cell, ordinary = Q(0), Q(0), Q(0)
        for (U, c1), (W, c2) in product(*(p.items() for p in patterns)):
            mass = Q(c1*c2, factorial(6)**2)
            cross -= z*mass*(g*len(U & A[1])+f*len(W & A[0]))
            ordinary += z*mass*len(U & W)
            cell += z*mass*(len(U & W)+len(U & B)+len(W & B))
        assert ordinary == double > 0 and cross == -2*double
        assert cell-ordinary == -match and double+cross+match+cell == 0
    print("Lemma 15.2: four-term cancellation, disjoint, intersecting and coincident labels")


def margins():
    from math import exp, log, sqrt, pi
    for H in (6, 6.01, 7, 8, 10, 11, 20, 40, 100, 200):
        nu = min(H**-4, .00098/H)
        supply = 1.04*sum(exp(-(2*H-r)**2/(2*H)) for r in range(3))/sqrt(2*pi*H)
        assert supply < .300*nu and 1.01*supply < .31*nu
        assert -2*H*log(1-nu) < .002 and -2*H*log(1-2*nu) < .004
        assert 1+1.04*exp(8/H) < 5 and .52*2/H < .18
        for j, bound in enumerate((.0001, .001, .01)):
            t = 2*H-2.01
            assert t**j*exp(-t*(t-.02)/(2*H))/(.75*sqrt(2*pi*H)) < bound
            assert (1+1/t)**j*exp(-(t+.49)/H) < .25
        assert (4*log(H)+.09)/(4*sqrt(H*log(H))*.85) < .66
        assert (1/.85-1)/(2*H) < .016 and .26/(.6*sqrt(H)) < .18
        for ymax, lower, charge in ((.25, .85, .66), (.6, .60, .43), (.9, .25, .18)):
            z = ymax/.9996
            assert -(1-z)*log(1-z)/z > lower > charge+.0004+.016+.04
    assert .31*exp(1)/.99 < exp(-.1/.99)
    print("H*=6 saddle, shortening, moment and entropy margins")


def large_lists():
    """Compare the actual factorial list bound with the entropy bound of Lemma 15.3, per marked vertex."""
    with mp.workdps(80):
        # log(v)_g via Stirling with first correction. Error bounded by
        # 2/(360 (v-g)^3); no subtraction of nearly equal log-gammas.
        worst = -mp.inf
        for H, L in ((6, 12000), (9, 20000), (25, 50000)):
            n = mp.exp(L)
            s = 2*H*mp.lambertw(n/(2*H))
            d = int(mp.floor(s+2*H-2))
            v = n*(1-2*min(mp.mpf(H)**-4, mp.mpf('.00098')/H))
            for h in (int(mp.ceil(.85*s)), int(s), int(s)+1, d):
                for y in (mp.mpf('1.01')/H**2, mp.mpf('.25'), mp.mpf('.60'), mp.mpf('.90')):
                    r = mp.floor(n*y/h)
                    g = r*h
                    assert g > n/H**2 and v-g > mp.mpf('.099')*n
                    logfall = ((v+mp.mpf('.5'))*mp.log(v)-(v-g+mp.mpf('.5'))*mp.log(v-g)
                               -g+1/(12*v)-1/(12*(v-g)))
                    cell = (mp.loggamma(h+1)+mp.mpf(comb(h, 2))/H+2*(mp.loggamma(d+1)-mp.loggamma(h+1)-mp.loggamma(d-h+1)))
                    choices = r*(2*L+mp.log(d+3)+1-mp.log(r))
                    raw = (-logfall+r*cell+choices)/g
                    rhs = ((v-g)*mp.log1p(-g/v)/g+mp.log(n/v)+max(h-s, 0)/(2*H)
                           -mp.mpf('.8')*L*max(s-h, 0)/h+L/h-mp.mpf('.5')/H)
                    worst = max(worst, raw-rhs)
                    assert raw-rhs < 12*mp.log(L)/L
                    # A profile entirely of top cells need not satisfy the
                    # moment constraint; only check negativity when h<=s.
                    if h <= s:
                        assert raw < -.04
        print("Lemma 15.3: maximum positive per-vertex remainder", mp.nstr(worst, 8))


def near_columns():
    from math import log, exp
    assert Q(29, 100)+2*Q(18, 1000)+Q(4, 1000) < Q(1, 3)
    assert 7*Q(29, 100) > 2
    # For fixed gamma and eta the cost is affine in zeta. Check endpoints,
    # threshold and the next lattice value on a mesh of step 1/10000.
    lowest = 10**10
    for gamma in range(1000, 10001):
        for zeta, eta in product((0, 9, 10, gamma), (0, 9, 10)):
            xi = gamma-zeta
            if gamma <= 9990 or max(zeta, eta) >= 10:
                val = xi*(10000-gamma)+180*(zeta+eta)
                lowest = min(lowest, val)
                assert val > 1000
    assert .002*log(exp(1)*1.001/.002) < .025
    assert .025+1+.06+3/6 < 1.59
    assert .501/4 < .126 and .126/exp(1) < .047
    assert 1.59+.085+.126*log(5)-.871*log(10) < -.12
    assert 1.047 < 1.06
    print("Lemma 15.4: marking, middle and remaining columns, minimum mesh penalty", lowest/1e8)


def two_copy():
    """Lemma 16.3: exact coincidence expansion, conditional overlap and probe moment."""
    n, u, r, p = 7, 2, 2, Q(2, 5)
    ground = frozenset(range(n))
    entries = [frozenset(j) for j in combinations(ground, u)]
    matchings = {frozenset(M): ground.difference(*M) for M in combinations(entries, r)
                 if len(set().union(*M)) == u*r}
    overlaps = Counter()
    raw = expanded = Q(0)
    v = n-r*u
    fit = Q(comb(v, u), comb(n, u))
    for (M, U), (N, V) in product(matchings.items(), repeat=2):
        h = len(U & V)
        raw += p**(-len(M & N))
        for J in subsets(M & N):
            overlaps[len(J), h] += 1
            expanded += (1/p-1)**len(J)
        empirical = Q(sum(W <= U and W <= V for W in entries), len(entries))/fit**2
        assert empirical == Q(comb(h, u), comb(n, u))/fit**2
    assert raw == expanded
    for j in range(r+1):
        total = sum(overlaps[j, h] for h in range(v+1))
        falling = factorial(n)//factorial(n-j*u)
        assert Q(total, len(matchings)**2) == Q(comb(r, j)**2*factorial(j)*factorial(u)**j, falling)
        for h in range(v+1):
            expect = Q(comb(v, h)*comb(n-j*u-v, v-h), comb(n-j*u, v))
            assert Q(overlaps[j, h], total) == expect
    for x, lam in ((Q(3, 1000), Q(25, 10000)), (Q(1, 2), Q(2, 5)),
                   (Q(999, 1000), Q(3, 4))):
        gap = min(1-x, lam-Q(1, 500))
        eta = gap/11
        assert 1-lam+Q(1, 500) < 1-4*eta < 1-3*eta < 1-2*eta
        assert x+eta < 1-4*eta
    print("Lemma 16.3: exact two-copy checks on", len(matchings)**2, "ordered pairs")


def entropy_test():
    """Lemma 16.2 over every list of pairs on five vertices."""
    from math import log, exp, log1p, fsum
    n, prob, rho = 5, Q(1, 5), Q(1, 25)
    labels = tuple(combinations(range(n), 2))
    coords = set(range(len(labels)))
    # At sizes 0 and 1, the fitting probabilities are 1 and 3/10.
    # Set insertion weights exactly to rho / Q.
    fit = Q(comb(n-2, 2), len(labels))
    mu = len(labels)*prob
    price = log1p(rho/fit)
    sums = {}
    for S in subsets(coords):
        disjoint = sum(set(labels[i]).isdisjoint(labels[j]) for i, j in combinations(S, 2))
        sums[S] = 1+len(S)*rho+disjoint*rho**2/fit
    masses = {S: float(bernoulli(len(S), len(labels), prob)) for S in sums}
    logs = {S: log(v) for S, v in sums.items()}
    center = fsum(masses[S]*logs[S] for S in sums)
    for S, val in sums.items():
        additions = [sums[S | {i}]/val-1 for i in coords-S]
        assert prob*sum(additions) <= mu*rho
        assert prob*fsum(log1p(y)**2 for y in additions) <= price*mu*rho
    bound = 8*price*mu*rho
    for t in (-1, -.5, .5, 1):
        z = {S: exp(t*(x-center)) for S, x in logs.items()}
        mean = fsum(masses[S]*v for S, v in z.items())
        ent = fsum(masses[S]*v*log(v/mean) for S, v in z.items())
        tensor = 0.
        for S in sums:
            for i in coords-S:
                z0, z1 = z[S], z[S | {i}]
                avg = (1-prob)*z0+prob*z1
                tensor += masses[S]*(z0*log(z0/avg)+prob/(1-prob)*z1*log(z1/avg))
        assert 0 < ent <= tensor <= bound*t*t*mean
        assert 0 < log(mean) <= bound*t*t
    print("Lemma 16.2: averaged insertion, entropy and centered mgf on", len(sums), "lists")


def discrete_tilt():
    """Re-solve the residual saddle and compare the two variance scales."""
    with mp.workdps(70):
        n = 10**20
        for H in (3, 6, 9):
            s = 2*H*mp.lambertw(mp.mpf(n)/(2*H))
            k = n/s
            def logmu(i):
                return mp.log(comb(n, i))-mp.mpf(comb(i, 2))/H
            a = int(s)
            while logmu(a+1) >= -mp.log(mp.log(mp.log(n))):
                a += 1
            b, d = a-1, a-3
            base = [mp.mpf(0)]+[-mp.mpf(comb(i, 2))/H-mp.loggamma(i+1) for i in range(1, a+1)]
            def solve(cap, mean):
                tilt = (mean-mp.mpf('.5'))/H+mp.digamma(mean+1)
                for _ in range(15):
                    weights = [mp.exp(base[i]+i*tilt) for i in range(1, a+1)]
                    norm = mp.fsum(weights[:cap])
                    err = mp.fsum((i-mean)*w for i, w in enumerate(weights[:cap], 1))/norm
                    if abs(err) < mp.mpf('1e-58'):
                        return [mp.mpf(0)]+[w/norm for w in weights]
                    variance = mp.fsum((i-mean-err)**2*w for i, w in enumerate(weights[:cap], 1))/norm
                    tilt -= err/variance
                raise AssertionError("tilt did not converge")
            hat, initial = solve(b, s), solve(d, s)
            jfrac = 1-hat[b]-hat[b-1]
            residual = solve(d, (s-b*hat[b]-(b-1)*hat[b-1])/jfrac)
            for u in (a, b, b-1):
                assert abs(jfrac*residual[u]/hat[u]-1) < mp.mpf('1e-50')
            def scale(pi):
                means = [mp.exp(logmu(u)) for u in (a, b)]
                return mp.sqrt(mp.fsum(m*mp.log1p(k*pi[u]/m)**2 for u, m in zip((a, b), means)))
            ratio = scale(initial)/scale(hat)
            assert abs(ratio-1) > mp.mpf('1e-15')
            print("A / A-hat: H", H, "a", a, "A / A-hat", mp.nstr(ratio, 19))


def packing_window():
    """Both sides of Theorem 1.12(a), including slowly diverging margins."""
    with mp.workdps(70):
        prev = [mp.inf, mp.inf]
        for logP in map(mp.mpf, (40, 100, 300, 1000, 5000)):
            d = logP-mp.log(logP)
            h = mp.exp(-d)
            # t = log(mu/T), margin log d from each boundary.
            assert mp.almosteq(d/2-(-d), mp.mpf('1.5')*d)
            bounds = [mp.mpf(0), mp.mpf(0)]
            for side, edge in enumerate((-d+mp.log(d), d/2-mp.log(d))):
                for i in range(101):
                    t = i*edge/100
                    rho = mp.exp(-t)
                    assert h < mp.exp(t) < mp.sqrt(1/h)
                    assert 1+t-mp.log(8*h)-4*logP < -2*logP
                    theta = 9*h*rho
                    assert theta < mp.mpf('.5')
                    # Test the analytic upper bounds with EV <= 10 rho.
                    if side == 0:
                        upper = 2*theta*(1+mp.log(mp.e+10*rho/(2*theta))**2)
                    else:
                        upper = 3*mp.sqrt(10*rho*theta)
                    ratio = upper/mp.log1p(rho)**2
                    bounds[side] = max(bounds[side], ratio)
                assert bounds[side] < prev[side]
            prev = bounds
            print("Theorem 1.12(a): log P", int(logP), "variance ratio bounds below/above T",
                  *(mp.nstr(t, 6) for t in bounds))
        assert max(prev) < mp.mpf('.01')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active")
    planting()
    tilt_and_reverse()
    permutation_test()
    component_checks()
    exponent_checks()
    matching_link()
    pin_and_scale()
    four_terms()
    margins()
    large_lists()
    near_columns()
    two_copy()
    entropy_test()
    discrete_tilt()
    packing_check()
    packing_window()
    for ell in (500, 800, 1200):
        for kind in ("ell/2", "ell/4", "ln(ell)/4"):
            endpoint(ell, kind)
    fixed_c0_crossing()
    print("All diagnostics passed.")

