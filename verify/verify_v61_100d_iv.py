#!/usr/bin/env python3
"""Rebuild the numerical v6.1 receipt. Python 3, mpmath 1.3.0, no input files.
Run python3 -B verify_v61_100d_iv.py > certificate_v61_100d.json
All proofs use intervals or rational arithmetic. mp only proposes witnesses.
"""
from fractions import Fraction as F
from functools import lru_cache
from multiprocessing import get_context
import json
import os
import sys
import mpmath
from mpmath import iv, mp

DPS, GUARD, PLACES = 100, 160, 110
iv.dps, mp.dps = DPS, 180
exp, log = iv.exp, iv.log


def require(test, detail):
    if test is not True:
        raise ArithmeticError(str(detail))


def q(x):
    if isinstance(x, iv.mpf):
        return x
    r = F(x)
    return iv.mpf(r.numerator) / iv.mpf(r.denominator)


def hull(a, b):
    return iv.mpf([q(a).a, q(b).b])


def lt(a, b):
    return q(a).b < q(b).a


def dyadic(t):
    sign, mantissa, exponent, bits = t
    require(bits >= 0, 'nonfinite endpoint')
    return (-1 if sign else 1) * F(int(mantissa)) * F(2)**int(exponent)


def fixed(n, places):
    s = str(abs(n)).zfill(places + 1)
    return ('-' if n < 0 else '') + s[:-places] + '.' + s[-places:]


def bounds(v, places=PLACES, tight=False):
    # No nearest-rounded conversion, even on export.
    l, h = map(dyadic, q(v)._mpi_)
    scale = 10**places
    a, b = int(l*scale // 1), -int(-h*scale // 1)
    out = [fixed(a, places), fixed(b, places)]
    require(F(out[0]) <= l <= h <= F(out[1]), 'export')
    if tight:
        require(b-a <= 1, ('wide enclosure', out))
    return out


def K(A, t):
    require(lt(t, 1), 'K domain')
    return -A*log(1-t)


def J(A, t):
    require(lt(0, t), 'J domain')
    return A-(1-t)*K(A, t)/t


def sums(A, z, N=40, order=1):
    """Unnormalised moments through order, with a separate geometric tail.
    w(j+1)/w(j) decreases, as does ((j+1)/j)^order for j >= N.
    """
    require(lt(0, A), 'A')
    ratio, step = exp(z-1/A), exp(-2/A)
    w1 = ratio
    w = Z = q(1)
    T = U = W = q(0)
    for j in range(1, N):
        w *= ratio
        ratio *= step
        Z += w
        T += j*w
        if order == 3:
            U += j*j*w
            W += j*j*j*w
    require(lt(ratio*step*q(F(N+1, N))**order, '.5'), ('tail', A, z))
    first = w*ratio
    moments = [v+hull(0, 2*N**i*first)
               for i, v in enumerate((Z, T, U, W)[:order+1])]
    return (*moments, w1)


def mp_sums(a, z):
    r, d = mp.exp(z-1/a), mp.exp(-2/a)
    w = Z = mp.mpf(1)
    T = mp.mpf(0)
    for j in range(1, 100):
        w *= r
        r *= d
        Z += w
        T += j*w
    return Z, T/Z


def propose(f, left, right):
    # Untrusted seed, refined by secant. Evidence consists solely of iv signs.
    a, b = mp.mpf(left), mp.mpf(right)
    for _ in range(22):
        m = (a+b)/2
        if f(m) < 0:
            a = m
        else:
            b = m
    return mp.findroot(f, (a, b), tol=mp.mpf('1e-164'), verify=False)


def bracket(seed, test, digits):
    c = F(mp.nstr(seed, digits+6))
    d = F(1, 10**digits)
    l, h = c-d, c+d
    fl, fh = test(q(l)), test(q(h))
    require(lt(fl, 0) and lt(0, fh), ('signs', l, h, fl, fh))
    proof = dict(endpoints=[str(l), str(h)], left=bounds(fl, 160), right=bounds(fh, 160))
    require(F(proof['left'][1]) < 0 < F(proof['right'][0]), 'lost sign')
    return hull(l, h), proof


def law(A, m):
    a, target = mp.mpf(A.a), mp.mpf(m.a)
    seed = propose(lambda z: mp_sums(a, z)[1]-target, -12, 5)

    def test(z):
        Z, T, _ = sums(A, z, 100)
        return T/Z-m

    z, proof = bracket(seed, test, 144)
    Z, _, w = sums(A, z, 100)
    return 1/Z, w/Z, proof


def wall(spec):
    iv.dps = GUARD
    name, order, x, price, center = spec
    if x is None:
        def eq(a, z):
            Z, m = mp_sums(a, z)
            return m-2, a-2+a*mp.log1p(-1/Z)
        seed = mp.findroot(eq, (mp.mpf(center), mp.mpf('1.9')))[0]
    else:
        seed = mp.mpf(center)
    signs = []

    def test(A):
        B, C, evidence = law(A, q(2) if x is None else A-q(x))
        signs.append(evidence)
        return (A-2 if x is None else q(price))-K(A, B+(order-1)*C)

    A, proof = bracket(seed, test, 132 if x is None else 13)
    p = 1-exp(-2/A)
    if x is None:
        require(lt('2.136491615066478', A) and lt(A, '2.136491615066678')
                and lt('.6078512845227158', p) and lt(p, '.6078512845227503'), name)
    return dict(name=name, r=order+1, x=x or 'A-2', threshold=price or 'A-2',
                A=bounds(A, tight=x is None), p=bounds(p, tight=x is None),
                threshold_minus_price=proof, mean_brackets=signs)


WALLS = [
    ('dagger', 1, None, None, '2.136491615066578'),
    ('supply r3', 2, '.16', '.4679', '2.853315891527418'),
    ('supply r2', 1, '.16', '.07942', '2.830890856785444'),
    ('creation .16', 1, '.16', '.08', '2.822409670532313'),
    ('creation .158', 1, '.158', '.079', '2.8324822699651397'),
    ('single mark', 1, '.138', '.138', '2.1270038356552723')]
DENSITIES = ['.15', '.30', '.50', '.60', 'p_dagger', 'p_0', '.70', '.80',
             '.85', '1-exp(-2)', '.90', '.95', '.98', '1-exp(-4)', '.99']


def benchmark(args):
    iv.dps = GUARD
    name, dagger = args
    specials = {'p_0': q('2.08'), '1-exp(-2)': q(1), '1-exp(-4)': q('.5'),
                '1-exp(-400/347)': q('1.735')}
    if name == 'p_dagger':
        A = hull(*dagger)
        p = 1-exp(-2/A)
    elif name in specials:
        A = specials[name]
        p = 1-exp(-2/A)
    else:
        p = q(name)
        A = -2/log(1-p)
    a = mp.mpf(A.a)

    def residual(z):
        Z, m = mp_sums(a, z)
        return m+a*(Z-1)*mp.log1p(-1/Z)

    def test(z):
        Z, T, _ = sums(A, z, 100)
        return T/Z + J(A, 1/Z)-A

    z, proof = bracket(propose(residual, -10, 5), test, 121)
    Z, T, _ = sums(A, z, 100)
    B = 1/Z
    xc = J(A, B)
    require(lt(0, xc) and lt(xc, A) and lt(xc, '.5') and lt(0, T/Z), name)
    freeze = None
    x1 = q(0)
    if lt(A, 1):
        t, freeze = bracket(propose(lambda t: -a*mp.log1p(-t)-t, '1e-6', '.999999'),
                            lambda t: K(A, t)-t, 121)
        x1 = A-1+t
        require(lt(0, t) and lt(t, 1) and lt(0, x1) and lt(x1, 1-A), name)
    else:
        require(lt(1, A) or name == '1-exp(-2)', name)
    require(lt(x1, xc), name)
    if name == '.50':
        require(lt('.0290543918664036185', xc) and lt(xc, '.0290543918664036187'), name)
    data = dict(p=p, A=A, x_c=xc, x_1=x1, Bcrit=B, Kcrit=K(A, B))
    result = {k: bounds(v, tight=k not in ('p', 'A')) for k, v in data.items()}
    # Represent terminating rational input parameters exactly.
    if name.startswith('.') or name in ('p_0', '1-exp(-400/347)'):
        key, value = (('p', name) if name.startswith('.') else
                      ('A', '2.08' if name == 'p_0' else '1.735'))
        n = F(value)*10**PLACES
        require(n.denominator == 1, key)
        result[key] = [fixed(n.numerator, PLACES)]*2
    return dict(density=name, critical_tilt=proof, freeze_t=freeze, **result)


# At fixed z the mean increases in A, and at fixed A it increases in z.
# In both cases the initial CDF decreases by monotone likelihood ratio.
@lru_cache(maxsize=8192)
def witness(A, m, direction):
    # Fixed precision seed search. The returned rational is checked from scratch.
    with mp.workdps(22):
        a = mp.mpf(A.numerator)/A.denominator
        target = mp.mpf(m.numerator)/m.denominator
        lo, hi = F(-8), F(4)
        for _ in range(34):
            mid = (lo+hi)/2
            z = mp.mpf(mid.numerator)/mid.denominator
            r, d = mp.exp(z-1/a), mp.exp(-2/a)
            w, v = mp.mpf(1), -target
            for i in range(1, 38):
                w *= r
                r *= d
                v += (i-target)*w
            if v < 0:
                lo = mid
            else:
                hi = mid
    z = (lo if direction < 0 else hi) + direction*F('1e-8')
    Z, T, _ = sums(q(A), q(z))
    require(lt(0, direction*(T-q(m)*Z)), ('tilt', A, m, z))
    return z


def upper(a, b, m, hints):
    z = witness(b, m, -1)
    hints.append(str(z))
    Z, _, w = sums(q(a), q(z))
    return 1/Z, (1+w)/Z


def deriv(a, b, l, h, hints, legacy):
    # In legacy mode the second coordinate is x, otherwise it is m.
    if legacy and b-a > F('.15'):
        return {}
    if legacy:
        l, h = a-h, b-l
    lo, hi = witness(b, l, -1), witness(a, h, 1)
    hints.extend([str(lo), str(hi)])
    A, m, z = hull(a, b), hull(l, h), hull(lo, hi)
    Z, _, U, W, _ = sums(A, z, order=3)
    B, E2, E3 = 1/Z, U/Z, W/Z
    # Variance lower bound from the positive central moment sum. This
    # avoids subtracting two large near-equal raw moments on wide boxes.
    vl = sum(q(max(F(0), l-i, i-h)**2)*exp(i*q(lo)-i*i/q(a))
             for i in range(int(l)-1, int(h)+3) if i >= 0)/Z
    V = hull(max(vl.a, (E2-m*m).a), E2-m*m)
    if not lt(0, V):
        return {}
    fx = A*B*m/(V*(1-B))
    if legacy:
        # J'(B) <= A/[2(1-B)^2] by the positive series.
        return {'0.99 - dJ(B)/dx': q('.99')-fx/(2*(1-B))}
    D3 = (E3-m*E2)/V
    fa = -log(1-B)+B*(m*D3-E2)/(A*(1-B))
    return {'0.99 - gx': q('.99')-fx, '0.99 - gA_fixed_m': q('.99')-fa,
            'variance': V}


def v61_margins(kind, a, b, l, h, hints):
    """Section 21.6 (three-branch cover on [1.735, 2.08]). All four covers include both endpoints.
    In the packed cover the second axis is t. Even on infeasible boxes
    the two terms are bounded separately, with t capped by B(A,.0843).
    """
    A = q(b)
    c = F('.0843')
    B, BC = upper(a, b, a-(c if kind == 'v61.packed' else h), hints)
    if kind == 'v61.packed':
        # x=J(t) gives shifted mean K(t)/t-1. L(t)/t increases from 1.
        # Use an exact dyadic lower bound for the mean witness search.
        mean = q(a)-1 if l == 0 else K(q(a), q(l))/q(l)-1
        m = dyadic(mean._mpi_[0])
        require(m > 0, 'packed shifted mean')
        v, _ = upper(a, b, m, hints)
        cap = min(q(h).b, B.b)
        return {'.9989 - K(t) - K(v)': q('.9989')-K(A, cap)-K(A, v)}
    if kind == 'v61.low':
        # x >= J(t), t <= B. K-J/2 increases in A,t by its positive
        # power series. For free t=B the shifted law is the conditional
        # law given j>=1, translated down by 1. Thus t+u=B+C.
        return {'.0843 - J(B)': q(c)-J(A, B),
                '.172 - K(B)': q('.172')-K(A, B),
                '.11 - B': q('.11')-B,
                '.094 - B': q('.094')-B,
                '.9989 - K(B+C)': q('.9989')-K(A, BC),
                '(10) margin - .37': q('.13')-K(A, B)+J(A, B)/2}
    if kind == 'v61.middle':
        return {'.251 - K2': q('.251')-K(A, B),
                'x - J(B)': q(l)-J(A, B),
                'x - J(B) - .00002': q(l)-J(A, B)-q('.00002')}
    if kind == 'v61.high':
        return {'.977 - K2': q('.977')-K(A, B),
                'x - .003 - K2': q(l)-q('.003')-K(A, B),
                'x - J(B)': q(l)-J(A, B),
                'x - J(B) - .00002': q(l)-J(A, B)-q('.00002')}
    raise ValueError(kind)


def margins(kind, a, b, l, h, hints):
    if kind.startswith('v61.'):
        return v61_margins(kind, a, b, l, h, hints)
    if kind.startswith('deriv') or kind == 'v5.unique':
        return deriv(a, b, l, h, hints, kind == 'v5.unique')
    A = q(b)
    if kind.endswith('.micro'):
        y = q('.66')/q(a) if kind.startswith(('v5', 'T5')) else q('.1')
        t = y*exp(q(h)/q(a))
        limit = {'T5.micro': '.94', 'v5.micro': '.898'}.get(kind, '1.10')
        j = J(A, t)
        return {limit+' - kappa - J': q(limit)-q(h)-j, '1 - J': 1-j}
    if kind == 'far.hazard':
        # t <= .075 implies m1 <= K(t)/t < 1.04 A. For the shifted
        # conditional law use an UPPER tilt, hence a LOWER zero mass.
        z = witness(a, F('1.04')*b-1, 1)
        hints.append(str(z))
        Z, _, _ = sums(A, q(z))
        return {'h1 - .08': 1/Z-q('.08')}
    B, BC = upper(a, b, a-h, hints)
    k3, k2 = ('.8419', '.6899') if kind.startswith('S8') else ('.7999', '.6599')
    if kind.endswith('.r3'):
        limit = '.4679' if kind.startswith('v5') else k3
        result = {limit+' - K(B+C)': q(limit)-K(A, BC)}
        if not kind.startswith('v5'):
            result['.075 - B'] = q('.075')-B
        return result
    if kind.endswith('.pack'):
        B1, _ = upper(a, b, a-1, hints)
        return {'.065 - J(B65)': q('.065')-J(A, B),
                k3+' - K(B65) - K(B1)': q(k3)-K(A, B)-K(A, B1)}
    if kind.endswith('.r2'):
        return {k2+' - g': q(k2)-K(A, B), 'x - .0006 - g': q(l)-q('.0006')-K(A, B)}
    if kind.startswith('example'):
        return {'.842 - .0001 - g': q('.8419')-K(A, B),
                'x - .0001 - g': q(l)-q('.0001')-K(A, B)}
    if kind == 'v5.clipped':
        c, _ = upper(a, b, a-h-1, hints)
        if not lt(B+c, 1):
            return {}
        return {'.4679 - K(B+Bshift)': q('.4679')-K(A, B+c)}
    if kind == 'v5.packfree':
        return {'x - .0001 - J(B)': q(l)-q('.0001')-J(A, B)}
    if kind in ('T5.supply', 'v5.supply'):
        beta = max(l, 1-h, F('.5'))/2
        caps = [F('.497')*l]
        if kind == 'T5.supply':
            caps.extend([(1+beta)/3-F('.004'), F('.468')])
        else:
            caps.append(F('.39'))
        target = '.0005' if kind == 'T5.supply' else '.0001'
        return {'kappa - '+target+' - g': q(min(caps))-q(target)-K(A, B)}
    raise ValueError(kind)


def cover(task):
    iv.dps = DPS
    kind, left, right, low, high = task
    if kind.startswith('example'):
        exact_A = -2/log(1-q(kind.split()[-1]))
        require(lt('1.45', exact_A) and lt(exact_A, '2.14'), kind)
        left, right = bounds(exact_A, 20)
    start = tuple(map(F, (left, right, low, high)))
    leaves, minima = [], {}
    area = F(0)

    def visit(a, b, l, h, depth):
        nonlocal area
        require(depth < 45, (kind, a, b, l, h))
        hints = []
        m = margins(kind, a, b, l, h, hints)
        if m and all(lt(0, v) for v in m.values()):
            lower = [bounds(v, 100)[0] for v in m.values()]
            for key, val in zip(m, lower):
                require(F(val) > 0, key)
                if key not in minima or F(val) < F(minima[key]):
                    minima[key] = val
            leaves.append([*[str(t) for t in (a, b, l, h)], hints, lower])
            area += (b-a)*((h-l) if low != high else 1)
            return
        # First three modes depend only on the high phase endpoint.
        if (kind.endswith(('.r3', '.pack', '.micro')) or kind in ('v5.clipped', 'v61.low')
                or b-a >= h-l):
            c = (a+b)/2
            visit(a, c, l, h, depth+1)
            visit(c, b, l, h, depth+1)
        else:
            c = (l+h)/2
            visit(a, b, l, c, depth+1)
            visit(a, b, c, h, depth+1)

    visit(*start, 0)
    a, b, l, h = start
    require(area == (b-a)*((h-l) if low != high else 1), kind)
    axis = 'x'
    if kind in ('far.hazard', 'v61.packed'):
        axis = 't'
    elif kind.startswith('deriv'):
        axis = 'm'
    elif kind.endswith('.micro'):
        axis = 'kappa'
    return dict(name=kind, second_axis=axis, domain=[left, right, low, high],
                measure=str(area), count=len(leaves), columns=list(minima),
                minimum_certified_slacks=minima, leaves=leaves)


def tasks():
    # First rectangle is exactly the one used for the strict boundary.
    yield 'deriv', '2', '2.14', '1.862', '2.14'
    yield 'deriv.extended', '2.14', '2.86', '1.862', '2.86'
    for s, a, b, c in [('S3', '2.1364', '2.86', '.138'), ('S8', '2.08', '2.14', '.148')]:
        yield s+'.r3', a, b, '0', c
        yield s+'.pack', a, b, '.065', '.065'
        yield s+'.r2', a, b, c, '1'
    yield 'far.hazard', '2.08', '2.86', '0', '.075'
    yield 'S3.micro', '2.1364', '2.86', '0', '.8'
    yield 'S8.micro', '1.45', '2.14', '0', '.842'
    yield 'example .70', None, None, '.4', '.8'
    yield 'example .74', None, None, '.5', '.6'
    yield 'T5.supply', '2.5', '2.86', '.26', '1'
    yield 'T5.micro', '2.5', '2.86', '0', '.468'
    for mode, l, h in [('r3', '0', '.16'), ('clipped', '0', '.04'),
                       ('packfree', '.04', '.16'), ('supply', '.16', '1'),
                       ('unique', '0', '.04'), ('micro', '0', '.468')]:
        yield 'v5.'+mode, '2.86', '13', l, h
    for mode, l, h in [('low', '0', '.0843'), ('middle', '.0843', '.27'),
                       ('high', '.27', '1'), ('packed', '0', '.11')]:
        yield 'v61.'+mode, '1.735', '2.08', l, h


def scalar_checks():
    """Every record is a strict comparison. Exact equalities use fractions."""
    iv.dps = DPS
    records = {}

    def check(key, lhs, rhs):
        a, b = q(lhs), q(rhs)
        require(key not in records and lt(a, b), (key, a, b))
        gap = bounds(b-a, 100)
        require(F(gap[0]) > 0, key)
        records[key] = dict(lhs=bounds(a, 100), rhs=bounds(b, 100), slack=gap)

    check('S3 constant switch gap', '.138', q('2.14')-2)
    check('S3 variable switch available', '.13', q('2.1364')-2)
    # Delta = A - A_dagger in (0, 2.138 - A_dagger].
    # Use c=A-2-.001 Delta and epsilon=.004 Delta on this segment.
    check('S3 c lower bound', '.13', q('.1364')-q('.001')*q('.0016'))
    check('S3 epsilon upper bound', q('.004')*q('.0016'), '.0005')
    check('S3 twice epsilon / Delta', 2*q('.004'), 1-q('.99')-q('.001'))
    check('S3 outer edge combined budget', q('.8')+q('.138'), '.94')
    check('S3 high gap', 0, q('2.1364')-2)
    check('S3 S8 allowance', '.0005', '.0006')
    for limit, budget in [('.7999', '.8'), ('.6599', '.66'), ('.8419', '.842'), ('.6899', '.69')]:
        check('supply '+budget, limit, budget)
    check('r >= 4 obstruction at half', 2/log(q(2)), 3)
    check('S8 all-phase mean minus one', '.079', q('2.08')-2)
    check('S8 r3 conditional gap', '.013', (q('2.08')-q('.148'))/q('.92')-1)
    # Uniform lower bound on Pr(j=2), giving E[j-1|j>=1] >= Pr(j=2)
    # on the entire individual-phase rectangle, even before imposing (5).
    zl = q(witness(F('2.14'), F('.45'), -1))
    zh = q(witness(F('1.45'), F('2.14'), 1))
    Z, _, _ = sums(q('2.14'), zh)
    check('S8 individual free residual gap via P2', '1e-8', exp(2*zl-4/q('1.45'))/Z)
    for s, a, k, v, inter in [('S3', '2.1364', '.8', '.687', '.374'),
                               ('S8', '1.45', '.842', '.55', '.10'),
                               ('S8 all', '2.08', '.842', '.667', '.334'),
                               ('T5', '2.5', '.468', '.829', '.6585'),
                               ('v5', '2.86', '.468', '.848', '.696')]:
        residue = exp(-q(k)/q(a))
        check(s+' residue', v, residue)
        check(s+' intersection', inter, 2*residue-1)
        check(s+' double tilt', exp(2/q(a)), 4 if a == '1.45' else 3)
    for s, a, k, threshold in [('S3', '2.1364', '.8', '1.13'), ('S8', '2.08', '.842', '1.148')]:
        check(s+' packed equality prefix', q('.13')/q(a), '.10')
        check(s+' low micro', '1.10', 2)
        check(s+' high micro', '1.10', threshold)
        check(s+' marked derivative and variance', k, 1)
        check(s+' packed a cost', 2*q('.065'), 1)
        check(s+' endpoint entropy', k, '.90')
    # A exp(j*k/A) is convex in A. Thus it also suffices to check both
    # endpoints with maximal k to sharpen the direct micro enclosures.
    for name, k, endpoints, target in [
            ('S3', '.8', ('2.1364', '2.86'), '.9981'),
            ('S8', '.842', ('1.45', '2.14'), '1.0091')]:
        for a in endpoints:
            check(name+' micro at '+a, q(k)+J(q(a), q('.1')*exp(q(k)/q(a))), target)
    check('upper width endpoint', '.90', 1)
    check('overlap gap d/t', q('1/20')/q('.9'), '3/32')
    check('overlap transitivity', '.25', 2*q('.75')-q('1.05'))
    check('overlap equivalence', '.75', 1-q('1/20'))
    check('sign selection', '.5', q('.75')/q('1.05'))

    # L(t)=-log(1-t). For y >= .1 and t <= .075, R(y) is bounded by
    # r + (1-r)L(t)/L(y), r >= all increment ratios after atom zero.
    L = lambda s: -log(1-q(s))
    check('far conditional mean/A', L('.075')/q('.075'), '1.04')
    r = q('1.04')*q('.08')/L('.08')
    check('far later increments', r, 1)
    check('far r3 all y>=.10', r+(1-r)*L('.075')/L('.10'), '.9999')
    check('far r2 all phases', 1-q('.13')/(2*q('2.86')), '.978')
    for p, xl in [('.70', '.4'), ('.74', '.5')]:
        check('far r2 example '+p, 1-q(xl)/(2*q('2.14')), '.91')
    # For all q>0 the near ratio is a convex combination of these two.
    check('near intercept slack', q('.025')+1+q('.06'), '1.10')
    check('near slope slack', '3.5', '3.51')
    check('near log moment constant', log(q(2)), 1)
    check('near delta', exp(q(-10)), '.10')
    den = 10*q('.871')
    check('near R at zero', (q('1.10')+q('.126'))/den, '.141')
    check('near R at infinity', (q('3.51')+12*q('.126'))/den, '.577')
    check('marked budget', q('.29')+2*q('.018')+q('.004'), '1/3')
    check('marked threshold', 2, 7*q('.29'))
    check('light column', 1-2*(1-q('.1')/2), '-.89')
    check('intermediate gamma', '.00009', q('.001')*q('.1'))
    check('intermediate defects', '.00001', q('.018')*q('.001'))
    check('heavy counts', '.997', q('.999')-q('.001'))
    check('heavy binomial', q('.002')*log(exp(q(1))*q('1.001')/q('.002')), '.025')
    check('Jensen share', q('.501')/4, '.126')
    check('Jensen M', q('.126')/exp(q(1)), '.047')
    check('factorial series', '.047', '.06')
    require(F('.997')-F('.126') == F('.871'), 'heavy coefficient')

    for s, av, top, cost, column, macro, poly, micro in [
            ('T5', '2.5', '2.86', '3.486', '.401', '1.73', '1.2449', '.916524'),
            ('v5', '2.86', '13', '3.2', '.36', '1.9', '1.14', '.898')]:
        def test(label, left, right):
            check(s+' '+label, left, right)
        a, k = q(av), q('.468')
        y = q('.66')/a
        test('micro corner', k+J(a, y*exp(k/a)), micro)
        test('micro threshold', micro, '1.26' if s == 'T5' else '1.16')
        test('y0', y, '.265' if s == 'T5' else '.24')
        test('macro log at left A', '1.309' if s == 'T5' else '1.31', 2*a*(1-y)*log(1-y)**2/y)
        test('macro polynomial', poly, q('1.32')*(1-y)*(1+y/2)**2)
        test('macro through half', '1.002', poly)
        test('macro large', macro, a*log(q(2)))
        test('macro large threshold', q('1.001')*(1+q('.0001')/(2*log(q(2))))**2, macro)
        test('macro moment', iv.sqrt(80/(q('1.001')*a/2)), 10)
        test('near moment range', 8/a, 10)
        test('near log', log(1+exp(q('16.016')/a)+q('.0001')), '6.409' if s=='T5' else 7)
        test('near constant', q('1.085')+6/a, cost)
        test('near choices', 1/a, column)
        test('near column sum', q(cost)+q(column)+7*q('.126')-40*q('.871'), -20)
        w = exp(-iv.pi**2*a)
        norm = 1-2*w/(1-w)
        test('Fourier denominator', 0, norm)
        test('Fourier ratio', 4*w, 1)
        test('Fourier curvature', 8*iv.pi**2*a*w/(1-4*w)/norm, '.001')
        fft = q(top)/2*(8*iv.pi**2*w/(1-4*w)/norm+(4*iv.pi*w/(1-w)**2/norm)**2)
        test('Fourier including squared derivative', fft, '2.18e-9' if s=='T5' else '.001')
    check('v5 macro at half', '2.7', 2*q('2.86')*log(q(2))**2)
    check('v5 phase max', '.5', 1-exp(-2/q('2.86')))
    check('v5 transfer low', 3*q('.468')-1+q('.0159'), '.42')
    check('v5 transfer high', 3*q('.39')-1, '.25')
    check('v5 low empty gap', 0, q('2.86')-2-q('.16'))
    check('T5 high empty gap', '.49', q('2.5')-2)
    require(F('2.5')-2 == F('.5'), 'T5 endpoint gap')
    require((1-2*F('.497'))*F('.26') == F('.00156'), 'T5 creation')
    require(3*F('.004') == F('.012'), 'T5 transfer')
    require(F('1.085')+6/F('2.5') == F('3.485'), 'T5 leading constant')
    require(F('3.486')+F('.401')+7*F('.126')-40*F('.871') == F('-30.071'),
            'T5 heavy sum')
    check('T5 log moment cap', '6.409', 7)
    check('T5 passing degree', '.474', '.48')
    check('T5 creation vs zero', 2*q('.497')*q('.26')-q('.26'), 0)
    check('v5 creation vs zero', 2*q('.497')*q('.16')-q('.16'), 0)
    check('v5 r3 creation', 2*q('.468'), 1)
    check('v5 y0 vs near boundary', '.24', 1-exp(q(-40)))
    check('T5 beta floor', 3*q('.004'), '.25')
    check('T5 creation saving', '.00155', (1-2*q('.497'))*q('.26'))
    check('T5 supply stronger', '.0001', '.0005')
    check('v5 T5 price', '.468', '.474')
    check('v5 T5 double price', 2*q('.468'), 1)
    check('v5 T5 high slope', 2*q('.497'), 1)
    check('v5 T5 pin removal', q('.48')+q('.49'), 1)
    check('v5 T5 factorial', 2*q('.49'), 1)
    check('v5 T5 Jensen', '.482', '.485')
    check('v5 T5 intermediate tail', '.485', '.49')
    # For H>=6 both H*b and H^4*b decrease termwise by logarithmic
    # differentiation. nu <= .00098/H, and 2H nu <= .00196.
    a = q(12)
    old = q('1.04')*sum(exp(-(a-i)**2/a) for i in range(3))/iv.sqrt(iv.pi*a)
    check('large A log derivative', q('3.5')/a+4/a**2, 1)
    check('large A supply linear', 6*old/q('.00098'), '.300')
    check('large A supply quartic', 6**4*old, '.064')
    check('large A count bound', q('1.01')*q('.301'), '.31')
    check('large A price', q('.00196')/(1-q('.00098')/6), '.002')
    check('large A derivative', '.002', 1)
    check('large A transfer', '.004', '.25')
    check('large A residue', '.999', 1-q('.00098')/6)
    check('large A double price', q('.00392')/(1-2*q('.00098')/6), '.004')
    check('small mark exponent at h=3', 2-3, 0)
    check('medium boundary quadratic', q('.85')**2-q('.85'), 0)
    check('large classes disjoint', 1, 2*q('.85'))
    check('Hoeffding exceptional log power', 0, 4-2)
    check('sparse upper end low', '.148', 1)
    check('incidence tail vs both Jensen powers', '.85', '.89')
    v61_scalars(lambda name, lhs, rhs: check('v61 '+name, lhs, rhs))
    return records


def v61_scalars(check):
    """Scalar consequences of the four three-branch covers on [1.735, 2.08], and extra power gaps."""
    require(2/F('1.735') == F(400, 347), 'density identity')
    a, b, c = q('1.735'), q('2.08'), q('.0843')
    low, mid, top = q('.9993'), q('.26'), q('.98')
    check('residue', '.56', exp(-1/a))
    check('micro J', J(b, q('.11')/q('.56')), '.25')
    check('low t via price', '.172', K(a, q('.11')))
    check('minimum mean positive', 0, a-1)
    require(F('1.735')-1 == F('.735'), 'minimum mean')
    check('packed conditional mean positive', 0, a-c-1)
    check('packed shifted mean positive', 0, a-1)
    # For r=2 use P_m, for r=3 use the shifted conditional P_{m/(1-t)-1}.
    # E[j-1 | j>=1] in either law dominates its unconditional mass at 2.
    check('residual mean range lower', '.65', a-c-1)
    check('residual shifted mean range upper', b/(1-q('.11'))-1, b)
    amin, amax = F('1.735'), F('2.08')
    zl = q(witness(amax, F('.65'), -1))
    zh = q(witness(amin, amax, 1))
    Z, _, _ = sums(b, zh)
    check('residual cap gap via P2', '.003', exp(2*zl-4/a)/Z)
    # P2 §2: decreasing prefix increment ratios, with linear interpolation
    # below the concave majorant. m1 <= K(t)/t (limit A at t=0).
    L = lambda t: -log(1-q(t))
    check('far m1/A', L('.094')/q('.094'), '1.051')
    z = q(witness(amin, amax*F('1.051')-1, 1))
    Z, _, _ = sums(b, z)
    check('far conditional hazard h1', '.16', 1/Z)
    ratio = q('1.051')*q('.16')/L('.16')
    check('far later increments', ratio, 1)
    check('far low y>=.11', ratio+(1-ratio)*L('.094')/L('.11'), '.995')
    check('far middle and high', 1-q('.00002')/b, '.999991')
    check('middle intersection P2', '.72', 2*exp(-mid/a)-1)
    check('all intersections for nondegree', '.1', 2*exp(-1/a)-1)
    check('low price reserve', '.9989', low)
    check('middle price reserve', '.251', mid)
    check('high capped reserve', '.977', top)
    check('high linear reserve', '.001', '.003')
    check('high lower price', 0, q('.27')-q('.001'))
    check('high below low budget', top, low)
    check('middle below low budget', mid, low)
    # K(nu)=kappa identically. Positive fraction reserve at the worst
    # allowed price follows from exp(-price/A) - exp(-kappa/A).
    for name, gap in [('low', low-q('.9989')), ('middle', mid-q('.251')),
                      ('high linear', q('.003')-q('.001')), ('high capped', top-q('.977'))]:
        check(name+' cutoff fraction reserve', '.0001', q('.56')*gap/b)
    check('endpoint dense fraction low', '.977', low)
    check('packed (10) x', c, '1/3')
    check('packed (10) K(t)', '.172', 1)
    check('packed (10) cutoff, noise and variance', low, 1)
    check('packed a layer', c, (1-c)/2)
    check('packed transfer', '.169', (1-c)/2)
    check('transfer vs width', '.169', '1/4')
    check('transfer low', low+2*c-1, '.169')
    require(F('.9993')+2*F('.0843')-1 == F('.1679'), 'low transfer')
    check('transfer high', top+1-2, 0)
    check('endpoint entropy', low, '.9998')
    check('endpoint entropy vs greedy', '.9998', 1)
    # Earlier packed regimes: S8 and S3 pack cover the first range,
    # v5.packfree and v5.clipped the second. For large A use B(1)<.31 nu.
    check('earlier packed K(t)', q('.13')/(1-q('.13')/b), '.14')
    for name, amin, xmax, price, cutoff in [
            ('P2', '2.08', '.065', '.14', '.842'),
            ('v5', '2.86', '.04', '.468', '.468'),
            ('large A', '13', '.002', '.002', '.002')]:
        check(name+' packed phase', xmax, '1/3')
        check(name+' packed mean', 1+q(xmax), amin)
        check(name+' packed price vs scale', price, '.5')
        check(name+' packed cutoff', cutoff, 1)
    check('large A packed fraction', 2*q('.31'), 1)
    eta = q('.000001')
    for branch, gap in [('low', 1-low), ('high', q('.001'))]:
        check(branch+' greedy 50 eta', 50*eta, gap)
        check(branch+' pair degree with eta/3', eta/3, gap)
        check(branch+' dense transfer eta', eta, gap)
        check(branch+' initial incident eta/3', low+eta/3, '.9994')
        check(branch+' initial sparse eta/3', c+eta/3, '.086')
    require(1-F('.9993') == F('.0007'), 'minimum gap')
    check('added exceptional pairs', '.9995', '.9998')
    check('test 3 survival', '.9995', 1)
    check('independent creations and density correction', '.9996', 1)
    check('Jensen total', '.9996', '.9997')
    check('first factorial split', 2*q('.0001'), 1)
    check('second factorial per mass', '.9998', 1)
    check('incidence exponent', '.9999', 2*q('.99996')-1)
    check('incidence exception vs Jensen', '.9997', '.9999')
    check('middle hits vs cap', '.31', '.4')
    check('middle full class count', 0, '.02')
    check('middle collision and list factorial', 2*q('.02'), 1)
    check('middle Markov first', '.27', '.285')
    check('middle Markov second', '.285', '.30')
    check('middle passing', '.30', '.31')
    check('middle initial vs passing', '.28', '.31')
    check('middle Jensen', '.31', '.32')
    check('middle factorial', 2*q('.4'), 1)
    check('middle incidence tolerance', '.9', 1)
    check('middle large mark', mid-c, '.18')
    check('middle worst exponential', '.18', '.19')
    check('middle exponential vs series', '.19', '.22')
    check('middle series vs Jensen', '.22', '.32')
    check('middle incidence vs Jensen', '.32', 2*q('.9')-1)
    check('middle mixed factor P3 and d-1 mark', mid-c-1, 0)
    check('middle ordinary and integrated mixed power', -c, 0)
    check('middle removal mass', '.4', 1)
    check('middle a-label cap', '.32', '.4')


def v61_ledger():
    """The 50 rows of ref_expo.py. All functions are affine between cuts.
    Use exact rational maxima, then certify signs again at 100 iv digits.
    """
    iv.dps = DPS
    errors = {}
    cuts = {'low': ['0', '.0843'], 'high': ['.27', '.981', '1'],
            'middle': ['.0843', '.26', '.27']}
    require(F('.981')-F('.001') == F('.98'), 'high kink')
    for name, r in [('low', 3), ('high', 2)]:
        def terms(x):
            k = F('.9993') if r == 3 else min(x-F('.001'), F('.98'))
            u = r-1+x
            sparse = 1+x if r == 3 else x
            return {
                'pair degree b_e': 1-u+k+max(u-2, 0),
                'test 3 and P_l': 1+k-u,
                'initial incident': k-F('.9994'),
                'first envelope dense below d': 1+2*k-r-x,
                'first envelope sparse': sparse+1+k-r-x,
                'other envelopes large vs .9994': 2+2*k-r-x-F('.9994'),
                'exceptional outsiders': k-1,
                'single large mark': 2+k-r-x,
                'macro-in-g': k+F('.25')-u,
                'transfer sparse exception vs 1/4': k+(2*x-1 if r == 3 else x-2)-F('.25')}
        rows = [terms(F(x)) for x in cuts[name]]
        for key in rows[0]:
            errors[name+' '+key] = max(row[key] for row in rows)

    al, lam, gam, eta = map(F, ['.9996', '.09', '.000003', '.000001'])
    def chain(*vals):
        xs = list(map(F, vals))
        return max(a-b for a, b in zip(xs, xs[1:]))
    errors.update({
        'heavy exceptions': 2*lam-1,
        'heavy main': lam+gam-1,
        'heavy h errors': -2+2*lam+al,
        'light main': -1+al+gam,
        'light h errors': -2+2*al,
        'exceptional pair suppression': F('.9998')-1,
        'pins at first split': F('.0001')+al-1,
        'intermediate pins rate': al-1,
        'incidence tolerance': F('.99996')-1,
        'Jensen vs incidence exception': F('.9997')-(2*F('.99996')-1),
        'Jensen vs second split tail': F('.9997')-F('.9998'),
        '2 eta vs gamma': 2*eta-gam,
        'Markov chain': chain('.9993', '.9994', '.9995', '.9996'),
        'sparse chain': chain('.0843', '.086', '.088', '.09')})
    k, degree, hits, size = map(F, ['.26', '.31', '.4', '.02'])
    def worst(f):
        return max(f(F(x)) for x in cuts['middle'])
    errors.update({
        'middle replacement': 2*degree-1,
        'middle d-1 component': k-1,
        'middle small components': worst(lambda x: 1+x-2),
        'middle other envelopes': worst(lambda x: max(x,k)-F('.28')),
        'middle new hits': size+degree-1,
        'middle lost hits': size+hits-1,
        'middle defect in U': 1+degree-2,
        'middle list main': worst(lambda x: -x),
        'middle list exceptional': worst(lambda x: -x-1+2*k),
        'middle single large mark vs .22': worst(lambda x: k-x)-F('.22'),
        'middle pins': hits+degree-1,
        'middle Jensen vs tail': F('.32')-hits,
        'middle series and Jensen vs incidence': max(F('.22'), F('.32'))-(2*F('.9')-1),
        'middle a sets': worst(lambda x: x)-F('.32'),
        'middle transfer': worst(lambda x: 3*x-1),
        'middle macro-in-g': worst(lambda x: k+F('.25')-1-x)})
    require(len(errors) == 50, 'V61 ledger size')
    for key, val in errors.items():
        require(val < 0 and lt(val, 0), (key, val))
    require(max(errors.values()) == -F('1e-6'), 'V61 tightest power')
    require(errors['high first envelope dense below d'] == -F('.021') and
            errors['high other envelopes large vs .9994'] == -F('.0204'),
            'high envelope maxima at x=.981')
    return dict(unit='exponent of n, ignoring o(1), exact rational maxima',
                phase_cuts=cuts, negative_upper_bounds={k: str(v) for k, v in errors.items()})


def exponent_ledger(extended):
    """Exact linear endpoints. On r2 write d=x-kappa>0. On r3 put
    d=1-kappa, so (u-2)_+ + log_n P_l = -d on either branch.
    We allow eta <= min(.0001,d/100), a sufficient choice.
    """
    vals = ('.842 .69 .148 .843 .149 .845 .151 .846 .152 .85 .153 .85'
            if extended else '.8 .66 .138 .804 .143 .808 .147 .81 .15 .84 .151 .82')
    k, high, c, init, si, row, sr, total, sparse, suppress, avg, jensen = map(F, vals.split())
    eta = F('.0001')
    pin, heavy = 1-total, 1-sparse
    scale = F('.25')
    # Each expression is a worst upper exponent after deducting the
    # target power. No grid of phases, no assumed uniform lower bound on d.
    errors = {
        'initial incident vs test': k+eta/3-init,
        'initial sparse vs test': c+eta/3-si,
        'initial to row total': init-row,
        'initial to row sparse': si-sr,
        'row to passing total': row-total,
        'row to passing sparse': sr-sparse,
        'exceptional pair increases': row-suppress,
        'suppression loss': suppress-1,
        'test 3 survival': row-1,
        'typical b_e divided exponent by d': -1+F(1,300),
        'greedy mD/T divided exponent by d': -1+F(1,300),
        'greedy 50 eta divided by d minus 1': F(50,100)-1,
        'dense losses exponent divided by d': -1+F(1,100),
        'dense averaged sum': 2*eta-avg,
        'sparse averaged sum': sparse-avg,
        'light derivative': avg-pin,
        'heavy derivative': total-heavy,
        'multi-edge creations': total-1,
        'two-row density correction': total-1,
        'env1 small dense': k-1,
        'env1 small sparse': c-1,
        'env1 sparse large r3 b': k-1,
        'env1 sparse large r3 a': k-2,
        'env1 sparse large r2 a': high-1,
        'env1 dense <= d_cap-1 r3': 2*k-2,
        # 1+2*k-2-x = k-1-(x-k) on r2
        'env1 dense <= d_cap-1 r2': high-1,
        'full class ordinary r3': k-1,
        'full class ordinary r2 exponent divided by d': F(-1),
        'exceptional outsiders before P_l': k-1,
        'env23 dense large vs kappa r3': k-1,
        'env23 dense large vs kappa r2 exponent divided by d': F(-1),
        'env23 sparse small vs initial': c-si,
        'env23 dense small vs initial': k-init,
        'single mark r3': k-1,
        'single mark r2 exponent divided by d': F(-1),
        'transfer reference middle': k-1,
        'transfer low ordering x vs k': c-k,
        'transfer low vs 1/4': k+2*c-1-scale,
        'transfer high vs zero': high-1,
        'incidence exponent .89 vs transposition': F('.89')-(2*F('.95')-1),
        'Jensen power vs incidence': jensen-F('.89'),
        'Jensen power vs large mass': jensen-F('.86'),
        'passing vs Jensen power': total-jensen,
        'repaired pins': F('.1')-pin,
        'repaired factorial': 2*F('.1')-1,
        'regime 2 factorial per mass': F('.86')-1,
        'regime 2 pin per mass': -pin,
        'packed b2 variance relative to 1-x': k-1,
        'packed integrated large common': k-1,
        'endpoint entropy loss': k-F('.90'),
    }
    if extended:
        errors.update({
            'individual r2 dense <= d_cap-1': k-1,
            'individual r2 sparse large': k-1,
            'individual r2 transfer vs zero': k-1,
            'all-phase r2 single mark': -F('.0005')})
    for key, value in errors.items():
        require(value < 0 and lt(value, 0), (key, value))
    require(F('.4')-pin > 0, 'expected obstruction')
    require(pin == F('.154' if extended else '.19'), 'pin rate')
    require(heavy == F('.848' if extended else '.85'), 'heavy rate')
    require(k+2*c-1 == F('.138' if extended else '.076'), 'transfer')
    return dict(unit='exponent of n, ignoring o(1), exact rationals',
                pin_decay=str(pin), heavy_decay=str(heavy),
                transfer=str(k+2*c-1), rejected_pin_exponent_at_0_4=str(F('.4')-pin),
                negative_upper_bounds={key: str(value) for key, value in errors.items()})


def extra_points():
    iv.dps = GUARD
    A = q('2.83')
    B, C, evidence = law(A, A-q('.158'))
    k2, k3 = K(A, B), K(A, B+C)
    require(lt('.079', k2) and lt('.468', k3), 'old choices fail')
    return dict(A_2_83_x_0_158=dict(K2=bounds(k2, tight=True), K3=bounds(k3, tight=True),
                                      mean=evidence),
                empty_threshold_p_by_r={str(r): bounds(1-exp(q(-2)/r), tight=True)
                                        for r in (2, 3, 4)},
                fixed_switch_p=bounds(1-exp(-2/q('2.14')), tight=True),
                T5_p=bounds(1-exp(q('-.8')), tight=True))


def audit(receipt):
    """Check the exported strings independently of the recursive box builder."""
    unit = F(1, 10**PLACES)
    for row in receipt['benchmarks'] + [receipt['endpoint']]:
        for field in ('p', 'A', 'x_c', 'x_1', 'Bcrit', 'Kcrit'):
            l, h = map(F, row[field])
            require(0 <= h-l <= unit, (field, row['density']))
        for root in (row['critical_tilt'], row['freeze_t']):
            if root:
                a, b = map(F, root['endpoints'])
                require(0 < b-a <= unit and F(root['left'][1]) < 0 < F(root['right'][0]),
                        ('root bracket', row['density']))
    for name, expected in [('S3', 50), ('S8', 54), ('V61', 50)]:
        values = receipt['exponents'][name]['negative_upper_bounds']
        require(len(values) == expected and max(map(F, values.values())) < 0, name)
    require(receipt['p_v61'] == receipt['endpoint']['p'] and
            F(receipt['endpoint']['x_c'][1]) < F('.0843'), 'endpoint')
    require(receipt['total_leaves'] == sum(len(o['leaves']) for o in receipt['covers']),
            'box count')
    for k, obj in receipt['scalars'].items():
        require(F(obj['lhs'][1]) < F(obj['rhs'][0]) and F(obj['slack'][0]) > 0, k)
    for obj in receipt['covers']:
        name, leaves = obj['name'], obj['leaves']
        left, right, low, high = map(F, obj['domain'])
        require(len(leaves) == obj['count'], name)
        cuts, boxes = {left, right}, []
        for a, b, l, h, _, slacks in leaves:
            a, b, l, h = map(F, (a, b, l, h))
            require(left <= a < b <= right and low <= l <= h <= high, name)
            require((l == h) == (low == high), name)
            require(len(slacks) == len(obj['columns']) and min(map(F, slacks)) > 0, name)
            cuts.update((a, b))
            boxes.append((a, b, l, h))
        for i, key in enumerate(obj['columns']):
            require(min(F(t[-1][i]) for t in leaves) ==
                    F(obj['minimum_certified_slacks'][key]), key)
        # On each open A slab, sorted vertical sections must tile exactly.
        # All boxes are closed, so the cuts themselves are covered too.
        cuts = sorted(cuts)
        for x, y in zip(cuts, cuts[1:]):
            spans = sorted((l, h) for a, b, l, h in boxes if a <= x and y <= b)
            require(len(spans) == 1 if low == high else len(spans) > 0, name)
            cursor = low
            for l, h in spans:
                require(cursor == l, ('gap or overlap', name, x, y))
                cursor = h
            require(cursor == high, name)


def main():
    require(mpmath.__version__ == '1.3.0', 'use mpmath==1.3.0')
    workers = max(1, int(os.environ.get('IV_WORKERS', '2')))
    with get_context('spawn').Pool(workers) as pool:
        walls = pool.map(wall, WALLS, chunksize=1)
        dagger = walls[0]['threshold_minus_price']['endpoints']
        rows = pool.map(benchmark, [(n, dagger) for n in DENSITIES+['1-exp(-400/347)']],
                        chunksize=1)
        endpoint = rows.pop()
        covers = pool.map(cover, list(tasks()), chunksize=1)
    require(len(rows) == 15 and len(covers) == 25 and
            [c['name'] for c in covers] == [t[0] for t in tasks()], 'inventory')
    require(rows[4]['p'] == walls[0]['p'] and rows[4]['A'] == walls[0]['A'], 'dagger')
    scalars = scalar_checks()
    ledger = {'S3': exponent_ledger(False), 'S8': exponent_ledger(True), 'V61': v61_ledger()}
    receipt = dict(
        status='PASS',
        arithmetic=dict(mpmath=mpmath.__version__, iv_dps=DPS, root_iv_dps=GUARD,
                        decimal_places=PLACES, moments_N=40, roots_N=100),
        conventions=dict(intervals='[lower,upper] closed, exact decimal strings',
                         roots='critical tilt: E j + J(1/Z) - A; freeze: K(t)-t; mean: E j - m',
                         x_1='zero for A >= 1 (no lower forbidden interval)',
                         leaves='[Alo,Ahi,lo,hi,tilt_witnesses,slack_lower_bounds] in columns order',
                         tilt='lower except second derivative witness and far.hazard (upper)',
                         packed='v61.packed hints are for B(.0843) and v=P_{K(t)/t-1}(0), respectively',
                         margin='(10) margin = (1-x)/2 - (K(t)-x)',
                         measure='area, or A-length for fixed second coordinate',
                         scalar='lhs < rhs; slack encloses rhs-lhs',
                         d='r2: x-kappa > 0, r3: 1-kappa > 0; eta < min(.0001,d/100)'),
        A_dagger=walls[0]['A'], p_dagger=walls[0]['p'], p_0=rows[5]['p'],
        p_v61=endpoint['p'], endpoint=endpoint,
        benchmarks=rows, crossings=walls, additional=extra_points(),
        covers=covers, total_leaves=sum(c['count'] for c in covers),
        scalars=scalars, exponents=ledger)
    audit(receipt)
    receipt['audit'] = 'PASS: exact slab tiling, positive decimal slacks, benchmark signs and widths, negative exponents'
    json.dump(receipt, sys.stdout, indent=2, allow_nan=False)
    print()


if __name__ == '__main__':
    main()
