#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Interval certificate for the all-density numerics of version 6.2.

Run    python3 -B verify_v62_allp_100d_iv.py > certificate_v62_allp_100d.json
Needs  Python 3.9+ and mpmath 1.3.0. Reads no files. IV_WORKERS sets the pool size.

Every accepted inequality is an outward-rounded mpmath.iv comparison or exact
rational arithmetic. Ordinary mp arithmetic only proposes witnesses, which are
then checked from scratch. The output has no timings or machine data.

Notation. A = 2H = -2/log(1-p), I(t) = t + (1-t)log(1-t), J(t) = A I(t)/t,
K(t) = -A log(1-t). For a tilt z the law on j >= 0 has weights
w_j = exp(jz - j^2/A), sum Z, mean m = T/Z and zero mass B = 1/Z. Put
    phi(Z) = (Z-1) log(Z/(Z-1)),   F(A,z) = m - A phi(Z) = m + J(B) - A.
A critical tilt is a zero of F, and then x_c = J(B) and K(B) = m/(Z-1).

Facts used by the covers, each with its short proof.
 (a) w_{i+j} = w_i w_j exp(-2ij/A), so Z^2 - Z - T = sum_{i,j>=1}(w_i w_j - w_{i+j})
     > 0 and m < Z-1. Hence F < 0 wherever K(B) >= 1, and K(B) < 1 at EVERY
     critical tilt, for every A > 0. The covers make this quantitative.
 (b) Z and m increase in A and in z (monotone likelihood ratio) and phi increases.
     So on [a,b] x [y,z]:  m(a,y) - b phi(Z(b,z)) <= F <= m(b,z) - a phi(Z(a,y)).
 (c) K - 2J = A sum_{k>=2} t^k (k-1)/(k(k+1)) >= 0, so x_c <= K(B)/2.
 (d) Shared fractions zb in [0,t], zl in [0,u] have exponent
     E = I(zb+zl) - (x zb + (1+x) zl)/A, which is convex. It is 0 at (0,0) and
     (t/A)(J(t)-x) <= 0 at (t,0). Let v, g, Z' be the zero mass, mean and sum of
     the law conditioned on j >= 1 and shifted down by one. Then
       -A E(t,u)/(1-t) = v (A phi(Z') - g) + (1-v)(K(t) - t(1+g)),
     whose second term is >= 0. So F < 0 at the shifted tilt gives E(t,u) < 0,
     hence J(u) <= J(t+u) < 1+x and E(0,u) < 0. By convexity E < 0 on the whole
     rectangle except at (0,0) and, in the packed phase, at (t,0). The shifted
     tilt is z - 2/A in the free phase, and at most z_c - 2/A in the packed one.
 (e) With r = -log(1-t): x = A(1 - r/(e^r - 1)), concave in r, so x increases in A
     at fixed K(t) = A r.
One input is taken from the paper: the critical tilt z_c is unique for each A.
It is used only to read F > 0 at a tilt as an upper bound for z_c, and to pass from
the certified strip to the thin remaining collar below z_c.
"""
from fractions import Fraction as Q
from functools import lru_cache
from multiprocessing import get_context
import json
import os
import sys
import time

import mpmath
from mpmath import iv, mp

DPS, GUARD, PLACES = 115, 150, 112
iv.dps, mp.dps = DPS, 30
exp, log = iv.exp, iv.log


def require(test, detail):
    if test is not True:
        raise ArithmeticError(str(detail))


def q(x):
    if isinstance(x, iv.mpf):
        return x
    r = Q(x)
    return iv.mpf(r.numerator)/iv.mpf(r.denominator)


def lo(x):
    return iv.mpf(q(x).a)


def hi(x):
    return iv.mpf(q(x).b)


def hull(a, b):
    return iv.mpf([q(a).a, q(b).b])


def lt(a, b):
    return bool(q(a).b < q(b).a)


def dyadic(t):
    sign, mantissa, exponent, bits = t
    require(bits >= 0, 'nonfinite endpoint')
    return (-1 if sign else 1)*Q(int(mantissa))*Q(2)**int(exponent)


def ends(v):
    return tuple(map(dyadic, q(v)._mpi_))


def fixed(n, places):
    s = str(abs(n)).zfill(places+1)
    return ('-' if n < 0 else '')+s[:-places]+'.'+s[-places:]


def bounds(v, places=PLACES):
    """Decimal enclosure, rounded outwards in integer arithmetic."""
    l, h = ends(v)
    s = 10**places
    out = [fixed(l*s//1, places), fixed(-(-h*s//1), places)]
    require(Q(out[0]) <= l <= h <= Q(out[1]), 'export')
    return out


def below(v, places=30):
    return bounds(v, places)[0]


def root_export(v):
    out = bounds(v)
    require(Q(out[1])-Q(out[0]) <= Q(1, 10**110), ('root width', out))
    return out


def fr(x):
    return Q(x.numerator, x.denominator) if isinstance(x, Q) else Q(x)


def num(x):
    x = fr(x)
    return mp.mpf(x.numerator)/x.denominator


def rat(x, bits=40):
    """Dyadic rational near an mp proposal."""
    return Q(int(mp.floor(x*mp.mpf(2)**bits)), 2**bits)


def K(A, t):
    require(lt(t, 1), 'K domain')
    return -A*log(1-t)


def J(A, t):
    require(lt(0, t), 'J domain')
    return A-(1-t)*K(A, t)/t


def Ifun(t):
    return t+(1-t)*log(1-t)


def phi(Z):
    require(lt(1, Z), 'phi domain')
    return (Z-1)*log(Z/(Z-1))


def sums(A, z, digits=30):
    """Z, sum j w_j and w_1. Past the cut, j w_j falls at least geometrically
    with ratio below 1/2, so both tails are at most twice their first term."""
    ratio, step = exp(z-1/A), exp(-2/A)
    w1 = w = ratio
    Z, T, j = 1+w, w, 1
    small = iv.mpf(10)**(-digits)
    while True:
        ratio *= step
        first = w*ratio
        j += 1
        if lt(ratio*step*q(Q(j+1, j)), Q(1, 2)) and lt(first*j, small):
            return Z+hull(0, 2*first), T+hull(0, 2*j*first), w1
        w = first
        Z += w
        T += j*w
        require(j < 5000, 'tail')


def mp_sums(a, z):
    r, d = mp.exp(z-1/a), mp.exp(-2/a)
    w = Z = mp.mpf(1)
    T, j = mp.mpf(0), 0
    while True:
        w *= r
        r *= d
        j += 1
        Z += w
        T += j*w
        if r < 0.5 and w*j < mp.eps:
            return Z, T/Z


def mp_F(a, z):
    Z, m = mp_sums(a, z)
    return m+a*(Z-1)*mp.log1p(-1/Z)


def bisect(f, a, b, steps):
    a, b = mp.mpf(a), mp.mpf(b)
    for _ in range(steps):
        c = (a+b)/2
        if f(c) < 0:
            a = c
        else:
            b = c
    return (a+b)/2


def refine(f, a, b):
    """High precision proposal: bisection, then secant."""
    with mp.workdps(30):
        c = bisect(f, a, b, 40)
    mp.dps = GUARD+15
    d = mp.mpf(10)**-9*max(1, abs(c))
    r = mp.findroot(f, (c-d, c+d), tol=mp.mpf(10)**(-2*GUARD+10), verify=False)
    mp.dps = 30
    return r


def bracket(seed, test, relative=False):
    """Strict sign change on seed(1 +- 10^-117) or seed +- 10^-117."""
    with mp.workdps(GUARD+15):
        c = dyadic(mp.mpf(seed)._mpf_)
    d = Q(1, 10**117)*(abs(c) if relative else 1)
    l, h = q(c-d), q(c+d)
    require(lt(test(l), 0) and lt(0, test(h)), ('signs', mp.nstr(seed, 20)))
    return hull(l, h)


def find_tilt(A, target):
    """Tilt with the prescribed mean."""
    a = mp.make_mpf(A._mpi_[0])
    b = mp.make_mpf(target._mpi_[0])
    z = refine(lambda y: mp_sums(a, y)[1]-b, -60, 60)

    def test(y):
        Z, T, _ = sums(A, y, 145)
        return T/Z-target
    return bracket(z, test)


def find_critical(A):
    a = mp.make_mpf(A._mpi_[0])
    # F < 0 far to the left, so start where K(B) = 1.
    Zs = 1/(1-mp.exp(-1/a))
    left = bisect(lambda y: mp_sums(a, y)[0]-Zs, -60, 60, 60)
    z = refine(lambda y: mp_F(a, y), left, left+30)

    def test(y):
        Z, T, _ = sums(A, y, 145)
        return T/Z-A*phi(Z)
    return bracket(z, test)


# ---------------------------------------------------------------- densities
SPECIAL = {'p_0 = 1-exp(-2/2.08)': '2.08', 'p_1 = 1-exp(-400/347)': '1.735',
           '1-exp(-2)': '1', '1-exp(-4)': '1/2'}
DENSITIES = ['0.05', '0.10', '0.20', '0.30', '0.40', '0.50', '0.60',
             'p_0 = 1-exp(-2/2.08)', '0.65', 'p_1 = 1-exp(-400/347)', '0.70',
             '0.75', '0.80', '0.85', '1-exp(-2)', '0.88', '0.90', '0.93',
             '0.95', '0.97', '0.98', '1-exp(-4)', '0.985', '0.99', '0.993',
             '0.995']


def density(name):
    if name in SPECIAL:
        A = q(SPECIAL[name])
        return A, 1-exp(-2/A), Q(SPECIAL[name])
    return -2/log(1-q(name)), q(name), None


def freezing(A):
    a = mp.make_mpf(A._mpi_[0])
    t = refine(lambda s: -a*mp.log1p(-s)-s, mp.mpf(10)**-6, 1-mp.mpf(10)**-12)
    return bracket(t, lambda s: K(A, s)-s)


def roots(name):
    iv.dps = GUARD
    A, p, exact = density(name)
    Z, T, _ = sums(A, find_critical(A), 145)
    B = 1/Z
    xc, Kc = J(A, B), K(A, B)
    out = dict(density=name, p=bounds(p), A=bounds(A), x_c=root_export(xc),
               zero_mass_at_x_c=bounds(B), price_at_x_c=bounds(Kc),
               x_minus=None)
    slack = {'x_c': xc, '1/2 - x_c': q(Q(1, 2))-xc, 'A - x_c': A-xc,
             '1 - K(B(x_c))': 1-Kc, '1 + x_c - K(B(x_c))': 1+xc-Kc}
    if lt(A, 1):
        xm = A-1+freezing(A)
        out['x_minus'] = root_export(xm)
        slack.update({'x_minus': xm, '3/10 - x_minus': q(Q(3, 10))-xm,
                      'x_c - x_minus': xc-xm})
    else:
        require(exact == 1 or lt(1, A), name)
    for key, val in slack.items():
        require(lt(0, val), (name, key))
    out['slacks_lower'] = {k: below(v) for k, v in slack.items()}
    iv.dps = DPS
    return out


# ---------------------------------------------------- criticality, all A
class Fail(Exception):
    pass


@lru_cache(maxsize=4096)
def corner(A, z):
    Z, T, _ = sums(q(A), q(z), 20)
    return Z, T/Z, phi(Z)


class Minima(dict):
    def note(self, key, val):
        if not lt(0, val):
            raise Fail(key)
        v = lo(val)
        if key not in self or v.a < self[key].a:
            self[key] = v

    def merge(self, other):
        for k, v in other.items():
            self.note(k, v)

    def export(self):
        return {k: below(v) for k, v in sorted(self.items())}


def strip_cell(a, b):
    """All A in [a,b]. F < 0 at every tilt up to top, F > 0 at top + 2/A.
    So top < z_c < top + 2/A, and K(B) at top is a ceiling for K(B(x_c))."""
    mid = num((a+b)/2)
    one = lambda y: mp_sums(num(b), y)[0]-1/(1-mp.exp(-1/num(a)))
    z0 = rat(bisect(one, -40, 40, 50), 20)-Q(1, 2**12)
    zc = bisect(lambda y: mp_F(mid, y), num(z0), num(z0)+20, 50)
    top = rat(zc-min((zc-num(z0))/8, 1/mid), 20)
    if top <= z0:
        raise Fail('order')
    low, record = Minima(), []
    Z, _, _ = corner(b, z0)
    low.note('K(B) - 1 at strip bottom', q(a)*log(Z/(Z-1))-1)
    _, m, _ = corner(a, top+2/b)
    _, _, f = corner(b, top+2/a)
    low.note('F(top + 2/A)', m-q(b)*f)
    Z, _, _ = corner(a, top)
    ceiling = q(b)*log(Z/(Z-1))
    low.note('1 - price ceiling', 1-ceiling)
    low.note('1/2 - ceiling/2', q(Q(1, 2))-ceiling/2)

    def visit(y, z, depth):
        _, m, _ = corner(b, z)
        _, _, f = corner(a, y)
        if lt(m, q(a)*f):
            low.note('-F on strip', q(a)*f-m)
            low.note('free phase x', q(a)-m)
            low.note('free phase 1 + x', 1+q(a)-m)
            record.append(str(z))
            return
        if depth == 7:
            raise Fail('strip')
        c = (y+z)/2
        visit(y, c, depth+1)
        visit(c, z, depth+1)

    visit(z0, top, 0)
    # Packed phase in the coordinate K(t), which is at most the ceiling.
    cap = rat(mp.make_mpf(ceiling._mpi_[1]), 30)+Q(1, 2**30)
    n = 8
    for i in range(n):
        k0, k1 = cap*Q(i, n), cap*Q(i+1, n)
        x = q(0)
        if i:
            r = q(k0/a)
            x = q(a)*(1-r/(exp(r)-1))
        low.note('packed phase 1 + x - K(t)', 1+x-q(k1))
        low.note('packed phase 1 - K(t)', 1-q(k1))
    row = dict(A=[str(a), str(b)], bottom=str(z0), tilt_breaks=record,
               price_ceiling=bounds(ceiling, 30)[1])
    return low, [row], len(record), n


def scaled_cell(a, b):
    """Small A, with e = exp(-1/A) and tilts indexed by s = Z-1.
    Bounds: s(1-s e^2) <= w_1 <= s and Z^2-Z-T >= w_1^2(1-e^2).
    At s = e(1+th e), 1-K(B) = A[log(1+th e) - log(1+s)], and
    -F/s = (Z^2-Z-T)/(Zs) - (1-K(B)). All tests are divided by e."""
    th = 1+Q(3, 4)/b
    el, eh = exp(-1/q(a)), exp(-1/q(b))
    sl, sh = el*(1+q(th)*el), eh*(1+q(th)*eh)
    up = q(b)*(log(1+q(th)*el)/el-(1+q(th)*el)*log(1+sh)/sh)
    dn = q(a)*(log(1+q(th)*eh)/eh-(1+q(th)*eh)*log(1+sl)/sl)
    gain = (1-sh*eh**2)**2*(1-eh**2)/(1+sh)
    low = Minima()
    # Covers all s/e in [1, 1+th e]. Below that K(B) >= 1 and fact (a) applies.
    low.note('-F/(s e) on strip', gain-up)
    low.note('(1 - price ceiling)/e', dn)
    # s = 3e lies above the critical tilt since m >= s/(1+s).
    s = 3*eh
    low.note('F(3e)/s', q(a)*log(q(3))-q(b)*log(1+s)-s/(1+s))
    low.note('shifted K - 1', 2-q(b)*log(q(3))+q(b)*log(1-3*eh**5))
    ceiling = 1-dn*el
    low.note('1 - price ceiling', 1-ceiling)
    low.note('1/2 - ceiling/2', q(Q(1, 2))-ceiling/2)
    low.note('packed phase 1 + x - K(t)', 1-ceiling)
    low.note('packed phase 1 - K(t)', 1-ceiling)
    row = dict(A=[str(a), str(b)], theta=str(th),
               price_ceiling=bounds(ceiling, 30)[1])
    return low, [row], 1, 1


def criticality(task):
    kind, a, b = task[0], Q(task[1]), Q(task[2])
    cell = strip_cell if kind == 'strip' else scaled_cell
    low, rows, boxes, packed, length = Minima(), [], 0, 0, Q(0)
    # A fixed start grid keeps the price ceilings close to the true prices.
    n0 = 4 if kind == 'strip' else 8
    stack = [(a+(b-a)*Q(i, n0), a+(b-a)*Q(i+1, n0), 0) for i in range(n0)][::-1]
    while stack:
        l, h, depth = stack.pop()
        try:
            m, r, n, k = cell(l, h)
        except Fail as e:
            require(depth < 14, (kind, l, h, str(e)))
            c = (l+h)/2
            stack += [(c, h, depth+1), (l, c, depth+1)]
            continue
        low.merge(m)
        rows += r
        boxes += n
        packed += k
        length += h-l
    require(length == b-a, 'cover length')
    return dict(kind=kind, A=[str(a), str(b)], A_cells=len(rows),
                tilt_boxes=boxes, packed_boxes=packed,
                minimum_certified_slacks=low.export(), cells=rows)


SCALED = ['1/20', '1/10', '1/5', '2/5']
STRIP = ['2/5', '217/500', '1/2', '3/5', '7/10', '4/5', '9/10', '1', '6/5',
         '7/5', '8/5', '439/250', '2', '5/2', '3', '4', '5', '13/2', '8', '10',
         '12', '14', '16', '18', '20']
# [217/500, 439/250] contains [2H(0.99), 2H(0.68)].
DENSE = (Q(217, 500), Q(439, 250))


# ----------------------------------------------- fraction rectangle, points
RECTANGLES = [('0.70', '0.05', 'packed'), ('0.70', '0.5', 'free'),
              ('0.80', '0.1', 'packed'), ('0.80', '0.5', 'free'),
              ('0.85', '0.1', 'packed'), ('0.85', '0.9', 'free'),
              ('1-exp(-2)', '0.1', 'packed'), ('1-exp(-2)', '0.95', 'free'),
              ('0.90', '0.15', 'packed'), ('0.90', '0.5', 'free'),
              ('0.95', '0.255', 'packed'), ('0.95', '0.4', 'free'),
              ('0.99', '0.2974', 'packed'), ('0.99', '0.4', 'free')]


def rectangle(task):
    """Convexity puts the maximum over a cell at a vertex, so strict signs at
    the grid nodes settle every cell that avoids the zero corners."""
    name, xs, phase = task
    A, _, _ = density(name)
    x, m = q(xs), A-q(xs)
    Z, _, w1 = sums(A, find_tilt_cover(A, m), 60)
    B = 1/Z
    if phase == 'free':
        require(lt(J(A, B), x), 'phase')
        t, u = B, w1/Z
    else:
        require(lt(x, J(A, B)), 'phase')
        a, y = mp.make_mpf(A._mpi_[0]), num(xs)
        s = bisect(lambda r: a-(1-r)*(-a*mp.log1p(-r))/r-y, mp.mpf(10)**-9,
                   1-mp.mpf(10)**-12, 90)
        s, d = dyadic(s._mpf_), Q(1, 10**24)
        require(lt(J(A, q(s-d)), x) and lt(x, J(A, q(s+d))), 't bracket')
        t = hull(s-d, s+d)
        g = m/(1-t)-1
        require(lt(0, g), 'conditional gap')
        Z, _, _ = sums(A, find_tilt_cover(A, g), 60)
        u = (1-t)/Z
    n, low, zeros = 16, Minima(), 0
    for i in range(n+1):
        for j in range(n+1):
            if j == 0 and (i == 0 or (i == n and phase == 'packed')):
                zeros += 1
                continue
            zb, zl = t*i/n, u*j/n
            low.note('-E at nodes', (x*zb+(1+x)*zl)/A-Ifun(zb+zl))
    kt = K(A, t)
    mark = 1+x-(kt if phase == 'packed' else 0)
    low.note('minus large-mark exponent', mark)
    out = dict(density=name, x=xs, phase=phase, t=bounds(t, 18), u=bounds(u, 18),
               K_t=bounds(kt, 18), K_t_minus_x=bounds(kt-x, 18),
               large_mark_exponent=bounds(-mark, 18), cells=n*n-zeros,
               nodes=(n+1)**2-zeros, minimum_certified_slacks=low.export())
    if phase == 'packed':
        require(lt(kt-x, 1), 'packed price')
    return out


def find_tilt_cover(A, target):
    a, b = (mp.make_mpf(v._mpi_[0]) for v in (A, target))
    z = dyadic(bisect(lambda y: mp_sums(a, y)[1]-b, -120, 60, 95)._mpf_)
    for k in (22, 20, 18):
        d = Q(1, 10**k)
        ok = True
        for sign in (-1, 1):
            Z, T, _ = sums(A, q(z+sign*d), 60)
            ok = ok and lt(0, sign*(T/Z-target))
        if ok:
            return hull(z-d, z+d)
    raise ArithmeticError('tilt bracket')


# --------------------------------------------------------------- jammed phase
def ell_inverse(h, direction):
    """Rational r with r/(1-exp(-r)) at most (at least) h."""
    if h == 1:
        return Q(0)
    f = num(h)
    r = bisect(lambda s: s/(1-mp.exp(-s))-f, mp.mpf(10)**-12, f+1, 70)
    r = rat(r*(1+direction*mp.mpf(2)**-24), 60)
    v = q(r)/(1-exp(-q(r)))
    require(lt(v, h) if direction < 0 else lt(h, v), 'ell witness')
    return r


def series(t, first, term):
    """Lower bound for a positive power series from its first terms."""
    s, power = q(0), q(1)
    for k in range(first, first+14):
        s += power*q(term(k))
        power *= t
    return s


def jammed_box(a, b, l, h, interior):
    """gamma = K(t)-x = c(1-A), c in [l,h], so 1-A-gamma = (1-c)(1-A) and
    r/(1-exp(-r)) = 1-c+c/A for r = -log(1-t). J increases in A and in t."""
    rl = ell_inverse(1-l+l/b, -1)
    rh = ell_inverse(1-h+h/a, 1)
    tl, th = 1-exp(-q(rl)), 1-exp(-q(rh))
    xh = J(q(b), th) if rh else q(0)
    # Also x = t(A+gamma)-gamma.
    alt = th*q(b+h*(1-b))-q(l*(1-b))
    xh = xh if xh.b < alt.b else alt
    x_t = q(a)*series(tl, 1, lambda k: Q(1, k*(k+1)))
    g_t2 = q(a)*series(tl, 2, lambda k: Q(k-1, k*(k+1)))
    low = Minima()
    low.note('1 - 3x', 1-3*xh)
    if not lt(Q(1, 20), 1-3*xh):
        raise Fail('refine')
    low.note('1 - 2x', 1-2*xh)
    low.note('1 + x - K(t)', 1-q(h*(1-a)))
    if not interior:
        low.note('x/t', x_t)
        low.note('(gamma - x)/t^2', g_t2)
        low.note('(1 - A - gamma)/(1 - c)', q(1-b))
        return low
    # eta <= M/100 and eps <= eta/10 with M = min(x, gamma, 1-2x, 1-A-gamma).
    x, g = lo(x_t*tl), q(l*(1-b))
    low.note('x', x)
    low.note('gamma - x', g_t2*tl**2)
    low.note('1 - A - gamma', q((1-h)*(1-b)))
    low.note('gamma - 6 eta', g*q('0.94'))
    low.note('x - eta - eps', x*q('0.989'))
    low.note('1 - 2x - eta', (1-2*xh)*q('0.99'))
    for name, c1, c2 in [('1 - eta/2 - max(1-x+eps, A-x)', '0.994', '0.995'),
                         ('1 - eta - max(1-x+eps, A-x)', '0.989', '0.99')]:
        low.note(name, x*q(c1))
        low.note(name, q(1-b)+x*q(c2))
    low.note('gamma - 2 eta - eps', g*q('0.979'))
    return low


def jammed(task):
    kind = task[0]
    a, b, l, h = map(Q, task[1:])
    low, leaves, area = Minima(), [], Q(0)
    # A fixed start grid keeps the reported slacks close to the true ones.
    n, k = 24, 4
    stack = [(a+(b-a)*Q(j, k), a+(b-a)*Q(j+1, k), l+(h-l)*Q(i, n), l+(h-l)*Q(i+1, n), 0)
             for j in range(k) for i in range(n)][::-1]
    while stack:
        a0, b0, l0, h0, depth = stack.pop()
        try:
            m = jammed_box(a0, b0, l0, h0, kind == 'interior')
        except Fail as e:
            require(depth < 24, (kind, a0, b0, l0, h0, str(e)))
            # Alternate relative widths of A and c.
            if (b0-a0)/a0 >= h0-l0:
                c = (a0+b0)/2
                stack += [(c, b0, l0, h0, depth+1), (a0, c, l0, h0, depth+1)]
            else:
                c = (l0+h0)/2
                stack += [(a0, b0, c, h0, depth+1), (a0, b0, l0, c, depth+1)]
            continue
        low.merge(m)
        leaves.append([str(v) for v in (a0, b0, l0, h0)])
        area += (b0-a0)*(h0-l0)
    require(area == (b-a)*(h-l), 'cover area')
    return dict(kind=kind, domain=list(task[1:]), boxes=len(leaves),
                minimum_certified_slacks=low.export(), leaves=leaves)


JAM_A = ['1/20', '1/10', '3/20', '1/5', '3/10', '2/5', '1/2', '3/5', '7/10',
         '4/5', '9/10', '49/50', '99/100']


def lower_edge(_):
    """x_- = (1-(1+v)exp(-v))/v with A = (1-exp(-v))/v, v > 0. So x_- < 3/10 iff
    G(v) = 3v/10 + (1+v)exp(-v) - 1 > 0. For v <= 1/2 use (1+v)exp(-v) >= 1-v^2/2.
    For v >= 10/3 it is clear. The rest is covered, splitting monotone terms."""
    require(Q(3, 10)-Q(1, 4) > 0, 'small v')
    low, breaks = Minima(), []
    stack = [(Q(1, 2), Q(10, 3), 0)]
    while stack:
        l, h, depth = stack.pop()
        v = q(3*l/10)+(1+q(h))*exp(-q(h))-1
        if lt(0, v):
            low.note('G(v)', v)
            breaks.append(str(h))
            continue
        require(depth < 20, 'lower edge')
        c = (l+h)/2
        stack += [(c, h, depth+1), (l, c, depth+1)]
    return dict(domain=['1/2', '10/3'], boxes=len(breaks), breaks=breaks,
                minimum_certified_slacks=low.export())


# ------------------------------------------------------------- left endpoint
ENDPOINT_A = ['1.735', '2.885', '12']
ENDPOINT_L = [3, 8, 30, 100, 250, 10000]
REGIMES = [('mu_a = 1/log log n', 'loglog', None), ('mu_a = 1', 'c', '0'),
           ('mu_a = L^(1/4)', 'c', '1/4'), ('mu_a = L^(1/2)', 'c', '1/2'),
           ('mu_a = L', 'c', '1'), ('mu_a = L^2', 'c', '2'),
           ('mu_a = L^5', 'c', '5'), ('log mu_a = L^(1/2)', 'root', None)]


def endpoint(task):
    """L = log n. Leading finite-boundary variables: d = e^2 mu_a A L, P = A L.
    Root y of y/2 = log(e d/y). Multiplier beta/g = 1 + log(P/y)/(1+y/2)."""
    a, (name, kind, c) = task
    iv.dps = GUARD
    rows = []
    for k in ENDPOINT_L:
        if kind == 'root' and k > 250:
            continue
        lnL = k*log(q(10))
        logmu = {'loglog': lambda: -log(lnL), 'c': lambda: q(c)*lnL,
                 'root': lambda: exp(lnL/2)}[kind]()
        lnP = log(q(a))+lnL
        rhs = 2+2*(2+logmu+lnP)

        def test(y):
            return y+2*log(y)-rhs
        b = mp.make_mpf(rhs._mpi_[0])
        y = bracket(refine_log(b), test, True)
        rel = ends(y)
        require((rel[1]-rel[0])/rel[0] <= Q(1, 10**116), 'relative width')
        mult = 1+(lnP-log(y))/(1+y/2)
        require(lt(1, mult) and lt(mult, Q(21, 10)), (name, k))
        limit = 1+1/(1+q(c)) if kind == 'c' else q(2 if kind == 'loglog' else 1)
        gap = abs(mult-limit)
        row = dict(L='10^%d' % k, multiplier=bounds(mult),
                   limit=bounds(limit, 30), distance_upper=bounds(gap, 30)[1])
        if kind == 'root':
            row['root_relative_width_upper'] = '10^-116'
            row['log_root'] = bounds(log(y))
        else:
            row['root'] = root_export(y)
        rows.append(row)
        last = gap
    # The last scale is closest to the limit.
    require(lt(last, Q(1, 100)), (name, 'limit'))
    iv.dps = DPS
    return dict(A=a, regime=name, scales=rows)


def refine_log(b):
    mp.dps = GUARD+15
    y = b
    for _ in range(4):
        y = max(b-2*mp.log(y), mp.mpf(1)/2)
    for _ in range(12):
        y -= (y+2*mp.log(y)-b)/(1+2/y)
    mp.dps = 30
    return y


def endpoint_cover(task):
    """Uniform convergence for mu_a = L^c, c in the interval, log L = 10^4:
    |beta/g - 1 - 1/(1+c)| < 1/100. The root increases in c."""
    a, left, right = task
    lnL, lnP = q(10**4), log(q(a))+10**4
    cache = {}

    def root(c, direction):
        if (c, direction) not in cache:
            rhs = 2+2*(2+q(c)*lnL+lnP)
            b = mp.make_mpf(rhs._mpi_[0])
            y = b
            for _ in range(8):
                y = b-2*mp.log(y)
            r = rat(y, 40)+direction*Q(1, 10**6)
            require(lt(0, direction*(q(r)+2*log(q(r))-rhs)), 'root side')
            cache[c, direction] = r
        return cache[c, direction]

    low, breaks = Minima(), []
    stack = [(Q(left), Q(right), 0)]
    while stack:
        l, h, depth = stack.pop()
        yl, yh = q(root(l, -1)), q(root(h, 1))
        top = 1+(lnP-log(yl))/(1+yl/2)
        bot = 1+(lnP-log(yh))/(1+yh/2)
        s1 = q(Q(1, 100))-(top-1-1/(1+q(h)))
        s2 = q(Q(1, 100))-(1+1/(1+q(l))-bot)
        if lt(0, s1) and lt(0, s2):
            low.note('1/100 - upper deviation', s1)
            low.note('1/100 - lower deviation', s2)
            breaks.append(str(h))
            continue
        require(depth < 24, 'endpoint cover')
        c = (l+h)/2
        stack += [(c, h, depth+1), (l, c, depth+1)]
    return dict(A=a, c=[left, right], log_L='10000', boxes=len(breaks),
                breaks=breaks, minimum_certified_slacks=low.export())


# --------------------------------------------------------------------- driver
def job(task):
    iv.dps, mp.dps = DPS, 30
    return globals()[task[0]](task[1])


def tasks():
    out = [('roots', n) for n in DENSITIES]
    out += [('criticality', ('scaled', a, b)) for a, b in zip(SCALED, SCALED[1:])]
    out += [('criticality', ('strip', a, b)) for a, b in zip(STRIP, STRIP[1:])]
    out += [('rectangle', r) for r in RECTANGLES]
    for kind, l, h in [('closed', '0', '1'), ('interior', '1/20', '19/20')]:
        out += [('jammed', (kind, a, b, l, h)) for a, b in zip(JAM_A, JAM_A[1:])]
    out += [('lower_edge', None)]
    out += [('endpoint', (a, r)) for a in ENDPOINT_A for r in REGIMES]
    out += [('endpoint_cover', (a, '0', '10')) for a in ENDPOINT_A]
    return out


def lowest(parts):
    out = {}
    for part in parts:
        for k, v in part['minimum_certified_slacks'].items():
            if k not in out or Q(v) < Q(out[k]):
                out[k] = v
    return out


def main():
    require(mpmath.__version__ == '1.3.0', 'use mpmath 1.3.0')
    start = time.time()
    todo = tasks()
    workers = int(os.environ.get('IV_WORKERS') or min(8, os.cpu_count() or 1))
    if workers > 1:
        with get_context('spawn').Pool(workers) as pool:
            done = pool.map(job, todo, chunksize=1)
    else:
        done = [job(t) for t in todo]
    got = {}
    for (name, _), result in zip(todo, done):
        got.setdefault(name, []).append(result)
    crit, jam = got['criticality'], got['jammed']
    require(Q(crit[0]['A'][0]) == Q(1, 20) and Q(crit[-1]['A'][1]) == 20
            and all(u['A'][1] == v['A'][0] for u, v in zip(crit, crit[1:])), 'A range')
    dense = [c for c in crit if DENSE[0] <= Q(c['A'][0]) and Q(c['A'][1]) <= DENSE[1]]
    # The band contains the densities 0.68 to 0.99.
    require(lt(q(DENSE[0]), -2/log(1-q('0.99')))
            and lt(-2/log(1-q('0.68')), q(DENSE[1])), 'dense band')
    require(lt('1.097', q(rect_price(got['rectangle']))), 'free price example')
    boxes = {
        'criticality_tilt_boxes': sum(c['tilt_boxes'] for c in crit),
        'packed_phase_boxes': sum(c['packed_boxes'] for c in crit),
        'fraction_rectangle_cells': sum(r['cells'] for r in got['rectangle']),
        'jammed_boxes': sum(j['boxes'] for j in jam),
        'lower_edge_boxes': got['lower_edge'][0]['boxes'],
        'endpoint_boxes': sum(e['boxes'] for e in got['endpoint_cover'])}
    scalars = {
        'density_slacks': sum(len(r['slacks_lower']) for r in got['roots']),
        'phase_roots': sum(1+(r['x_minus'] is not None) for r in got['roots']),
        'endpoint_roots': sum(len(e['scales']) for e in got['endpoint']),
        'fraction_rectangle_nodes': sum(r['nodes'] for r in got['rectangle'])}
    cert = dict(
        status='PASS',
        title='All-density numerical certificate, version 6.2',
        arithmetic=dict(library='mpmath.iv 1.3.0', cover_digits=DPS,
                        root_digits=GUARD, exported_places=PLACES),
        input_from_paper='uniqueness of the critical tilt for each A',
        totals=dict(closed_boxes=boxes, closed_boxes_total=sum(boxes.values()),
                    scalar_checks=scalars,
                    scalar_checks_total=sum(scalars.values())),
        phase_roots=got['roots'],
        criticality_cover=dict(
            A=['1/20', '20'], p='1-exp(-1/10) to 1-exp(-40)',
            minimum_certified_slacks=lowest(crit),
            dense_band=dict(A=[str(v) for v in DENSE], contains_p=['0.68', '0.99'],
                            tilt_boxes=sum(c['tilt_boxes'] for c in dense),
                            packed_boxes=sum(c['packed_boxes'] for c in dense),
                            minimum_certified_slacks=lowest(dense)),
            parts=crit),
        fraction_rectangles=got['rectangle'],
        free_phase_note='K(t)-x < 1 is a packed-phase bound. It fails in the free '
                        'phase, for example at p=0.85, x=0.9, where the '
                        'large-mark exponent is -1-x.',
        jammed_cover={k: dict(
            A=['1/20', '99/100'],
            minimum_certified_slacks=lowest([j for j in jam if j['kind'] == k]),
            parts=[j for j in jam if j['kind'] == k]) for k in ('closed', 'interior')},
        lower_edge_all_A=got['lower_edge'][0],
        left_endpoint=dict(
            model='d = e^2 mu_a A L, P = A L (leading order)',
            points=got['endpoint'], uniform_cover=got['endpoint_cover']))
    json.dump(cert, sys.stdout, indent=1, sort_keys=True)
    sys.stdout.write('\n')
    print('PASS: %d closed boxes, %d scalar checks, %.1f s, %d workers' % (
        sum(boxes.values()), sum(scalars.values()), time.time()-start, workers),
        file=sys.stderr)


def rect_price(rows):
    return next(r['K_t_minus_x'][0] for r in rows
                if (r['density'], r['x']) == ('0.85', '0.9'))


if __name__ == '__main__':
    main()
