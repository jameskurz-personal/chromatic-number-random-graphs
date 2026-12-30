#!/usr/bin/env python3
"""Deterministic finite checks for Sections 31--33 (right-endpoint collapse window,
Lambert-W tree-martingale variance, diverging-D component repair, critical A=1 excess,
and phase-boundary score expansions). Python standard library only.
Run: python3 -B -W error scripts/verify_v7_boundaries.py
"""
from math import exp, log, log1p, e, isclose
from decimal import Decimal as Z, localcontext
from math import factorial

if not __debug__:
    raise RuntimeError("run with assertions enabled")

def root(f, lo, hi):
    assert f(lo) <= 0 <= f(hi), (lo, hi, f(lo), f(hi))
    for _ in range(90):
        mid = (lo+hi)/2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2

def J(A,t):
    if t == 0: return 0.
    if t == 1: return A
    if t < .001:
        return A*sum(t**i/(i*(i+1)) for i in range(1,10))
    return A*(1+(1-t)*log1p(-t)/t)

def K(A,t):
    return -A*log1p(-t)

def jam(A):
    if A >= 1: return 0., 0.
    t = root(lambda s: -A*log1p(-s)/s-1 if s else A-1, 0., 1-1e-15)
    assert abs(K(A,t)-t)<2e-12 and abs(J(A,t)-(A-1+t))<2e-12
    assert 0 < 1-t < A and 0 < J(A,t) < min(.30,1-A)
    return J(A,t), t

def tilted(A,z):
    w = [exp(i*z-i*i/A) for i in range(120)]
    return sum(i*v for i,v in enumerate(w))/sum(w), 1/sum(w)

def crossing(A):
    def diff(z):
        m,B = tilted(A,z)
        return J(A,B) + m - A
    z = root(diff,-18,10)
    m,B = tilted(A,z)
    x = A-m
    assert abs(J(A,B)-x)<1e-12 and K(A,B)<1
    assert jam(A)[0]<x<min(.5,A)
    return x

def phases():
    print(' p            A             x_minus       x_c           t_minus')
    for A in (2/log(2),1.735,1.1,1.,2/log(10),.7,.5,.25,.15):
        xm,t = jam(A)
        xc = crossing(A)
        print(' '.join('%13.10f'%v for v in (1-exp(-2/A),A,xm,xc,t)))
        if abs(A-2/log(2))<1e-10: assert abs(xc-.0290543918665)<1e-12
        if abs(A-2/log(10))<1e-10: assert abs(xm-.11936095595)<1e-10
        for i in range(1,100):
            v = i/100
            x = J(A,v)
            assert K(A,v)>2*x and abs(K(A,v)-x-(K(A,v)/v-A))<1e-13
            assert (1+x-K(A,v)>A)==(v<t)
    for s in (.01,.001,.0001):
        x,t=jam(1-s)
        assert abs(t-(2*s-2*s*s/3))<s**3
        assert abs(x-s+2*s*s/3)<s**3
    assert all(K(1,i/1000)>i/1000 for i in range(1,1000))
    # Prefix slack in the two exposed dense layers at the right endpoint.
    for A in (1.001,1.1,1.735,2/log(2),4.,8.):
        z=root(lambda z:tilted(A,z)[0]-(A-1),-20,10)
        B=tilted(A,z)[1]
        U=B*exp(z-1/A)
        assert J(A,B)<1 and J(A,B+U)*(B+U)<B+2*U
    # The lower and upper contacts in the high-density regime.
    for A in (2/log(10),.5,.25):
        x,t=jam(A)
        m=1-t
        rate=lambda y:(1-y)*log1p(-y)+(m*y-max(0.,y-t))/A
        assert abs(rate(t))<1e-11
        assert all(rate(i/1000)<0 for i in range(1,1000))
        assert abs(1+x-K(A,t)-A)<1e-12
    print('Critical merger checked. Half-density c at D=e:',2*log(2/log(2))-1)

def tree():
    for D in (0.,.2,1.,2.,e,3.,5.):
        w=root(lambda x:x-exp(-D*x),0.,1.)
        y=0.
        for _ in range(5000): y=exp(-D*y)
        if D<e: assert abs(w-y)<1e-10
        if D>e: assert exp(-D*y)-y>.1
        if D<=e:
            def joint(t):
                if t==1: return w
                return root(lambda z:z-w*w*exp(t*D*z),0.,w)
            n=1000
            val=sum(joint((i+.5)/n) for i in range(n))/n
            assert w*w-1e-10 <= val <= w+1e-10
            # Integrate with t=ln(z/w^2)/(D z).
            exact=1. if D==0 else (log(1/w)-.5*log(1/w)**2)/D
            assert abs(val-exact)<.00002
            print('D=%.8f  w=%.9f  variance=%.9f  D*packing fraction=%.9f'%
                  (D,w,exact,D*w+.5*(D*w)**2))
        else: print('D=%.1f  alternating bounds %.8f %.8f'%(D,y,exp(-D*y)))

def scales():
    # The orders are too large for floating-point n. Work with L.
    # Log falling-factorial corrections are < 2 r^2 exp(-L) for these trials.
    with localcontext() as ctx:
        ctx.prec=43
        for A in (Z(2)/Z(2).ln(), Z(1), Z(2)/Z(10).ln()):
            for r in (400,1600,6400):
                R=Z(r)
                fac=Z(factorial(r)).ln()
                C=fac+R*(R-1)/A
                for c in (Z(-2),Z(0),Z(3)):
                    L=C/(R-1)
                    for _ in range(12): L=(C-2*L.ln()-c)/(R-1)
                    y=R*L-C
                    assert abs(L-y-2*L.ln()-c)<Z('1e-33')
                    ld=y+2*R.ln()-L
                    up=y+L-(R+1).ln()-2*R/A
                    assert up < -L.ln().ln() and y > -L.ln().ln()
                    assert abs(ld-2*A.ln()+c)<16*L.ln()/L
                    assert abs(up+L.ln()-A.ln()+2+c)<30*L.ln()/L
                    if A==1:
                        score=y+R.ln()-L+2*(R-1)+(R-1).ln()-L-(R-1)+1
                        assert abs(score-ld+L.ln()-1)<30*L.ln()/L
                # Crossing for the SAME physical label size r, which becomes b.
                L=(C+(R+1).ln()+2*R/A)/(R+1)
                for _ in range(12):
                    L=(C+(R+1).ln()+2*R/A-L.ln().ln())/(R+1)
                y=R*L-C
                yp=y+L-(R+1).ln()-2*R/A
                assert abs(yp+L.ln().ln())<Z('1e-33')
                ld=y+2*R.ln()-L
                err=ld-(A.ln()+2+L.ln()-L.ln().ln())
                assert abs(err)<30*L.ln()/L
                for sign in (-1,1):
                    z=L+sign*Z('1e-12')
                    a=R*z-C
                    b=a+z-(R+1).ln()-2*R/A
                    f=b+z.ln().ln()
                    assert sign*f>0 and a>0 and b+z-(R+2).ln()-2*(R+1)/A < -z.ln().ln()
                    assert abs(a+2*R.ln()-z-ld)<Z('1e-7')
                if r==6400: print('A=%.8f at wrap L=%.4f  D=%.4f  log ratio error=%+.6g'%
                                 (A,L,ld.exp(),err))

def strip():
    # Stirling continuum matching zero; per-block error O(L^2/n).
    A=2/log(10)
    xm,t=jam(A)
    slope=A*t/(1-t)/(1-A)-1
    B=A-A*log(A)-xm
    const=(6-log(A)-(4*xm+2)/A-(B-2)*t/A-B
           -(slope+1)*(3-2*xm/A-log(t)-B*xm/A))
    print('Score slope and intercept', slope, const)
    assert slope>0
    for a in (900,3600,14400):
        b=a-1
        d=b-1
        C=log(factorial(a))+a*b/A
        vals=[]
        for offset in (-12,0,12):
            L=C/(a-xm)
            for _ in range(8): L=(C-xm*log(L)-offset)/(a-xm)
            la=a*L-C
            lb=la+log(a)-L+2*b/A
            ld=lb+log(b)-L+2*d/A
            v=root(lambda z:b*J(1,z)+log(z)-1-lb-log(b)+L,1e-7,.99999)
            score=ld+log(d)-L+(d-1)*log1p(-v)-d+1
            assert abs(score-slope*offset-const)<.3*(900/a)**.75
            vals.append(score)
        assert vals[0]<0<vals[2]
        print('a=%5d  C+1 at offsets -12,0,12:'%a,*(round(v,6) for v in vals))
    # Exact small integer arithmetic for adjacent means and matching ratios.
    from fractions import Fraction as F
    from math import comb
    n=83
    for q in (F(1,2),F(1,10)):
        for s in range(3,10):
            p=q**comb(s,2)
            M=F(1)
            mu=comb(n,s)*p
            assert mu*(n-s)*q**s/(s+1)==comb(n,s+1)*q**comb(s+1,2)
            for j in range(1,n//s+1):
                M*=comb(n-s*(j-1),s)*p/j
                assert M==F(factorial(n),factorial(n-s*j)*factorial(s)**j*factorial(j))*p**j

def residual_checks():
    from fractions import Fraction as F
    from math import comb, prod
    # The residual polynomial is exact, including the first omitted coefficient.
    for q in (F(1,2),F(1,10)):
        for h in range(4,14):
            def c(s): return q**comb(s,2)/factorial(s)
            R=c(h-1)/c(h)
            w=[c(h-i)/c(h)/R**i for i in range(h)]
            assert all(w[i]==F(prod(range(h-i+1,h+1)),h**i)*q**comb(i,2) for i in range(h))
            assert w[2]==q*F(h-1,h)
            assert c(h+1)/c(h)*R==q*F(h,h+1)
            v=F(1,10000)
            P=sum(x*v**i for i,x in enumerate(w))
            H=sum(i*x*v**i for i,x in enumerate(w))/P
            assert P-(1+v)>=w[2]*v*v
            assert abs((H-1+1/P)/H**2-w[2])<F(1,1000)
    for A in (.5,2/log(10)):
        # Row III, with prescribed finite displacement at the upper boundary.
        for a in (800,3200,12800):
            C=log(factorial(a))+a*(a-1)/A
            for s in (-3,0,3):
                L=C/(a-A)
                for _ in range(8):
                    L=(C-A*log(L)-A*log(A)-1+s)/(a-A)
                lb=a*L-C+log(a)-L+2*(a-1)/A
                score=lb+log(a-1)-L-(a-1)+1
                assert abs(score-s)<40*log(L)/L
    # Log tangent and inversion with representative test points.
    for c in (0.,1e-4,.1,1.,3.,50.,1e4):
        for z in (0.,1e-6,.03,1.,30.,1e3):
            gap=log1p(c)+(z-c)/(1+c)-log1p(z)
            assert -1e-10<=gap<=(z-c)**2/(1+c)+1e-10
    print("Exact residual coefficient, upper saturation score and tangent tests passed")


# =====================================================================
# Independent cross-checks (prefix slack grids, size-dependent tree
# recursion, exact 6-label exposure martingale, bipartite component
# repair preimage bound, sharp T_i bound, and A=1 / row II / row III
# score equivalents)
# =====================================================================
import random as _ind_random
from math import sinh as _ind_sinh, cosh as _ind_cosh, lgamma as _ind_lgamma, sqrt as _ind_sqrt

def _run_independent_boundary_checks():
    random = _ind_random
    sinh, cosh, lgamma, sqrt = _ind_sinh, _ind_cosh, _ind_lgamma, _ind_sqrt
    def bis(f, a, b, it=200):
        fa = f(a); assert fa*f(b) <= 0, (a, b, fa, f(b))
        for _ in range(it):
            c = .5*(a+b); fc = f(c)
            if (fc > 0) == (fa > 0): a = c
            else: b = c
        return .5*(a+b)
    I = lambda t: t+(1-t)*log1p(-t) if t < 1 else 1.
    def simpson(f, a, b, n=400):
        h=(b-a)/n
        return h/3*(f(a)+f(b)+4*sum(f(a+(2*i+1)*h) for i in range(n//2))+2*sum(f(a+2*i*h) for i in range(1,n//2)))
    def gauss_law(A, m):                    # P_m(j) ~ exp(zj - j^2/A)
        def law(z):
            lw=[z*j-j*j/A for j in range(400)]; M=max(lw); w=[exp(x-M) for x in lw]; s=sum(w); return [x/s for x in w]
        z=bis(lambda z: sum(j*x for j,x in enumerate(law(z)))-m, -60, 200, 120); return law(z)
    def jam(A):
        m=bis(lambda m:1-m+A*log(m), 1e-300 if A<.05 else 1e-30, A); return A-m, 1-m
    def wfix(d): return bis(lambda w: w-exp(-d*w), 0, 1)

    def const():
        print('== constants')
        for name,p in (('0.5',.5),('0.9',.9),('1-e^-2',1-exp(-2)),('0.87',.87),('0.95',.95)):
            A=-2/log1p(-p); x,t=(jam(A) if A<1-1e-12 else (0.,0.))
            def F(xx): B=gauss_law(A,A-xx)[0]; return A*I(B)/B-xx
            xc=bis(F,1e-9,min(A,.5)-1e-9,60)
            s='p=%s A=%.10f x_-=%.10f t_-=%.10f x_c=%.10f'%(name,A,x,t,xc)
            if A>1.0001: s+=' c(D=e)=%.10f'%(2*log(A)-1)
            if A<1-1e-12:
                G=-A*log1p(-t); assert abs(G-t)<1e-12 and abs(A*I(t)/t-x)<1e-12
                g=1-A; P=A*t/((1-t)*g)-1; B=A-A*log(A)-x
                Q=6-log(A)-(4*x+2)/A-(B-2)*t/A-B-(P+1)*(3-2*x/A-log(t)-B*x/A)
                s+=' P*=%.8f Q*=%.8f zero at s=%.4f'%(P,Q,-Q/P)
                assert abs((G-x)-(1-A))<1e-12 and abs((-1-x+G)+A)<1e-12 and 3*x<1
            print(s)
        for ep in (.02,.005,.00125):
            x,t=jam(1-ep); print(' eps=%g (t-2e+2e^2/3)/e^3=%.4f (x-e+2e^2/3)/e^3=%.4f'%(ep,(t-2*ep+2*ep*ep/3)/ep**3,(x-ep+2*ep*ep/3)/ep**3))
        print('== A>1 endpoint prefix slack, full grid of the restricted region (not only the two corners)')
        worst=9
        for i in range(60):
            A=1.01*1.055**i; P=gauss_law(A,A-1); B,U=P[0],P[1]
            assert I(B)<B/A and I(B+U)<(B+2*U)/A
            for a in range(0,21):
                for b in range(0,21):
                    z1,z2=B*a/20,U*b/20
                    if z1+z2>.05*(B+U): worst=min(worst,((z1+2*z2)/A-I(min(z1+z2,1-1e-16)))/(z1+z2))
        print(' A in [1.01, %.1f]: smallest slack per unit mass %.3e > 0'%(A,worst)); assert worst>0
        print(' without the restriction at A=1.735, y=.99: I-y/A = %.4f (>0, so restriction is needed)'%(I(.99)-.99/1.735))
        print('== jammed global rate (1-y)ln(1-y)+[m*y-(y-t)+]/A')
        for A in (.99,.868588963,.7,.5,.25):
            x,t=jam(A); R=lambda y:(1-y)*log1p(-y)+((1-t)*y-max(0,y-t))/A
            mid=max(R(y/2000) for y in range(1,2000) if min(y/2000,abs(y/2000-t),1-y/2000)>.02)if t>.05 else max(R(y/2000) for y in range(int(2000*(t+.02)),1960))
            assert mid<0 and abs(R(t))<1e-9; print(' A=%.4f R(t)=%.1e max off contacts=%.3e'%(A,R(t),mid))
        print('== sharp T_i bound (Sec 10) against direct lgamma evaluation')
        A=.868588963; h=400; m=10**9; N=h*m; bad=0; mx=-9e99
        for S in (-3.,-.3,-.01):
            lnmu=h-1+S+log(m)           # ln mu_h(N)
            for k in range(1,400):
                z=k/400 if k<395 else 1-10**(-(k-392))
                i=int(z*m); z=i/m
                lb=lgamma(m+1)-lgamma(i+1)-lgamma(m-i+1)
                r=N-h*i
                lnf=N*log(N)-N+.5*log(N)-(r*log(r)-r+.5*log(r)) if r else 0    # ln (N)_{hi}
                lnM=i*(lnmu)-lgamma(i+1)-(i*h*log(N)-lnf)*1.0
                T=2*lb-lnM
                H=-z*log(z)-(1-z)*log1p(-z)
                bnd=m*(2*H+z*log(z)-z*S+h*(1-z)*log1p(-z))
                mx=max(mx,abs(T-bnd)/m)
                if 1-z>abs(S)/h and z>.02: bad=max(bad,bnd/m) if bad else bnd/m
        print(' max |direct-bound|/m = %.2e ; largest bound/m on z>.02, 1-z>|S|/h : %.4f (<0)'%(mx,bad)); assert mx<1e-3 and bad<0

    def trees():
        print('== fixed point, threshold, integral')
        for d in (.1,.5,1,1.5,2,2.5,e):
            w=wfix(d)
            def z(t):
                f=lambda y:y-w*w*exp(t*d*y)
                return w if t==1 else bis(f,0,w)
            assert d*w<=1+1e-9
            v=simpson(z,0,1,2000) if d<e else simpson(lambda s:z(1-s*s)*2*s,0,1,2000)
            assert abs(v-(w-d*w*w/2))<1e-6 and v>w*w
            for t in (.1,.5,.9): # uniqueness on [0,w]
                sg=[(y/3000*w-w*w*exp(t*d*y/3000*w))>0 for y in range(3001)]; assert sum(a!=b for a,b in zip(sg,sg[1:]))==1
            print(' d=%.4f w=%.8f int z_t=%.8f closed=%.8f w^2=%.8f'%(d,w,v,w-d*w*w/2,w*w))
        for s in (.01,.3,1,2,4):
            d=exp(log(s/sinh(s))+s*cosh(s)/sinh(s)); u=2*s/(exp(2*s)-1)/d; v=u*exp(2*s)
            assert d>e and abs(u-exp(-d*v))<1e-12 and abs(v-exp(-d*u))<1e-12
        for d in (2.6,e,2.9):
            y=0.
            for _ in range(200000): y=exp(-d*y)
            print(' d=%.4f gap of alternating iterates after 2e5 steps %.2e'%(d,abs(y-exp(-d*y))))
        print('== finite trees with size-dependent weights: ln(1+odds)/b against the Boolean recursion')
        rng=random.Random(5)
        for b in (20.,80.,320.,1280.):
            err=0
            for _ in range(400):
                n=rng.randint(2,12); par=[None]+[rng.randrange(i) for i in range(1,n)]
                nb=[0]*n
                for i in range(1,n): nb[i]|=1<<par[i]; nb[par[i]]|=1<<i
                out=rng.randint(0,3)                       # outside occupied labels shift the size index
                blocked=[rng.random()<.2 and i>0 for i in range(n)]
                lw=[0.]
                for _ in range(n+out+1): lw.append(lw[-1]+b+rng.uniform(-2,2))
                occ=[];emp=[]
                def rec(i,mask,c):
                    if i==n:
                        (occ if mask&1 else emp).append(lw[c+out]); return
                    rec(i+1,mask,c)
                    if not blocked[i] and not nb[i]&mask: rec(i+1,mask|1<<i,c+1)
                rec(0,0,0)
                M=max(emp); Z0=sum(exp(x-M) for x in emp); lo=max(occ); Z1=sum(exp(x-lo) for x in occ)
                lod=lo+log(Z1)-M-log(Z0); u=(lod+log1p(exp(-lod)) if lod>0 else log1p(exp(lod)))/b
                msg=[1]*n
                for i in range(n-1,-1,-1):
                    if blocked[i]: msg[i]=0
                    if i and msg[i]: msg[par[i]]=0
                err=max(err,abs(u-msg[0]))
            print(' b=%5g  max error %.4f   error*b %.2f'%(b,err,err*b)); assert err*b<45
        print('== exposure martingale: Var V = lambda * sum_W int E H_t(W)^2 dt, exact on a 6-label toy')
        labs=[(0,1),(1,2),(2,3),(0,3),(1,3),(4,5)]
        def V(m):
            best=0
            for s in range(64):
                if s&m==s:
                    u=[x for i in range(6) if s>>i&1 for x in labs[i]]
                    if len(u)==len(set(u)): best=max(best,bin(s).count('1'))
            return best
        VV=[V(m) for m in range(64)]
        for lam in (.3,1.2):
            def pr(m,t):
                q=exp(-lam*t); return (1-q)**bin(m).count('1')*q**(6-bin(m).count('1'))
            mean=sum(pr(m,1)*VV[m] for m in range(64)); var=sum(pr(m,1)*VV[m]**2 for m in range(64))-mean**2
            def f(t):
                pf=[pr(m,1-t) for m in range(64)]; tot=0
                for past in range(64):
                    pp=pr(past,t)
                    if pp==0: continue
                    for W in range(6): tot+=pp*sum(pf[fu]*(VV[past|fu|1<<W]-VV[past|fu]) for fu in range(64))**2
                return lam*tot
            q16=simpson(f,0,1,16); q=simpson(f,0,1,64); print(' lambda=%.1f Var=%.10f integral(64)=%.10f error16/error64=%.0f'%(lam,var,q,(q16-var)/(q-var))); assert abs(var-q)<2e-8
        print('== Sec 5 component repair: validity and preimage bound 2^(u+v) Delta^v, exhaustive on random instances')
        worst=0; cnt=0
        for trial in range(120):
            nE,nO,nN=6,6,3; Oc=[sum(1<<i for i in range(nE) if rng.random()<.33) for _ in range(nO)]
            Nc=[sum(1<<i for i in range(nE) if rng.random()<.33) for _ in range(nN)]
            oth=[[False]*(nO+nN) for _ in range(nO+nN)]
            for i in range(nO+nN):
                for j in range(i): oth[i][j]=oth[j][i]=rng.random()<.2
            C=Oc+Nc; Delta=max(1,max(sum(c>>i&1 for c in Oc) for i in range(nE))); pre={}
            for S in range(1<<(nO+nN)):
                L=[i for i in range(nO+nN) if S>>i&1]
                if any(oth[i][j] for i in L for j in L if i<j): continue
                hit=0
                for i in L: hit|=C[i]
                for extra in ([0,(~hit)&(-~hit)&63] if hit!=63 else [0]):  # optionally miss one more block
                    miss=hit|extra; keep=63&~miss
                    reach=0; R=set(i for i in L if i>=nO and C[i])
                    while True:
                        r2=0
                        for i in R: r2|=C[i]
                        R2=R|set(i for i in L if C[i]&r2)
                        if r2==reach and R2==R: break
                        reach,R=r2,R2
                    newL=[i for i in L if i not in R]; newE=keep|reach
                    assert all(C[i]&newE==0 for i in newL)
                    old=[i for i in R if i<nO]; Sn=tuple(sorted(i for i in R if i>=nO))
                    key=(newE,tuple(newL),Sn,bin(reach).count('1'),len(old)); pre.setdefault(key,set()).add((keep,tuple(L)))
                    cnt+=1
            for (E,L,Sn,u,v),st in pre.items(): worst=max(worst,len(st)/(2**(u+v)*Delta**v))
        print(' %d matchings, repaired set always independent, max preimages/bound = %.3f'%(cnt,worst)); assert worst<=1

    def lnmu(i,L,A): return i*L-lgamma(i+1)-i*(i-1)/A
    def resid(L,h,A,lnN,S):
        """root delta=H/l of the residual entropy; returns excess/( -S N/(h^2 L))"""
        q=exp(-2/A); co=[1.]
        for i in range(1,min(h,60)): co.append(co[-1]*(h-i+1)/h*q**(i-1))
        P=lambda v:sum(c*v**i for i,c in enumerate(co)); dP=lambda v:sum(i*c*v**i for i,c in enumerate(co))
        lch=-h*(h-1)/A-lgamma(h+1); lR=log(h)+2*(h-1)/A
        def R(v):
            d=dP(v)/P(v); l=lnN-log(h-d)
            return (h-d)*(lnN-1)-l+1+lch+d*lR+log(P(v))-d*log(v)
        v=exp(bis(lambda y:R(exp(y)),-40,-.05)); d=dP(v)/P(v)
        return d*L*h/((h-d)*(-S)), d, d/(h*(h-d))
    def score():
        print('== (12): S_N = P* s + Q* + o(1), own finite evaluation')
        for p in (.87,.9,.95):
            A=-2/log1p(-p); x,t=jam(A); g=1-A; Ps=A*t/((1-t)*g)-1; B=A-A*log(A)-x
            Qs=6-log(A)-(4*x+2)/A-(B-2)*t/A-B-(Ps+1)*(3-2*x/A-log(t)-B*x/A)
            for a in (1000,10000,100000,1000000):
                out=[]
                for s in (-12.,0.,12.):
                    L=bis(lambda L:(x*L-lnmu(a,L,A))-x*log(L)-s, a/A, a/A+40*log(a))
                    b,d=a-1,a-2
                    v=bis(lambda v:lnmu(b,L,A)+log(b)-L-log(v)+1-b*I(v)/v,1e-6,1-1e-9)
                    S=lnmu(d,L,A)+log(d)-L+(d-1)*log1p(-v)-d+1; out.append((S,S-Ps*s-Qs))
                    if a==1000000 and s==-12.: print('   excess/(13) = %.4f at S=%.3f, L=%.0f'%(resid(L,d,A,L+log1p(-v),S)[0],S,L))
                print(' p=%.2f a=%7d '%(p,a)+'  '.join('S=%9.4f err=%+.4f'%o for o in out))
            assert max(abs(o[1]) for o in out)<.02
        print('== A=1 score and excess: boxed equivalent of Sec 7')
        for r in (10**3,10**5,10**7):  # doubles lose ln mu beyond this
            row=[]
            for kind in ('D=.01','D=1','D=e','D=L','wrap','D=exp(sqrt L)'):
                f={'D=.01':lambda L:log(.01),'D=1':lambda L:0.,'D=e':lambda L:1.,'D=L':log,'wrap':lambda L:2+log(L)-log(log(L)),'D=exp(sqrt L)':sqrt}[kind]
                L=bis(lambda L:lnmu(r,L,1.)+2*log(r)-L-f(L),r/1.,r+60*log(r)+100*sqrt(r)); lD=f(L); l=log(L); h=r-1
                if lD<=1: D=exp(lD); w=wfix(D); y=D*w+(D*w)**2/2
                else: y=bis(lambda y:lD-log(y)+1-r*r*I(y/r)/y,.5,.9*r)   # location J_*
                S=lnmu(h,L,1.)+log(h)-L-h+1+(h-1)*log1p(-y/r)
                rat,dl,ex=resid(L,h,1.,L+log1p(-y/r),S)
                row.append('%s: S/-(l+|lnD|)=%.3f (9)=%.3f box=%.3f'%(kind,-S/(l+abs(lD)),rat,ex*(1-y/r)*L**3/(l+abs(lD))))
            print(' r=%g\n    '%r+'\n    '.join(row))
        print('== row III score at x=A+s-shift, p=.9 and A=.5')
        for A in (.868588963,.5):
            for a in (1000,100000):
                for s in (-3.,2.):
                    L=bis(lambda L:lnmu(a,L,A)-A*L+A*log(L)+A*log(A)+1-s,a/A,a/A+40*log(a)); b=a-1
                    S=lnmu(b,L,A)+log(b)-L-b+1; print(' A=%.3f a=%d s=%+.0f S=%.4f'%(A,a,s,S)); assert abs(S-s)<30*log(L)/L*2
        print('== D->infinity geometry (A=2.885): y=r^2J/n, g=ln(J/(mu Q)), slope dlnJ/dlnmu*g, multipliers')
        A=2/log(2)
        for r in (10**4,10**6,10**8):
            for nm,f in (('lnD=lnln L',lambda L:log(log(L))),('wrap',lambda L:2+log(A*L)-log(log(L))),('lnD=L^.6',lambda L:L**.6)):
                L=bis(lambda L:lnmu(r,L,A)+2*log(r)-L-f(L),r/A,r/A+80*log(r)+r**.8); lD=f(L)
                Y=lambda q:bis(lambda y:q-log(y)+1-r*r*I(y/r)/y,1e-3,.9*r)
                y=Y(lD); g=log(y)-lD-r*log1p(-y/r); ep=1e-4; sl=(log(Y(lD+ep))-log(Y(lD-ep)))/(2*ep)
                kJ=log(r*r/(A*L*y)); G=log(L)+abs(lD)
                print(' r=%.0e %-11s lnD=%7.2f y/2lnD=%.3f g/lnD=%.3f slope*g=%.4f beta/g=%.3f beta_crit/g=%.3f'%(r,nm,lD,y/2/lD,g/lD,sl*g,1+kJ/g,1+(kJ+log(L/G))/g))
                assert abs(sl*g-1)<.02
        print('== residual polynomial: brute-force expected partition counts vs coefficient bound (10)')
        from fractions import Fraction as F
        from math import comb,factorial
        for q in (F(1,2),F(1,10)):
            for r,j,k,n in ((5,1,4,16),(5,2,5,21),(4,2,6,19),(6,1,4,19)):
                h=r-1; c=lambda i:q**comb(i,2)/factorial(i); l=k-j; N=n-r*j
                pol=[F(1)]
                for _ in range(l):
                    new=[F(0)]*(len(pol)+h)
                    for u,x in enumerate(pol):
                        for i in range(1,h+1): new[u+i]+=x*c(i)
                    pol=new
                exact=factorial(n)*c(r)**j/factorial(j)*pol[N]/factorial(l)
                R1=c(h-1)/c(h); H=h*k-n+j
                for v in (.02,.2,1.):
                    Pv=sum(float(c(h-i)/c(h)/R1**i)*v**i for i in range(h))
                    bnd=lgamma(n+1)-lgamma(j+1)+j*log(c(r))-lgamma(l+1)+l*log(c(h))+H*log(float(R1)/v)+l*log(Pv)
                    assert log(exact)<=bnd+1e-9
        print(' ok')
    const()
    trees()
    score()


if __name__ == '__main__':
    phases()
    tree()
    scales()
    strip()
    residual_checks()
    _run_independent_boundary_checks()
    print('PASS')
