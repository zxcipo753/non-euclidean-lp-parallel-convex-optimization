#!/usr/bin/env python3
"""Finite checks for 'Parallel convex minimization on l_p balls'.

Run from any directory, with no input or network dependency.
Exact certificates use fractions and integers. Floating point diagnostics are
identified separately. No check depends on the Python assert optimization flag.
Only finite identities, witnesses, constants and reduced examples are tested.
Any diagnostic totals mix events and sampled quantities.
The mathematical rates, uniformity and complexity arguments are analytic.
The last two suites cover Euclidean calculations and independent stress tests.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, gcd, isqrt
from random import Random
import math

tests = Counter()
ZERO, ONE, HALF = F(0), F(1), F(1, 2)


def check(cond, label, context=None):
    if not cond:
        raise ArithmeticError((label, context))
    tests[label] += 1


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), ZERO)


def minus(a, b):
    return tuple(x-y for x, y in zip(a, b))


def times(c, a):
    return tuple(c*x for x in a)


def avg(seq):
    seq = tuple(seq)
    return sum(seq, ZERO)/len(seq)


def k_from_dyadic(logd, width):
    # Q+1=d^width. Prove the least dyadic k with two rigorous log bounds.
    low = 13 + (width+6)*logd*F(693147, 1000000)
    high = 14 + (width+6)*logd*F(693148, 1000000)
    k = 16
    while k < high:
        k *= 2
    check(k//2 < low <= high <= k, "dyadic k")
    return k


def log_constants():
    # log(2) = 2 atanh(1/3). Check 13 < log(10^6) < 14 via e.
    a = 2*sum(F(1, (2*j+1)*3**(2*j+1)) for j in range(12))
    check(F(693147, 10**6) < a < a+3*F(1, 3**25) < F(693148, 10**6),
          "logarithm enclosure")
    e = sum(F(1, math.factorial(i)) for i in range(12))
    check((e+F(2, math.factorial(12)))**13 < 10**6 < e**14 and F(27,10)<e
          and e+F(2, math.factorial(12))<3, "logarithm enclosure")


def theta(beta, alpha):
    if beta >= HALF:
        return min(2*alpha, HALF)
    return min([HALF, (1+2*alpha)/3]+([alpha/beta] if beta else []))


def shape(beta, x):
    return ZERO if beta >= HALF else min(x, (HALF-x)/(HALF-beta))


def phase_checks():
    # Formal coefficient identities for the linear constraints. Coefficients are (1,alpha,x,b,beta*b,beta*x).
    # Nonnegative combinations of the three slacks yield all upper facets.
    s1 = (0,0,1,-1,0,0)          # x-b
    s2 = (HALF,0,-1,-HALF,1,0)    # 1/2-x-gamma*b
    s3 = (0,1,-HALF,HALF,-1,0)    # alpha-x/2+gamma*b
    def plus(*rows):
        return tuple(sum(t) for t in zip(*rows))
    check(plus(s2,s3)==(HALF,1,-3*HALF,0,0,0), "symbolic ball facet")
    check(plus(s3,times(HALF,s1),(0,0,0,0,1,-1))==(0,1,0,0,0,-1),
          "symbolic descent facet")
    check(plus(s2,(0,0,0,HALF,-1,0))==(HALF,0,-1,0,0,0),
          "symbolic frame facet")
    # At b=x, (s2,s3) = ((1-(3-2 beta)x)/2,alpha-beta*x).
    # At gamma*b=1/2-x, s3=alpha+1/2-3x/2.
    check(plus(s2,s3)==(HALF,1,-3*HALF,0,0,0)
          and s2[2]+s2[3]==-3*HALF and s3[2]+s3[3]==0
          and s2[4]==1 and s3[4]==-1, "symbolic attaining branches")
    # 1/4 - beta/(3-2 beta) = 3(1-2 beta)/(4(3-2 beta)).
    denom=times(-2,(s2[2]+s2[3],s2[4]))
    numerator=times(-1,(s3[2]+s3[3],s3[4]))
    check(plus(denom,times(-4,numerator))==times(3,(1,-2))
          and plus(denom,times(2,numerator))==(3,0), "breakpoint coefficients")
    for beta in sorted({F(j,n) for n in list(range(1,25))+[64] for j in range(n+1)}
                       | {F(1,10**10), HALF-F(1,10**10), HALF+F(1,10**10)}):
        t0 = beta/(3-2*beta) if beta < HALF else F(1,4)
        if beta < HALF:
            check(F(1,4)-t0==3*(1-2*beta)/(4*(3-2*beta))
                  and (1+2*t0)/3==1/(3-2*beta), "transition equalities")
        for alpha in [F(j,80) for j in range(1,45)]+[
            F(1,10**12), t0/2, t0, t0+F(1,10**12), (t0+F(1,4))/2,
            F(1,4)-F(1,10**12), F(1,4)+F(1,10**12), F(1), F(10)]:
            if not alpha:
                continue
            x = theta(beta,alpha)
            b = shape(beta,x)
            gamma = HALF-beta
            upper_local = F(2,3)*(max(HALF,beta)+alpha)
            if beta >= HALF:
                check(x == min(2*alpha,upper_local,HALF)
                      and x/2<=alpha and b==0, "dense exponents")
            else:
                expected = (alpha/beta if alpha<=t0 else
                            (1+2*alpha)/3 if alpha<=F(1,4) else HALF)
                check(x==expected and 0<=b<=x<=HALF and 1-b>=max(b,x)
                      and x+gamma*b<=HALF and x/2-gamma*b<=alpha,
                      "sparse exponents", (beta,alpha,x,b))
                check(x/2-gamma*b==(beta*x if b==x else 3*x/2-HALF),
                      "comparator exponents")
                A = ceil(8/beta) if beta else 8
                check(2-A<0 and (A*beta-1>=7 if b==x else F(A,2)>1),
                      "logarithmic slack")
                if beta and alpha<t0:
                    check(2*x<1 and (F(3,2)-beta)*x<HALF
                          and beta*x==alpha, "fixed-p coarse exponent")
                # Check NSB transition, both displayed CGSZ lower scales
                # in their advertised depth ranges and the 1/4 equality.
                other=(1+2*alpha)/(3+2*beta)
                if F(1,3)<=other<=1/(2+beta):
                    check(x>=other,"CGSZ intermediate comparison")
                check(x>=min(2*alpha,HALF) and
                      x>=min(1/(3-2*beta),alpha/beta if beta else 1),
                      "dense and restricted comparisons")
            if alpha==F(1,4):
                check(x==HALF,"universal threshold")
    check(theta(F(1,4),F(1,8))==F(5,12) and
          shape(F(1,4),F(5,12))==F(1,3), "worked example")


def finite_exponents():
    # Actual integer choices at powers of 2. Store log_2 of dyadic quantities.
    # All floor operations are exact, even for dimensions too large to store.
    for p in [F(1),F(5,4),F(3,2),F(2),F(9,4),F(5,2),F(3),F(4),F(6),F(8),F(10),F(16),None]:
        beta = 1/p if p else ZERO
        cross = beta/(3-2*beta) if beta < HALF else F(1,4)
        for alpha in set([cross/2, cross, (cross+F(1,4))/2, F(1,4),
                          F(1,40), F(1,8), F(1,3), F(1), F(7,3)]):
            if not alpha:
                continue
            x = theta(beta,alpha)
            b = shape(beta,x)
            D = 400000
            for a in (alpha,x,b):
                D = D*a.denominator//gcd(D,a.denominator)
            k = k_from_dyadic(D,3)
            # Dense sqrt(d/k) is integral as a power of two for matching parity.
            if beta>=HALF and (D-(k.bit_length()-1))%2:
                D *= 2
                k = k_from_dyadic(D,3)
            L = k.bit_length()-1
            check(2**L==k, "dyadic logarithm")
            if beta>=HALF:
                N = min(2*D*alpha-10,F(D-L,2)-10)
                B = ZERO
            else:
                A = ceil(8*p) if p else 8
                N = D*x-A*L
                B = min(N,D*b)
            M = D-B
            check(all(z.denominator==1 for z in (N,B,M,alpha*D))
                  and 0<=B<=N<=D and M>=B and B+M==D,
                  "finite binary floors", (p, alpha,D,N,B))
            if B:
                delta = 22+2*L-M/2-B*beta
                t = 4+L-F(D,2)
                check(M>=18+N+L, "finite sparse matrix hypotheses")
            else:
                delta = t = 3+(L-M)/2
            a = (HALF-beta)*B-N/2-(1 if beta>=HALF else 3+L)
            check(t<=delta and N+delta<=-7 and a<=0 and a+D*alpha>=4,
                  "finite hiding and accuracy", (p,alpha,N,delta,a))
            # The remaining powers in (6), (9), (11), (25).
            r = a-12-3*D
            check(1+r+M*beta-a < -10-2*D and 3-10-2*D-M/2 < t-1
                  and 2-10-2*D-M/2 < delta and
                  M*beta-a == D*beta+(N-B)/2+(1 if beta>=HALF else 3+L),
                  "finite scale transfer")


def coarse_order():
    # Tails for B=N and integer examples with C′=4096(p+1).
    check(F(6,4096)**2<F(1,1000) and F(32,10**6)+F(1,1000)<F(1,100),
          "coarse comparator failure slack")
    for p in [3,4,5,6,9,16]:
        c=4096*(p+1)
        # epsilon=1/(16 c 2^h) and N=2^(hp) exactly, d=2^(4hp).
        h=256
        D=4*h*p
        k=k_from_dyadic(D,1)
        N=h*p
        B=N
        m=D-B
        delta=22+2*(k.bit_length()-1)-F(m,2)-F(B,p)
        check(N+delta<=-7 and m>=18+N+k.bit_length()-1 and F(B,p)==h
              and (16*c*(1<<h))**p==(16*c)**p*(1<<N),
              "integer coarse rate")
        for K in [2,4,8,16]:
            # Exact even moments for a coordinate when N=B, via expansion.
            # E sign^u is 1/K for u positive even, zero for u odd.
            order=2*((p+1)//2)
            moments=[ONE]+[ZERO]*order
            for _ in range(K):
                moments=[sum(math.comb(j,r)*moments[j-r]*(F(1,K) if r else ONE)
                             for r in range(0,j+1,2)) for j in range(order+1)]
            check(moments[order]<=(6*(order+1))**order
                  and moments[order]<=6*math.factorial(order),
                  "sparse coordinate moments")


def constants():
    # The original unit columns allow these slightly stronger constants.
    check(F(1,48)-F(1,128)>F(1,100) and 2*F(1,48)**2==F(1,1152)
          and F(2**18,1152)-1>=1 and 513 < 2**16,
          "net radius and Hoeffding")
    check(F(1,2)**2/3==F(1,12) and F(1,2)/12==F(1,24),
          "fourth to first moment")
    # Section 4 also allows predictable deletion. Use the weaker constants
    # for the entire argument, including (13) and the net in (14).
    check((HALF-F(1,256**2))**2/6 > F(1,25)
          and 2*(F(1,25)-F(1,50))**2==F(1,1250)
          and F(2**18,1250)-1>=1 and F(1,50)-F(1,128)>F(1,100)
          and (F(99,100)-F(1,16))*(1-F(2,10**6))>F(9,10),
          "net and mean after predictable deletion")
    check(544*9<2**14, "conditional trace Markov")
    check(2+F(1,16)<=3 and 3+F(1,16)+1<=5 and (3+5)*100==800,
          "two optimized residuals")
    check(2**19*2**19==2**38, "resampling constants")

    check(F(15,16)*(1-F(2,10**6))>F(9,10) and
          F(9,10)-F(5,128)>F(4,5), "unit columns and final probe")
    check((F(4,5)-F(2,128))/4-F(1,4096)-F(1,256)>F(1,8)
          and F(99,100)*16/8>1, "smooth global comparison")
    check(8*F(1,1024)<4 and 3*F(1,1024)<1 and
          2*F(1,4096)<F(1,1024) and 8*F(1,1024)==F(1,128),
          "stability and normalization")
    for d in [1,2,3,17,2**10,2**60]:
        for Q in [1,d,d**3+11]:
            pairs=2*d*d+2*d+2*d+2*(Q+1)*d*((d+1)*d+d)
            check(pairs<=32*(Q+1)*d**3 and 3200*(Q+1)*d**3<10**6*(Q+1)*d**6,
                  "unconditional union")
    for k in [1,2,4,8,16,32,256,4096]:
        check((2*k+1)**(2*k-2)<3*(2*k)**(2*k-2)
              and (2*k)**(2*k)*3**k < (256*k*k)**k,
              "moment inequalities")
    check(160000-24000-2*48300==39400 and 40+(20-192000)//2 < -30000
          and 48300+30-300000<-30000 and 48300-80000<-30000,
          "clipped pool exponents")
    check(-1210+10==-1200 and F(2,40)<F(1,10)
          and 10+1210-2600<-1200 and -600+10<-500 and 30+2<40,
          "local optimization powers")
    check(5*8*32<=2048 and F(1,64)+F(1,256)+F(1,64)<HALF
          and F(1,2)-F(1,32)>F(1,8) and F(1,4)-F(1,16)-F(1,64)>0,
          "upper error budgets")



def simulation_budgets():
    """Check exponents by integer arithmetic, without expanding a pool."""
    # n>=2. The factors 2, 4 and 16 can be absorbed by n, n^2 and n^4.
    calls = 161000 + 300010 + 2
    check(calls < 462000 and 161000 + 100000 + 2 < 270000,
          "nested and direct query caps")
    check(300010 > 300000 + 5 and 300020 > 300010 + 5 and
          2 + 30 + 48300 - 300000 < -30000,
          "midpoint, endpoint and clipped row slack")
    check(160000 - 2*(48300+12000) == 39400 and 161000-300000 < -1000,
          "row and finite coin exponents")
    # Appendix A.7.6. Check the exponents of the sufficient bounds.
    # The optimizer uses n >> 20, so a factor of 20 costs at most one power.
    inverse_slack = 22000 + 401 + 4 + 100 + 1
    penalty = 22510 + 4 + 100 + 2
    check(inverse_slack <= 22510 and penalty <= 22616 and
          22616 + 50 + 1 < 23000, "penalty slope allowance")
    root_steps = 91000 // 2
    step = 4 - 23000 - root_steps
    check(step == -68496 and 4 + 23000 - root_steps == -22496 and
          4 - 100000 - step == -31500 and 4 - 30000 < -22000 and
          22616 - 60000 < -30000, "inner projection and optimization exponents")
    check(6 + 6 - 700000 // 2 < -300100 and
          2*700000 + 10 + 100 < 1500000, "spectral evaluation allowance")
    loops = max(600 + 2510 + 91000 + 160000 + 100, 300002 + 161000, 270000)
    check(loops + 2 < 500000 and 500000 + 1500000 < 3000000 and
          calls + 100 < 463000 < 3000000 and
          max(3000000, 463000) + 1 <= 3000001, "composed arithmetic cap")
    for h in [17, 23, 40, 120, 1000000]:
        lam = h**4
        check((h-1)**4 < lam <= 2*(h-1)**4, "fourth power overhead")
    # Rational lower endpoints at, immediately below and above powers of 8.
    for j in (1, 2, 5, 17, 51, 101):
        target = F(1, 8**j)
        for perturbation in (ZERO, F(1, 2**100), -F(1, 2**100)):
            lower = target*(1+perturbation)
            s = ONE
            while s**3 > lower:
                s /= 2
            check(s**3 <= lower < 8*s**3 and s == F(1, 2**(j+(perturbation<0))),
                  "certified power of two selection")
    for d in (2, 5, 32, 65535):
        for eps in (F(1, 2), F(1, 16), F(1, 10**9)):
            step = ONE
            while step > (eps/(2*d))**20:
                step /= 2
            for b in (ZERO, step/4, F(1, 10), HALF-step/3, HALF, HALF+step/5, ONE):
                up = step*ceil(b/step)
                check(b <= up <= ONE and up-b < step and (up-b)*d < eps/100 and
                      (up == b if b in (ZERO, HALF, ONE) else up >= step),
                      "one-sided geometry rounding")


def columns(m, B):
    options = [tuple(F(sign*(i==j)) for i in range(B))
               for j in range(B) for sign in [-1,1]]
    return {groups: sum(groups, ()) for groups in product(options, repeat=m)}


def trace_and_clipping():
    # Exhaust all location/sign choices in one group, including collisions.
    for B in (1,2,3):
        for b in [(1,2), (1,2,-2), (1,-1,1,1)]:
            v = dot(b,b)
            vals = []
            for seq in product(tuple(columns(1,B).values()), repeat=len(b)):
                z = tuple(dot(b,j) for j in zip(*seq))
                vals.append(dot(z,z))
            check(avg(vals)==v and avg(t*t for t in vals)<=3*v*v
                  and avg(min(ONE,t/v) for t in vals)>=F(1,24),
                  "all signed group collisions")
    # Actual compressed row distribution, independently counted.
    for m,B in [(2,2),(3,2),(3,3)]:
        mats = list(columns(m,B).values())
        picks = tuple(product(range(B),repeat=m))
        freq = Counter()
        for sel in picks:
            for row in mats:
                freq[tuple(row[i*B+j] for i,j in enumerate(sel))] += 1
        for row,f in freq.items():
            check(F(f,sum(freq.values()))==math_product(
                F(1,2*B) if x else F(B-1,B) for x in row), "row sampling law")
        sums=[ZERO]*5
        for a,c in product(freq,repeat=2):
            aa,ac,cc = dot(a,a),dot(a,c),dot(c,c)
            trace, det = aa+cc,aa*cc-ac*ac
            prev,value = F(2),trace
            for k in range(1,5):
                sums[k] += value*freq[a]*freq[c]
                prev,value = value,trace*value-det*prev
        for k in range(1,5):
            moment=sums[k]/sum(freq.values())**2
            check(moment<=m*F(m,B)**k*(2*k)**(2*k), "exact trace moments")
    # Verify (16) using clipped dual witnesses, q=2,4/3,1, avoiding irrational powers.
    for p in [2,4,None]:
        B,m=16,2
        R = {2:1,4:2,None:4}[p]
        for scale in [F(1,100),F(1,2),F(2),F(10**6)]:
            r = tuple(scale*((j%5)-2) for j in range(m*B))
            z = tuple(min(ONE,max(-ONE,a)) for a in r)
            t = dot(z,z)
            if t*R*R>=m:
                # The square of the dual pairing lower bound.
                check(dot(z,r)**2 >= t*t and
                      F(m,R*R)*dot(z,r)**2/t >= t*m/(R*R),
                      "clipped dual pairing")
            else:
                check(t<=m*R*R,"short clipped vector")


def math_product(it):
    value=ONE
    for x in it:
        value*=x
    return value


def soft(u, threshold):
    return (1 if u>0 else -1)*min(ONE, max(ZERO,8*(abs(u)-threshold)))


def dual_at_c(z,m,q1):
    """Exact empty-slab maximizer for the cube or the capped l1 budget."""
    def attempt(lam):
        return tuple(soft(u,lam) for u in z)
    v=attempt(ZERO)
    if not q1 or sum(map(abs,v))<=m:
        return v,ZERO
    knots=sorted({ZERO}|{abs(u) for u in z}|{max(ZERO,abs(u)-F(1,8)) for u in z})
    for lo,hi in zip(knots,knots[1:]):
        s=sum(map(abs,attempt(lo)))
        t=sum(map(abs,attempt(hi)))
        if s>=m>=t:
            lam=lo if s==t else lo+(hi-lo)*(s-m)/(s-t)
            return attempt(lam),lam
    raise ArithmeticError("budget root")


def wall(z,m,q1,h=None,t=ZERO):
    """Compute (8) exactly for one old slab, certifying (17),(19) by KKT."""
    def test(c):
        u=z if h is None else minus(z,times(c,h))
        v,lam=dual_at_c(u,m,q1)
        return (dot(v,h) if h is not None else ZERO), v,lam,u
    c=ZERO
    slope,v,lam,u=test(c)
    if h is not None and abs(slope)>m*t:
        target=m*t*(1 if slope>0 else -1)
        lo,hi=-2-max(map(abs,z)),2+max(map(abs,z))
        # Bisection interpolates the rational root on each affine piece.
        so,sh=test(lo)[0],test(hi)[0]
        for _ in range(80):
            c=lo+(hi-lo)*(so-target)/(so-sh) if so!=sh else lo
            slope,v,lam,u=test(c)
            if slope==target:
                break
            mid=(lo+hi)/2
            sm=test(mid)[0]
            if sm>target:
                lo,so=mid,sm
            else:
                hi,sh=mid,sm
        else:
            raise ArithmeticError("no exact slab certificate")
        check(c*target==abs(c)*m*t,"old slab complementarity")
    check(max(map(abs,v))<=1 and (h is None or abs(dot(v,h))<=m*t)
          and (not q1 or sum(map(abs,v))<=m)
          and lam*(sum(map(abs,v))-m)==0, "primal feasibility")
    value=(dot(v,z)-dot(v,v)/16)/m
    def phi(x):
        b=soft(x,lam)
        return b*x-b*b/16-lam*abs(b)
    dual=abs(c)*t+lam+sum(phi(x) for x in u)/m
    check(dual==value,"exact optimized duality")
    return value,v,c,lam


def one_sided_scores():
    for m,B in [(4,1),(2,2),(3,2)]:
        cols=columns(m,B)
        old=next(iter(cols.values()))
        n=m*B
        for y in [tuple(F(0) for _ in old),
                  tuple(F(j-2,8) for j in range(n)),
                  tuple(F(j%4-1,5) for j in range(n)),
                  times(F(2,3),old), tuple([F(1000000)]+[F(0)]*(n-1))]:
            t=F(1,5)
            q1=B>1
            result={a:wall(minus(y,h),m,q1,old,t) for a,h in cols.items()}
            z={a:r[0] for a,r in result.items()}
            mean=avg(z.values())
            vs={}
            for a,(v,vec,c,lam) in result.items():
                # The residual excludes the NEW translation.
                r=minus(y,times(c,old))
                chi=[min(abs(x),ONE) for x in r]
                V=ZERO
                for i in range(m):
                    terms=[]
                    j=i*B+next(l for l,u in enumerate(a[i]) if u)
                    for group in columns(1,B).values():
                        aa=a[:i]+(group,)+a[i+1:]
                        jj=i*B+next(l for l,u in enumerate(group) if u)
                        diff=z[aa]-v
                        check(diff<=F(2,m)*(chi[j]+chi[jj]) and abs(diff)<=F(2,m),
                              "one-sided swaps (21)")
                        terms.append(max(ZERO,diff)**2)
                    V+=avg(terms)
                bound=F(8,m*m)*(sum(w*w for w,e in zip(chi,cols[a]) if e)
                                 +dot(chi,chi)/B)
                check(V<=bound,"conditional variance (22)")
                vs[a]=V
            signed_moments(z, vs, F(2,m))
            for j in [1,2,4,8]:
                lhs=avg(abs(x-mean)**(2*j) for x in z.values())
                rhs=avg(abs(x-mean)**j for x in z.values())**2+j*j*avg(
                    (abs(z[key]-mean)+F(2,m))**(2*j-2)*vs[key] for key in cols)
                check(lhs<=rhs,"auxiliary even-moment inequality")
            if max(map(abs,y))>1000:
                check(max(z.values())-min(z.values())<=2, "arbitrary spike shielding")
            check(mean>=avg(wall(h,m,q1,old,t)[0] for h in cols.values()),
                  "symmetry mean")
    # A fixed scalar multiplier checks a sign reversal and a position move.
    for lam,z,s in product([ZERO,F(1,7),F(10)], [F(i,16) for i in range(-40,41)], [-1,1]):
        def phi(x):
            v=soft(x,lam)
            return v*x-v*v/16-lam*abs(v)
        check(abs(phi(z-s)-phi(z)-phi(1)+phi(0))<=2*min(abs(z),ONE),
              "even displacement cancellation (20)")
    # At z=0 different cardinalities would leave a spurious increment.
    check(wall((ONE,ZERO),1,True)[0]==F(15,16)
          and wall((ZERO,ZERO),1,True)[0]==0,"variable support mutation")
    # q=4/3: all |v_j|=1/8, so |v_j|^q=1/16. Construct simultaneous
    # active budget and old slab with positive multipliers analytically.
    m=3
    h=tuple(F(j%16==0) for j in range(16*m))
    v=tuple(F(1 if j%2==0 else -1,8) for j in range(16*m))
    lam,c,t=F(3,11),F(2,9),F(1,8)
    u=tuple(w/8+lam*F(4,3)*HALF*(1 if w>0 else -1) for w in v)
    z=tuple(a+c*b for a,b in zip(u,h))
    check(sum(F(1,16) for _ in v)==m and dot(h,v)==m*t and
          (dot(v,z)-dot(v,v)/16)/m==c*t+lam+sum(
              w*x-w*w/16-lam/16 for w,x in zip(v,u))/m,
          "interior q=4/3 KKT")


def actual_columns():
    """Full-size exact hard family with repeated Walsh rows, never materialized."""
    # Every group picks location 0. The 16 Walsh patterns have m/16
    # copies each. All pairings are divided by m, including the slab bounds.
    N=16
    H=[tuple(F((-1)**bin(i&j).count("1")) for j in range(N)) for i in range(N)]
    inner=lambda x,y: dot(x,y)/N
    comb=lambda w: tuple(dot(col,w) for col in zip(*H))
    check(all(inner(x,y)==(x==y) for x in H for y in H),"Walsh columns")
    for p,B in [(1,1),(2,1),(4,1),(None,1),(2,16),(4,16),(None,16)]:
        m=2**160
        d=m*B
        k=k_from_dyadic(d.bit_length()-1,1)
        root={1:B,2:isqrt(B),4:isqrt(isqrt(B)),None:1}[p]
        if B==1:
            check(isqrt(k)**2==k,"dense square k")
            t=delta=F(8*isqrt(k),isqrt(m))
        else:
            t=F(16*k,isqrt(d))
            delta=F(2**22*k*k,isqrt(m)*root)
        C=2 if B==1 and p in (1,2) else 8*k
        a=F(isqrt(B),root*C*isqrt(N))
        check(t<=delta and N*delta<=F(1,128) and
              (B==1 or m>=2**18*N*k), "actual large slab scales")
        check(B<=N, "actual group count")
        def certificate(weights,active):
            # For x=sum w_i h_i with nonnegative weights entirely in active,
            # v=sum t h_i (over nonzero weights) is a projection: 8 x - v
            # is a conic combination of the binding normals.
            x=comb(weights)
            u=comb([t if w else ZERO for w in weights])
            check(max(map(abs,u))<=1 and
                  all((not w or (j in active and 8*w>=t)) for j,w in enumerate(weights))
                  and all(abs(inner(u,H[j]))<=t for j in active),
                  "multiple old slabs exact projection")
            check(all(inner(u,H[j])==0 for j in range(N) if j not in active),
                  "future slabs inactive")
            return inner(u,x)-inner(u,u)/16
        allset=set(range(N))
        up=comb([ONE]*N)
        check((max(map(abs,up))<=C*isqrt(N//B) or (B==1 and p in (1,2) and inner(up,up)<=C*C*N)),
              "comparator lies in ball")
        at_u=2*certificate([ONE]*N,allset)
        for j in range(N):
            val=certificate([F(l!=j) for l in range(N)],allset-{j})-4*(j+1)*delta
            at_u=max(at_u,val)
        check(at_u<=2*N*t,"exact full objective at comparator")
        for i in range(N):
            pref=set(range(i))
            weights=[F(l<i,2*N) for l in range(N)]
            y=comb(weights)
            wall0=certificate(weights,pref)
            check(wall0==certificate(weights,allset),"relaxed equals full wall")
            vals=[]
            for j,h in enumerate(H):
                z=minus(y,h)
                v=times(-ONE,h)
                # The cube optimum -h is feasible for both slab lists and
                # the q budget, since exactly m entries have magnitude 1.
                check(all(w*b>=F(1,8) for w,b in zip(v,z)) and
                      all(inner(v,H[l])==0 for l in allset-{j}),
                      "translated KKT and omitted slabs")
                val=inner(v,z)-inner(v,v)/16
                check(val==F(15,16)-weights[j], "translated scores")
                vals.append(val-4*(j+1)*delta)
            actual=max([2*wall0]+vals)
            visible=max([2*wall0]+vals[:i+1])
            check(actual==visible==vals[i] and actual>F(4,5) and
                  all(actual-w>=2*delta for w in vals[i+1:]),"whole prefix agreement")
            check((actual-at_u)*a/4-a/256-a/(4096*d*d)>a/8,"actual smooth margin")
            check(8*F(1,1024*d*d)/isqrt(m)<t/2,"entire neighborhood margin")
        # If the translation retained its own slab, the exact projection
        # would be -t h_j at the origin. Its normal is -(8-t) h_j.
        for j,h in enumerate(H):
            v=times(-t,h)
            check(8>=t and inner(v,h)==-t
                  and all(inner(v,H[l])==0 for l in allset-{j})
                  and inner(v,times(-ONE,h))-inner(v,v)/16==t-t*t/16
                  and t-t*t/16<F(15,16), "own-slab mutation detected")


def norm(x,p):
    if p is None:
        return max(map(abs,x))
    return math.fsum(abs(v)**p for v in x)**(1/p)


def upper_geometry():
    # The perspective and ray checks use exact fractions on both polyhedral endpoints.
    rng=Random(190610655)
    for p in [1,None]:
        N=lambda u: sum(map(abs,u)) if p==1 else max(map(abs,u))
        def f(u):
            return max(u[0], -u[1]-F(1,9), F(1,5)*u[2]+F(1,20))
        def ext(u):
            r=max(ONE,N(u))
            pi=times(ONE/r,u)
            check(N(pi)<=1, "inward radial map")
            return r*(2+f(pi)-f((ZERO,)*3))
        for _ in range(400):
            x,y=[tuple(F(rng.randint(-25,25),7) for j in range(3)) for i in range(2)]
            lam=F(rng.randrange(11),10)
            z=tuple(a*lam+(1-lam)*b for a,b in zip(x,y))
            v,w=ext(x),ext(y)
            check(ext(z)<=lam*v+(1-lam)*w and
                  abs(v-w)<=5*N(minus(x,y)) and max(ONE,N(x))<=v<=3*max(ONE,N(x)),
                  "exact perspective")
    for M in [1,2,7,11,70]:
        for tie in range(M):
            kink=F(2*tie+1,2*M)
            for g in [F(-1),F(-7,13),ZERO,ONE]:
                slopes=[-ONE]*tie+[g]+[ONE]*(M-1-tie)
                check(abs(avg(slopes)-(1-2*kink))<=F(2,M)
                      and all(0<F(2*j+1,2*M)<1 for j in range(M)),
                      "arbitrary interior ray ties")
    for p in [1,1.25,1.5,2,3,4,17,None]:
        for d in [1,2,5,16]:
            beta=0 if p is None else 1/p
            R=d**max(0,.5-beta)
            U=d**max(0,beta-.5)
            vecs=[[1.]*d,[1.]+[0.]*(d-1)]
            vecs+=[[rng.uniform(-2,2) for j in range(d)] for _ in range(30)]
            check(abs(max(norm(x,2)/norm(x,p) for x in vecs)-R)<1e-10
                  and abs(max(norm(x,p)/norm(x,2) for x in vecs)-U)<1e-10
                  and R*U<=math.sqrt(d)+1e-10, "numeric geometry extremizers")
            for u in vecs:
                z=[a/norm(u,p) for a in u]
                check(norm([a/R for a in z],2)<=1+1e-12,
                      "numeric comparator in Euclidean ball")
            for j in range(1,15):
                D=math.log(2*d)
                c=math.sqrt(min(p or math.inf,2+D))
                sigma=2.**(-j)/(2048*c*d**beta)
                r0=sigma*math.sqrt(D)/R
                s=1.
                while s**3>r0:
                    s/=2
                check(s**3<=r0<8*s**3 and
                      (1/s**2)**3<=64/r0**2*(1+1e-12)
                      and 5*8*d**beta*c*sigma<=2.**(-j)/32,
                      "numeric local radius and bias")
    # Direct tests of the constrained follow-the-regularized-leader decisions.
    for r in [1.125,1.5,2.,2.5,3.,4.,10.]:
        d=7
        for eta in [.0001,.1,1.,2.]:
            S=[0.]*d
            def decision():
                z=[-math.copysign(abs(eta*x)**(1/(r-1)),x) for x in S]
                scale=max(1,norm(z,r))
                return [w/scale for w in z]
            x=decision()
            post=0.
            for j in range(60):
                g=[rng.uniform(-1,1) for _ in range(d)]
                G=norm(g,r/(r-1))
                S=[x+y for x,y in zip(S,g)]
                y=decision()
                bound=eta*G/(r-1) if r<=2 else (2**(r-2)*eta*G)**(1/(r-1))
                check(norm(minus(y,x),r)<=bound+2e-10 and norm(y,r)<=1+2e-10,
                      "numeric regularized decisions")
                post+=math.fsum(a*b for a,b in zip(g,y))
                # Minimum over the r-ball of P/eta + S.
                opt=norm(y,r)**r/(r*eta)+math.fsum(a*b for a,b in zip(S,y))
                check(post<=opt+1e-8,"numeric regret telescope")
                x=y
    for d in [1,2,5,7]:
        pnt=[F((-1)**i*i,d*d) for i in range(d)]
        rem=(1-sum(map(abs,pnt)))/2
        simplex=[max(ZERO,u) for u in pnt]+[max(ZERO,-u) for u in pnt]
        simplex[0]+=rem
        simplex[d]+=rem
        check(sum(simplex)==1 and min(simplex)>=0 and
              minus(simplex[:d],simplex[d:])==tuple(pnt),"simplex lifting")



def multilevel():
    # Section 7. Exact constants and the dyadic powers at both endpoints.
    check(1+2*2*16==65 and 2*(HALF-F(5,16))**2==F(9,128)
          and 65 < F(27,10)**5 and 9*2-5==13 and 2**13>10,
          "quotient net (31)")
    check(F(9,10)*(F(1,4)-F(1,16)-F(1,100))>F(3,20) and
          F(3,20)-F(5,256)-F(1,64)>F(1,10), "lower mean with equalities")
    check(F(1,40)-F(1,256)-F(1,4096)>F(1,64)
          and F(2,4096)<F(1,1000) and F(2,256)<F(1,64),
          "level accuracy, moments and comparator")
    for A in [ZERO,HALF,ONE,F(2),F(17),F(10**9)]:
        cap=(A+F(1,16))/64+F(1,128)
        check(cap<F(1,20) if A<=2 else cap<A-1-F(4,256)-F(1,64)-F(1,20),
              "cross-level margins")
        for h in range(1,12):
            check((2**h*(A+F(1,16))+1)/128**h<=cap, "level discount")
    for e in [24,30,53,60,120,256,300,512]:
        # Here d=2^(2^e), so even the transition log-log expression is large.
        D=2**e
        k=k_from_dyadic(D,1)
        K=k.bit_length()-1
        L=F(D-K,2)-11   # real log_2(1/(256 t)), before flooring
        check(L>=1 and L+3+F(K-D,2)==-8, "finite level length")
        for alpha in [F(1,4),F(13,50),F(1,2),F(1),F(5)]:
            G=(K//56 if alpha==F(1,4) else int((alpha-F(1,4))*D/14))+1
            check(L+(G-1).bit_length()<=D-8 and G>=1,
                  "finite level count")
            if alpha==F(1,4):
                check(7*(G-1)<=F(K,8) and K<56*G, "log-log scale")
            else:
                check(7*(G-1)<=(alpha-F(1,4))*D/2<7*G, "high-accuracy scale")
            # The stopped sum uses the same scale at every p.
            advantage=alpha*D-12-L/2-7*(G-1)-6
            simplified=(alpha-F(1,4))*D+F(K,4)+F(11,2)-18-7*(G-1)
            check(advantage==simplified,"level power substitution")
            if alpha>F(1,4) or e>=256:
                check(advantage>=1, "finite amplified gap")
    # Exact states for (30). The columns are orthogonal Walsh vectors.
    # Take a full-dimensional instance by replicating each of 16 rows d/16 times.
    d=2**160
    k=k_from_dyadic(160,1)
    t=F(8*isqrt(k),isqrt(d))
    ell,G=4,4
    N=ell*G
    check(t*ell<=F(1,256) and N*256<=d, "actual level instance")
    H=[tuple(F((-1)**bin(i&j).count("1")) for j in range(N)) for i in range(N)]
    def combine(z):
        return tuple(dot(row,z) for row in zip(*H))
    def inner(a,b):
        return dot(a,b)/N
    # u^+ uses all levels. At each translated comparator the projection
    # has zero coefficient for previous levels and t for every other column
    # except the score's own. The remaining vector is a normal cone certificate.
    u=combine([F(1,2**(i//ell)) for i in range(N)])
    for i in range(N):
        g,s=divmod(i,ell)
        r=minus(times(2**g,u),H[i])
        v=combine([t if j//ell>=g and j!=i else ZERO for j in range(N)])
        check(max(map(abs,v))<=1 and inner(v,H[i])==0
              and all((inner(v,H[j])==0 if j//ell<g else
                       inner(v,H[j])==t and 8*inner(r,H[j])>=t)
                      for j in range(N) if j!=i),
              "multilevel projected dual")
        val=inner(v,r)-inner(v,v)/16
        check(val<=2*ell*t and val-4*(s+1)*t-F(1,64)<0,
              "actual multilevel comparator")
        # Prefix query reconstructs only the completed levels. Old scores
        # are <=0 by the same argument, present and future scores use -h_j.
        y=combine([F(1,2**(j//ell)) if j//ell<g else ZERO for j in range(N)])
        scores=[]
        for j in range(g*ell,N):
            level,rk=divmod(j,ell)
            z=minus(times(2**level,y),H[j])
            w=times(-ONE,H[j])
            check(inner(w,z)==1 and all(inner(w,H[b])==0 for b in range(N) if b!=j),
                  "level shift dual certificate")
            # v=-h attains the attenuated optimum. Uniform amplitude
            # .99 is a primal witness and h is orthogonal to every old column.
            scores.append((inner(w,z)-F(1,100)-inner(w,w)/16-4*(rk+1)*t-F(1,64))/128**level)
        check(max(scores)==scores[0] and scores[0]>F(1,10*128**g)
              and all(v<scores[0] for v in scores[1:]),
              "later levels invisible")




def signed_moments(values, variance, increment):
    """First inequality of (23), using integers after clearing the root."""
    center = avg(values.values())
    for sign in (-1, 1):
        y = {i: max(ZERO, sign * (z-center)) for i, z in values.items()}
        for j in (2, 3, 4, 5, 8, 12, 16):
            rem = avg(y[i]**j - j*(y[i]+increment)**(j-2)*variance[i] for i in y)
            prev = avg(t**(j-1) for t in y.values())
            check(rem <= 0 or rem**(j-1) <= prev**j, "power entropy (23)")


def sharp_tradeoff():
    """Dyadic examples for (W). D, H, E are log2 d, log2 Lambda, log2(1/eps)."""
    check(544*9 < 2**14 and 8*(38 + 2*800**2*2**14 + 25) < 2**38,
          "sampled rows and variance")
    check(2*(4*2**19*16)**2 <= (2**26)**2 and
          (2**26)**2 <= (2**22)**2*16**3, "two tails and loose row")
    # exp(-1/2) < 2/3, exp(1/4) < 4/3.
    check(1-F(2,3) > F(4,3)/16, "moment induction")
    for p in (F(2), F(201,100), F(5,2), F(3), F(4), F(6), F(10), F(16)):
        for H in (20, 64, 1000):
            for frac in (ZERO, F(1,4), HALF, ONE, 2):
                E = 4800
                J = (p-2)*E*frac
                D = H + 4*E + 3*J
                Z = min(p*E, 2*E+J)
                gamma = HALF - 1/p
                b0 = (Z/2-E)/gamma if gamma else ZERO
                N = Z - 400
                B = min(N, b0)
                M = D-B
                # Q = 2^Lambda, actual k <= 64 Lambda.
                L = H+6
                check(all(z.denominator==1 for z in (D, Z, N, B, M)) and
                      1+D+E <= 2**H and H <= D-4*E and 0 <= B <= N <= M and
                      14+2**H+1+6*D <= 2**(L-1), "width and integral floors")
                check(2*E <= Z <= (D-H)/2 and E+gamma*b0 == Z/2 and
                      3*Z-2*E <= D-H and b0 <= Z, "tradeoff frontier")
                # Use the uniform C_0=512 with the actual k bound.
                check(M >= 18+N+L and N+26+(L-M)/2-B/p <= -7 and
                      E+gamma*B-N/2-9 >= 4, "sharp finite parameters")
    # Count alternating walks by their number of vertices on each side.
    for m, b, n in ((3,2,2),(6,2,4),(8,4,7)):
        for k in range(1,5):
            l = (m+b-1)//b+k
            for i in range(1,k+1):
                for j in range(1,k+2-i):
                    def falling(t, s):
                        return math.prod(t-h for h in range(s))
                    left = F(falling(m,i)*falling(n,j), b**(i+j-1))
                    right = F(m,l)*falling(l,i)*falling(l,j)
                    check(left <= right, "dense sign comparison (15)")
    # The rational simplex chart and the two faces in each coordinate.
    for n in (2,3,4,7):
        for eps in (F(1,2), F(1,8192)):
            rho = eps/100
            h = rho/(4*n*n)
            for signs in product((-1,1), repeat=n-1):
                z = tuple(h*i for i in signs)
                point = [rho/n+t for t in z+(-sum(z),)]
                point[0] += 1-rho
                check(sum(point)==1 and min(point) >= rho/(2*n), "simplex box slack")
            check(F(200,10000)+F(9,200)+F(4,100)+F(1,100*n)+F(2,100)<HALF,
                  "simplex support budget")


def weight_checks():
    """Exact one-coordinate tests of the history penalty and both updates."""
    def score(y, h, history):
        # For one coordinate, the penalty is the support of an interval.
        ends = [h*w for w in history]
        r = y-min(max(y,min(ends)),max(ends))
        v = max(-ONE,min(ONE,8*r))
        val = v*y-max(v*t for t in ends)-v*v/16
        check(val == v*r-v*v/16 and val >= 0, "interval penalty")
        return val
    omitted = 0
    eta = F(1,4)
    for length in range(1,8):
        paths = list(product((-1,1),repeat=length))
        ends = []
        for path in paths:
            history = [ONE]
            u = ZERO
            for h in path:
                u += h*history[-1]
                history.append(history[-1]*(1+eta*h))
            ends.append(history[-1])
            check(eta*u == history[-1]-1, "multiplicative sum")
            for y in (ZERO,F(-1,3),F(17,8)):
                for h in (-1,1):
                    z = score(y,h,history)
                    prefix = score(y,h,history[:1+length//2])
                    check(z<=prefix and z==score(-y,-h,history) and
                          abs(z-score(y,-h,history))<=2*max(history),
                          "history domination and symmetry")
                    omitted += int(score(y,h,history[-1:])>prefix)
        check(avg(ends)==1 and avg([v*v for v in ends])==(1+eta*eta)**length,
              "weight moments")
    check(omitted>0, "last weight alone breaks domination")
    # A coordinate of a two-position group receives a lazy sign.
    law = {0:ONE}
    threshold = 3
    for step in range(1,33):
        nxt = Counter()
        for x,prob in law.items():
            for h,weight in ((-1,F(1,4)),(0,HALF),(1,F(1,4))):
                nxt[x+h*(abs(x)<threshold)] += prob*weight
        law = nxt
        second = sum(x*x*v for x,v in law.items())
        check(sum(law.values())==1 and max(map(abs,law))<=threshold and
              threshold**2*(law[threshold]+law[-threshold])<=second<=F(step,2),
              "stopped coordinate moment")
    check(F(20,256**2)<F(1,200) and F(4097,2**17)<=F(1,16)
          and F(3,4)<F(4,5)-F(5,128)
          and (F(3,4)-F(1,128))/4-F(1,4096)-F(1,256)>F(1,8),
          "weighted gap and probabilities")
    for length in range(1,9):
        maxima = []
        for path in product((-1,1),repeat=length):
            w = top = ONE
            for sign in path:
                w *= 1+eta*sign
                top = max(top,w)
            maxima.append(top*top)
        check(avg(maxima) <= 4*(1+eta**2)**length, "maximal second moment")
    weight_sizes()


def cube_and_simplex():
    """Integer cube parameters, simplex decoding and a hinge crossing a box."""
    for dlog in (2048,4096,8192):
        d = 2**dlog
        # For Q=d^2 this power of two dominates log(10^6 (Q+1) d^6).
        k = 8*dlog
        check(14+1+8*dlog*F(7,10) < k, "cube width")
        for elog in (dlog//16,dlog//8,dlog//5,dlog//4-40,dlog//4-4):
            e2 = 2**(2*elog)
            target = d*e2 // (k*2**120)
            lo, hi = 0, d
            while hi-lo > 1:
                mid = (lo+hi)//2
                if mid**3 <= target:
                    lo = mid
                else:
                    hi = mid
            n = lo
            b = (2**26*n+e2-1)//e2
            m = d//b
            check(1 <= b <= n <= d and m >= b and
                  n*n*2**66*k <= m and m>=2**18*n*k and b*e2 >= 2**26*n and
                  (512*16)**2*n <= b*e2, "stopped cube hiding and accuracy")
    # The constant-accuracy cube uses only the first hit at each coordinate.
    for D,H in ((300,10),(414,12),(900,60)):
        d,Lambda = 2**D,2**H
        n=2**((D-H)//3-20)
        b=32*n
        m=d//b
        check(b>n and m*b<=d and n*n*2**20*(64*Lambda)<=m
              and F(b-n,b)>=F(95,100), "first-hit cube")
    check(F(7,8)*(F(3,4)-F(1,128))-F(1,256)-F(1,256*4**3)>F(3,5)
          and F(99,100)*F(3,5)>HALF, "constant-accuracy gap")
    # A single group suffices for the pathwise invariant. Enumerate every
    # equality pattern of four locations and all signs, including repeat hits.
    n = 4
    b = 32*n
    for loc in product(range(n), repeat=n):
        for signs in product((-1,1), repeat=n):
            active = [1]*b
            u = [0]*b
            for j,(i,s) in enumerate(zip(loc, signs)):
                check(sum(active)>=b-j, "mass before selection")
                u[i] += active[i]*s
                active[i]=0
                check(u[i]==signs[loc.index(i)] and max(map(abs,u))<=1
                      and 32*sum(active)>=31*b, "only the first hit contributes")
    # Test polynomial and superpolynomial batch sizes.
    # d=2**D, Lambda=2**H, eps=2**(-E), Q=2**Lambda, all p.
    for D,H in ((512,12),(4096,16),(4096,512),(4096,3840)):
        S = (D-H)//2
        L = S-46
        for E in (S//2, S//2+1, S//2+7, D//2, D):
            G = 1+(E-S//2)//7
            check(1+D+E <= 2**H and 14+1+6*D+2**H <= 2**(H+5),
                  "high accuracy width")
            check(0 <= L and L+3+F(H+6-D,2) <= -8 and G*2**L <= 2**(D-8)
                  and -12-F(L,2)+7*(1-G) >= 7-E, "wide multilevel gap")
    for n in (2,3,5):
        center = (F(1,n),)*n
        def decode(z):
            w = z+(-sum(z),)
            r = max(ONE, -n*min(w))
            x = tuple(t+u/r for t,u in zip(center,w))
            # f(x)=x_1-x_n has minimum -1 on the simplex.
            f = x[0]-x[-1]
            val = r*(4+f)
            check(min(x)>=0 and sum(x)==1 and val-3 >= f+1 >= 0,
                  "simplex extension and decoding")
            return val
        for z in product((F(-4), F(-1,n), ZERO, F(1,7), F(3)), repeat=n-1):
            check(2*decode(times(HALF,z)) <= 4+decode(z),
                  "simplex extension on rays")
    # f(x)=(x_1-x_3-t)_+ at the barycenter. In the chart the argument
    # is 2z_1+z_2-t. Compare face integrals with the area of its positive set.
    h = F(1,14400)
    def sq(x):
        return max(ZERO,x)**2
    for t in (i*h/4 for i in range(-14,15)):
        prob = (sq(3*h-t)-sq(h-t)-sq(-h-t)+sq(-3*h-t))/(16*h*h)
        for a,b in ((2,1),(1,2)):
            def face(u):
                return (sq(u+b*h-t)-sq(u-b*h-t))/(4*b*h)
            check((face(a*h)-face(-a*h))/(2*h)==a*prob and 0<=prob<=1,
                  "simplex face derivative")


def compact_predictions():
    """Exact one-dimensional integrals and finite prediction updates."""
    # Closed interpolatory quadrature on a rational interval, exact through
    # degree 14. These are integration weights, not sampling probabilities.
    weights = []
    grid = [F(i,14) for i in range(15)]
    for x in grid:
        coeff = [ONE]
        for y in grid:
            if y == x:
                continue
            c = [ZERO]*(len(coeff)+1)
            for j,t in enumerate(coeff):
                c[j] -= y*t/(x-y)
                c[j+1] += t/(x-y)
            coeff = c
        weights.append(sum(t/(j+1) for j,t in enumerate(coeff)))
    for j in range(15):
        check(sum(w*x**j for x,w in zip(grid,weights))==F(1,j+1),
              "integration rule")
    c0 = 1 / sum(2*w*(1-(2*x-1)**2)**6 for x,w in zip(grid,weights))
    check(1 < c0 < 2, "compact normalization")
    def phi(x): return c0*max(0,1-x*x)**6
    def dphi(x): return -12*c0*x*max(0,1-x*x)**5
    for d,l in [(4,1),(32,8),(1024,16)]:
        a = F(l,d)
        normalizer = 1+2*a*F(2*d,1+2*d)
        for h in map(F,[-2,-1,F(-1,8),0,F(1,1024),F(3,4),1,2]):
            if h*h > l:
                continue
            mass = value = grad = ZERO
            for y,w in zip(grid,weights):
                x = h-1+2*y
                tail = a/(1+abs(x))**2
                proposal = (phi(x)+tail)/normalizer
                numerator = phi(x-h)+tail
                envelope = normalizer*numerator/(phi(x)+tail)
                z = 2*w*proposal*envelope/numerator
                mass += z*phi(x-h)
                value += z*phi(x-h)*x*x
                grad -= z*dphi(x-h)*x*x
                check((phi(x-h)-phi(x))**2 <=
                      2**40*(h*h+h**12/a)*(phi(x)+tail), "ratio integrand")
            check((mass,value,grad)==(1,h*h+F(1,15),2*h),
                  "translated mass, second moment and gradient")
    # At the two endpoints the pure compact proposal loses support.
    check(phi(1)==0 and phi(F(7,8))>0, "uncovered shift without the added density")
    # Exact local linear solve on the interval V=[-1,1], including a face hit.
    accepted = rejected = face = 0
    for s in (F(1,2),F(1,4),F(1,8)):
        lam = s*s
        for x,v in product((F(i,8) for i in range(-8,9)),repeat=2):
            for sign in (-1,1):
                star = -sign
                if 1+sign*x <= F(1,4):
                    continue
                w = max(-1,min(1,v-sign*s))
                z = (1-lam)*x+lam*w
                face += abs(w-v) < s
                if sign*(x-z)>=lam/16:
                    accepted += 1
                else:
                    rejected += 1
                    chord = (1-lam/64)*w+(lam/64)*star
                    check(abs(chord-v)>s and (star-v)**2-(star-w)**2>lam/2,
                          "rejected prediction")
    check(accepted*rejected*face>0, "local alternatives")
    # Logarithms in base two, ignoring only the absolute scale constants.
    for D in (240,480,960):
        for H in (10,20,D//2,D-16):
            for E in (0,F(D-H,4),F(D-H,2)):
                A = H-D
                step = (A-2*E)/3
                check(12*(step+E)<=2*A and 3*step+2*E==A, "shift budgets (S)")
                for beta in (ZERO,F(1,12),F(1,24),F(1,1000)):
                    check(D*(F(1,12)-beta)-D*(HALF-beta)==F(-5*D,12),
                          "twelfth norm of the prediction")


def attenuation_checks():
    """Retirement, resampling, and the cost of changing a group's amplitude."""
    check(2*(F(1,100)-F(1,256**2))**2>F(1,6000)
          and (HALF-F(1,256**2))**2/6>F(1,25)
          and F(1,50)-F(1,128)>F(1,100), "retirement and interpolation")
    # One group, two locations, q=1. The best attenuation is projection
    # onto [.99,1], since the empty-slab support is coordinatewise monotone
    # in absolute values. Include interior minimizers and coincident locations.
    choices = list(product(range(2),(-1,1)))
    interior = 0
    for y in product((F(-3),F(-199,200),F(0),F(1,8),F(199,200),F(10)), repeat=2):
        data = {}
        for j,sign in choices:
            u = min(ONE,max(F(99,100),sign*y[j]))
            interior += F(99,100)<u<1
            r = list(y)
            r[j] -= u*sign
            val,v,c,lam = wall(r,1,True)
            check(sign*v[j]*(u-F(99,100))>=0 and sign*v[j]*(u-1)>=0,
                  "attenuation saddle")
            data[j,sign] = val,u,lam
        for (j,sign),(k,t) in product(choices, repeat=2):
            val,u,lam = data[j,sign]
            def score(x):
                b = soft(x,lam)
                return x*b-b*b/16-lam*abs(b)
            delta = score(y[k]-u*t)-score(y[k])-score(y[j]-u*sign)+score(y[j])
            check(data[k,t][0]-val <= delta <= 2*(min(1,abs(y[j]))+min(1,abs(y[k]))),
                  "same attenuation in a move")
    check(interior>0, "interior attenuation tested")
    check(wall((F(1),ZERO),1,True)[0] > wall((F(99,100),ZERO),1,True)[0],
          "changing amplitude breaks cancellation at zero")
    # Condition on locations, enumerate all signs of two groups and three
    # columns. Compare the fourth Schatten moment on sampled rows, using
    # threshold two so that the terminal sign is sometimes deleted.
    strict = 0
    for loc in product(range(2),repeat=6):
        raw = masked = 0
        for signs in product((-1,1),repeat=6):
            rows = [[signs[j] if loc[j]==0 else 0 for j in range(i,i+3)] for i in (0,3)]
            def trace4():
                x,y = rows
                return dot(x,x)**2 + dot(y,y)**2 + 2*dot(x,y)**2
            raw += trace4()
            for row in rows:
                if abs(row[0]+row[1])>=2:
                    row[2] = 0
            masked += trace4()
        check(masked <= raw, "predictable deletion at fixed locations")
        strict += masked < raw
    check(strict>0, "deletion changes the sampled trace")


def main():
    compact_predictions()
    attenuation_checks()
    log_constants()
    sharp_tradeoff()
    cube_and_simplex()
    weight_checks()
    packing_checks()
    phase_checks()
    finite_exponents()
    coarse_order()
    constants()
    simulation_budgets()
    trace_and_clipping()
    one_sided_scores()
    actual_columns()
    multilevel()
    upper_geometry()
    print("Ball identities, width tradeoff and simplex calculations completed.")

    engine_checks()
    stress_checks()
    print("PASS. Finite certificates and numerical diagnostics only. See the paper for proofs.")


def engine_checks():
    """Selected calculations adapted from the Euclidean
    Peng-Wu paper on parallel minimization at the accuracy threshold.
    Includes three angular and 24 reciprocal lower-bound substitutions from
    the Euclidean paper, plus scalar obstruction examples for context.
    These supplementary tests play no role in the new lower bound.
    The counters mix tests, sampled pairs, states, calls and refinements.
    These are diagnostics of the inherited proof, not a formal certification.
    """

    from fractions import Fraction as F
    from random import Random
    from math import isqrt, log, log1p, exp, sqrt
    import itertools, math, random, functools, collections
    from collections import Counter

    counts = Counter()


    def require(cond, tag, info=None):
        if not cond:
            raise ArithmeticError((tag, info))
        counts[tag] += 1


    def tr(M):
        return sum(r[i] for i, r in enumerate(M))


    def diag(ds):
        return [[q if i == j else F(0) for j, q in enumerate(ds)] for i in range(len(ds))]


    def eye(n):
        return diag([F(1)] * n)


    def transpose(A):
        return list(map(list, zip(*A)))


    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))


    def add(A, B, k=1):
        return [[x + k * y for x, y in zip(a, b)] for a, b in zip(A, B)]


    def sub(A, B):
        return add(A, B, -1)


    def scale(A, q):
        return [[q * x for x in r] for r in A]


    def mul(A, B):
        return [[dot(r, c) for c in transpose(B)] for r in A]


    def mv(A, x):
        return [dot(a, x) for a in A]


    def outer(x):
        return [[a * b for b in x] for a in x]


    def inv(A):
        n = len(A)
        M = [r + w for r, w in zip(A, eye(n))]
        for j in range(n):
            p = M[j][j]
            M[j] = [F(x, p) for x in M[j]]
            for i in range(n):
                if i == j:
                    continue
                M[i] = [x - M[i][j] * y for x, y in zip(M[i], M[j])]
        return [r[n:] for r in M]


    def psd(A):
        while A:
            if A != transpose(A) or A[0][0] < 0:
                return False
            if not A[0][0]:
                if any(A[0]):
                    return False
                A = [r[1:] for r in A[1:]]
            else:
                A = add([r[1:] for r in A[1:]], outer(A[0][1:]), -F(1, A[0][0]))
        return True


    def vec(rng, n):
        return [
            F(rng.randint(-3, 3)) * rng.choice([F(1, 16), F(1), F(5)]) for _ in range(n)
        ]


    def gram(rng, n, a):
        A = scale(eye(n), F(a))
        for _ in range(rng.randrange(n + 1)):
            A = add(A, outer(vec(rng, n)))
        return A


    def metric_tests(rng, m):
        for j in range(m):
            n = 2 + j % 3
            G = gram(rng, n, F(1, 8))
            G1 = gram(rng, n, F(1, 8))
            D = gram(rng, n, 1)
            R = inv(D)
            u, u0 = vec(rng, n), vec(rng, n)
            D1 = add(add(D, outer(u), 2), outer(u0), 2)
            R1 = inv(D1)
            U = inv(G)
            V = inv(add(G, R))
            V1 = inv(add(G1, R1))
            K = inv(add(D, U))
            Kalt = mul(G, mul(V, R))
            require(
                K == Kalt and psd(sub(R, K)) and psd(sub(scale(K, 9), R)), "parallel sum"
            )
            z = mv(V, mv(R, u))
            a = dot(u, mv(K, u))
            require(mv(G, z) == mv(K, u), "exact payment")
            L = mul(V, mul(sub(R, R1), V))
            require(psd(add(L, outer(z), -1 / (9 * (1 + a)))), "rank charge")
            dV = sub(V1, V)
            residue = add(dV, mul(V, mul(sub(G1, G), V)))
            require(sub(residue, L) == mul(dV, mul(add(G1, R1), dV)), "inverse residual")
            require(
                psd(add(sub(residue, L), mul(dV, dV), -F(1, 8))), "noncommutative square"
            )
            b = F(1, 1024)
            c = b / 32
            # Check BOTH endpoints of a segment enclosing the analytic W.
            # X -> X+X^2 is matrix convex and need not be operator monotone.
            T = scale(outer(z), 1 / (1 + a))
            rhs = scale(mul(V, mul(sub(G1, G), V)), b)
            for endpoint in (0, 1):
                X = add(scale(T, endpoint * c), dV, -b)
                cap = scale(eye(n), F(1, 8))
                require(psd(sub(cap, X)) and psd(add(cap, X)), "endpoint increment norm")
                slack = sub(sub(rhs, X), mul(X, X))
                require(psd(slack), "square segment endpoint %d" % endpoint)
            require(psd(add(eye(n), mul(V, mul(G, V)), -b)), "failure mark sign")
            if j % 10 == 0:
                B = 1 + sqrt(1 + float(a))
                h = B - 2 - log(B / 2)
                mu = float(dot(u, mv(R, u)))
                require(min(h, log(B / 2)) + 1e-11 >= log1p(2 * mu) / 72, "endpoint cost")


    def true_column_tests():
        """Direct rational test of (A.17)–(A.18) for nonzero columns in dimension two.

        Choose the displacement AFTER fixing the measured metric, so that
        sqrt(1 + u.Ku) is rational. No surrogate or rounding in this check.
        """
        rng = Random(320027)
        I = eye(2)
        zeta, xi = F(1, 1024), F(1, 32768)

        def det(A):
            return A[0][0] * A[1][1] - A[1][0] * A[0][1]

        def positive(A):
            return A[0][1] == A[1][0] and A[0][0] >= 0 and A[1][1] >= 0 and det(A) >= 0

        def vector():
            return [F(rng.randint(1, 9), 7), F(rng.choice((-1, 1)) * rng.randint(1, 9), 5)]

        for j in range(320):
            G, child = (add(scale(I, F(1, 8)), outer(vector())) for _ in range(2))
            D = add(I, outer(vector()))
            R = inv(D)
            perturb = F(j % 2, 1 << 80)
            h = vector()
            measured = add(G, outer(h), perturb)
            K = inv(add(D, inv(measured)))
            x, u0 = vector(), vector()
            q = dot(x, mv(K, x))
            t = F(rng.randint(1, 8), 8)
            while q * t * t >= 1:
                t /= 2
            u = [2 * t * a / (1 - q * t * t) for a in x]
            root = (1 + q * t * t) / (1 - q * t * t)
            require(root > 1 and root**2 == 1 + dot(u, mv(K, u)), "exact metric root")
            R1 = inv(add(add(D, outer(u), 2), outer(u0), 2))
            V = inv(add(G, R))
            V1 = inv(add(child, R1))
            E = sub(V1, V)
            v = [a / (1 + root) for a in mv(K, u)]
            z = [a / (1 + root) for a in mv(V, mv(R, u))]
            zhat = mv(inv(measured), v)
            require(
                zhat == [a / (1 + root) for a in mv(inv(add(measured, R)), mv(R, u))],
                "measured column identity",
            )
            err = [a - b for a, b in zip(z, zhat)]
            require(
                dot(err, err) <= (192 * perturb * dot(h, h)) ** 2, "true to measured error"
            )
            L = mul(V, mul(sub(R, R1), V))
            rhs = scale(mul(V, mul(sub(child, G), V)), zeta)
            W = outer(z)
            larger = scale(W, ((1 + root) / root) ** 2)
            values = []
            for rank in (W, larger):
                X = add(scale(rank, xi), E, -zeta)
                values.append(add(X, mul(X, X)))
                require(
                    positive(sub(scale(L, 9), rank)) and positive(sub(rhs, values[-1])),
                    "direct rank and square" if rank is W else "larger rank and square",
                )
            if det(sub(values[1], values[0])) < 0:
                counts["indefinite square differences"] += 1
            if perturb:
                counts["direct perturbed metrics"] += 1
        require(counts["indefinite square differences"] > 0, "monotonicity rejected")


    def check_constants():
        for p in [16, 17, 18, 32, 60, 128, 10**2, 10**4]:
            lam = p**4
            for d0 in (1, 2, 100, 2**20, 10**30):
                d = d0 * d0
                k = lam.bit_length() - 1
                nu = 1 + isqrt((lam - 1) // k)
                H = d0 * p * p * (1 + isqrt(nu - 1))
                B = 4096 * p * p
                C = 1024 * d0 * p * p
                T = 2**70 * lam * H
                kappa = F(H, 2**42 * lam**2 * nu)
                beta = 4096
                require(kappa * (1 + F(40 * C * d, H * H)) <= d, "root payment reserve")
                require(kappa * T / (4 * beta) >= 2**14 * d, "cut cap")
                require(
                    2**22 * lam * H < T / 2 and (1 / 4 + 81 / (B * B)) < 0.5,
                    "stopping margin",
                )
                require(log(d) + log(lam) * 10 < lam, "scale range")
                require((512 * lam / 4 - 8 / 1024) > 150 * lam * log(2), "large mark")
                require(2 ** (-9 * 16) <= 2 ** (-100), "product tail")

        # Include exact threshold ties for both independent error budgets.
        for measurement, bisection in itertools.product((-1, 0, 1), repeat=2):
            for result in (F(1, 4) - F(1, 2**80), F(1, 4), F(1, 4) + F(1, 2**80)):
                measured = result - F(bisection, 64)
                true = measured - F(measurement, 64)
                if result >= F(1, 4):
                    require(
                        measured >= F(15, 64) and true >= F(7, 32), "inverse guard pass"
                    )
                else:
                    require(
                        F(1, 2) - true > F(7, 32) and (F(1, 2) - true) ** 2 > F(1, 32),
                        "inverse guard failure",
                    )
        # Exercise the outer step budgets at much smaller scales than in the proof.
        for n in (2, 3, 16):
            for D, M, root_steps in ((2, 6, 120 * n**1200), (n**4, n**50, 10 * n**1254)):
                step = F(D, M * root_steps)
                error = F(1, n**2600)
                gap = (
                    F(D * M, root_steps)
                    + F(D, n**2000)
                    + (2 * D * error + error**2) / (2 * step)
                )
                require(gap < F(1, n**1200), "outer solver budget")


    def quadrature():
        # Monomial moments from weighted walks on the Jacobi matrix, in the monic basis.
        for m in list(range(2, 30)) + [65, 128]:
            v = [1] + [0] * (m - 1)
            # Start another truncated walk at H_1, the coefficient of 1/L_0
            # in the tilted measure. Compare to closed Gaussian moments.
            tilted = [0, 1] + [0] * (m - 2)
            moment = [1, 0]
            for i in range(2, 2 * m + 2):
                moment.append((i - 1) * moment[-2])
            for i in range(2 * m + 1):
                if i < 2 * m:
                    require(v[0] == moment[i], "ordinary moment walk")
                else:
                    require(moment[i] - v[0] == math.factorial(m), "first missing moment")
                if i <= 2 * m - 2:
                    require(
                        (v[0], tilted[0]) == (moment[i], moment[i + 1]),
                        "symbolic tilted walk",
                    )
                elif i == 2 * m - 1:
                    require(
                        moment[i + 1] - tilted[0] == math.factorial(m), "first tilt miss"
                    )

                def nxt(a):
                    return [
                        (a[j - 1] if j else 0)
                        + ((j + 1) * a[j + 1] if j + 1 < len(a) else 0)
                        for j in range(len(a))
                    ]

                v, tilted = nxt(v), nxt(tilted)
        for p in [16, 17, 31, 32, 33, 128, 500, 2**10, 2**22, 2**40, 2**64, 2**128]:
            lam = p**4
            k = lam.bit_length() - 1
            nu = 1 + isqrt((lam - 1) // k)
            m = 4096 * nu**2
            require(
                m * k >= 4096 * lam and m <= 1024 * lam and 256 * nu == 4 * isqrt(m),
                "quadrature parameters",
            )
            require(9 * sqrt(2) * 4 * sqrt(exp(1)) < 4096 / 32, "Taylor factor")
            require(2 * m * (k // 2 + 5) >= 4096 * lam, "analytic remainder")


    def boundary_tests(rng):
        # theta is dyadic with S^2 = theta, r = theta*S.
        for j, h in itertools.product([0, 1, 5, 22, 40, 70], [1, 3, 20, 70]):
            S = F(1, 2**j)
            th = S * S
            r = S * th
            delta = F(1, 2**h)
            err = th * delta / 1024
            for sign, nu, pct in itertools.product(
                [-1, 1], [0, F(1, 10**12), F(1, 2), 1, 5], [0, 1, 5, 520, 1025]
            ):
                # The true comparison here is with F(x_*), not the unsmoothed minimum.
                g = delta * (F(15, 32) + pct)
                if nu == 0:
                    require(th * g - err * 3 >= th * delta / 8, "zero slope")
                    continue
                # Lower bound on the cut pairing at the threshold, even if value estimates err.
                pairing = (th * g + nu * r - err - (th * delta / 8 + 2 * err * sign)) / (
                    th * nu
                )
                require(2 * S * pairing - S * S >= th, "boundary cut")
            require(
                th * delta / 8 - 2 * err >= th * delta / 10 and 3 * 10 + 2 < 40,
                "stage budget",
            )
        for _ in range(400):
            q = F(rng.randrange(-1000, 1001), 1000)
            v = F(rng.randrange(-1000, 1001), 1000)
            g = F(rng.randrange(-1000, 1001), 1000)
            a = F(1, 2 ** rng.randrange(1, 25))
            vp = min(1, max(-1, v - a * g))
            require(
                2 * a * g * (v - q) <= (v - q) ** 2 - (vp - q) ** 2 + a * a * g * g,
                "projected step",
            )
        for d in [1, 2, 3, 1024, 10**6, 10**22, 10**60, 10**100]:
            l = (2 * d).bit_length()
            for j in [1, 4, 10, 21, 60]:
                delta = 2.0**-j
                sig = delta / (256 * (1 + isqrt(d - 1)))
                r = 1.0
                while r > sig * isqrt(l):
                    r /= 8
                require(
                    6 * (r / sig) ** 2 <= 6 * l and sig * sqrt(d) * 5 < delta / 32,
                    "window and bias",
                )
                require(
                    0.999999 * r ** (-2 / 3) <= 4 * (sig * isqrt(l)) ** (-2 / 3),
                    "dyadic radius",
                )


    def obstruction_tests():
        # Chebyshev endpoint witness. Exact rational nodes include the interpolation set.
        for k in range(1, 35):
            for i in range(1, k + 1):
                t = F(i * i, k * k)
                x = 1 - 2 * t
                a, b = F(1), x
                for _ in range(1, k):
                    a, b = b, 2 * x * b - a
                p = (1 - b) / (2 * k * k * t)
                require(0 <= p and p * t <= F(1, k * k), "endpoint witness")
        # For monic Hermites the signed square has a simple unnormalised variant.
        import math

        def inner(a, b, shift):
            if not shift:
                return sum(c * y * math.factorial(i) for i, (c, y) in enumerate(zip(a, b)))
            return sum(
                c * y * math.factorial(max(i, j))
                for i, c in enumerate(a)
                for j, y in enumerate(b)
                if abs(j - i) == 1
            )

        for m in [1, 2, 3, 4, 5, 9, 13, 25, 32]:
            a = [0] * (m - 1) + [-isqrt(m), 1]
            require(inner(a, a, 1) == -2 * isqrt(m) * math.factorial(m), "linear tilt sign")
            require(
                inner(a, a, 0) == math.factorial(m) + isqrt(m) ** 2 * math.factorial(m - 1),
                "square norm",
            )
        for j in range(16, 300):
            lam = 2**j
            m = lam // (128 * j)
            require(2 * m * (12 + j + 10) <= lam / 8, "inverse heat loss")
            require(64 * m < lam and m >= 1, "witness range")


    def quadrature_rule(m):
        # Independent Sturm bisection, orthogonal polynomial weights, small orders only.
        import math

        def count(x):
            sign = 1
            n = 0
            prev, cur = 1.0, x
            for i in range(1, m + 1):
                if cur:
                    s = 1 if cur > 0 else -1
                    if s != sign:
                        n += 1
                    sign = s
                prev, cur = cur, x * cur - i * prev
            return m - n

        rule = []
        for i in range(m):
            a, b = -2 * sqrt(m), 2 * sqrt(m)
            for _ in range(90):
                x = (a + b) / 2
                if count(x) <= i:
                    a = x
                else:
                    b = x
            x = (a + b) / 2
            v = [1.0, x]
            for j in range(1, m - 1):
                v.append((x * v[-1] - sqrt(j) * v[-2]) / sqrt(j + 1))
            rule.append((x, 1 / math.fsum(y * y for y in v)))
        return rule


    def quadrature_numeric():
        for m in (2, 3, 4, 9, 16, 28, 50):
            L = 4 * sqrt(m)
            rule = quadrature_rule(m)
            exact = [1.0]
            for j in range(1, 2 * m + 1):
                exact.append((j - 1) * exact[j - 2] if j % 2 == 0 else 0.0)
            for k in range(2 * m - 1):
                obs = math.fsum(p * (1 + z / L) * z**k for z, p in rule)
                target = exact[k] + exact[k + 1] / L
                require(abs(obs - target) < 1e-10 * max(1, target), "numeric Jacobi rule")
            for a in (0.01, 0.1, 0.3, 1.0):
                t = 1 / (4096 * sqrt(32))
                val = sum(p * (1 + z / L) * math.sin(a * z * t) for z, p in rule) * exp(
                    -0.5 * a * a * (1 - t * t)
                )
                require(abs(val - a * t * exp(-0.5 * a * a) / L) < 1e-14, "heat direction")
                require(
                    all(abs(z) <= 2 * sqrt(m) and 1 + z / L >= 0.5 for z, _ in rule),
                    "tilt positivity",
                )

        # Inverting the heat kernel on the bounded-test obstruction before truncation.
        # Polynomials are little-endian coefficient vectors.
        def prod(x, y):
            z = [F(0)] * (len(x) + len(y) - 1)
            for j, v in enumerate(x):
                for i, u in enumerate(y):
                    z[i + j] += v * u
            return z

        def heat(x, t, s2):
            out = [F(0)] * len(x)
            for j, c in enumerate(x):
                M = F(1)
                for k in range(0, j + 1, 2):
                    if k:
                        M *= s2 * (k - 1)
                    out[j - k] += c * math.comb(j, k) * M * t ** (j - k)
            return out

        for m in range(1, 13):
            h0, h1 = [1], [0, 1]
            for j in range(1, m):
                nxt = [0] + h1
                for i, v in enumerate(h0):
                    nxt[i] -= j * v
                h0, h1 = h1, nxt
            for i, v in enumerate(h0):
                h1[i] -= isqrt(m) * v
            sq = prod(h1, h1)
            for t in [F(1, 4), F(1, 4096), F(1, 2**50)]:
                invheat = heat(sq, 1 / t, 1 - 1 / t**2)
                require(heat(invheat, t, 1 - t * t) == sq, "inverse heat polynomial")


    def chart_tests(seed, paths):
        # Rescaled Gaussian charts with the metric, stops, mark and scalar law of Sections A.4-A.6.
        from math import exp, log, log1p, sqrt, fsum, hypot, erf, erfc, pi, sin, cos

        worst = collections.defaultdict(float)

        def check(condition, *why):
            if not condition:
                raise AssertionError(why)

        def close(name, err, limit):
            check(math.isfinite(err) and abs(err) <= limit, name, err, limit)
            worst[name] = max(worst[name], abs(err))

        def nodes(n, rho):
            c = type(rho)(2)
            out = []
            for i in range(1, n + 1):
                c = c * (n - i + 1) / (n + i)
                out.append((rho * i * i / (n * n), c, c / (4 * i * i), c if i % 2 else -c))
            return out

        def algebra():
            for n in list(range(1, 21)) + [26, 32, 40]:
                row = nodes(n, F(1, 64))
                for k in range(n):
                    check(
                        sum(c * t**k for t, _, _, c in row) == int(k == 0), "endpoint", n, k
                    )
                    counts["rational_moments"] += 1
                check(sum(g for _, _, g, _ in row) <= 1, "tangent mass")
                for t, b, g, c in row:
                    check(
                        0 < b == abs(c) <= 2 and g * t == b * F(1, 256 * n * n), "weights"
                    )
            # Exact scalar slack and frozen derivative at rational switches.
            for r in [F(i, 2) for i in range(-4, 13)]:
                for t in [F(0), F(1, 4), F(2), max(0, r) ** 2]:
                    for x in [F(i, 3) for i in range(-18, 19)] + (
                        [(r * r - t) / (2 * r)] if r > 0 else []
                    ):
                        y = max(0, max(r, 0) ** 2 - t)
                        new = max(0, max(r - x, 0) ** 2 - t - x * x)
                        slopes = ([0] if not y else []) + (
                            [-2 * r] if r > 0 and r * r >= t else []
                        )
                        check(all(new >= y + g * x for g in slopes), "support", r, t, x)
                        if r > 0:
                            sw = (r * r - t) / (2 * r)
                            check((new > 0) == (x < sw), "switch")
                            check((max(0, r - x) ** 2 == t + x * x) == (x == sw), "tie")
                        else:
                            check(new == 0, "inactive replacement")
                        counts["rational_slacks"] += 1
            for j in range(-60, 601):
                l = 2.0**j
                z = sqrt(1 + l)
                # Stable evaluation of the radial function and its conjugate gap.
                delta = l / (1 + z)
                dual = log1p(delta / 2)
                check(
                    min(delta - dual, dual) >= log1p(2 * l) / 8 - 1e-14, "radial bound", j
                )
                check((1 + z) ** 2 >= 1 + l - 1e-14 * (1 + l), "rank one")
            # A control where the previous square-root penalty cannot pay a fixed
            # multiple of the log for an arbitrarily large second endpoint.
            check(512 * (1 - 1 / sqrt(1 + 2.0**200)) < 18 * log1p(2.0**201), "control")

        def plus(x, y, a=1.0):
            return (x[0] + a * y[0], x[1] + a * y[1])

        def times(x, a):
            return x[0] * a, x[1] * a

        def dot(x, y):
            return x[0] * y[0] + x[1] * y[1]

        def dist(x, y):
            return hypot(x[0] - y[0], x[1] - y[1])

        def clip_poly(poly, u, b):
            """Intersect a closed polygon with u.z >= b."""
            out = []
            p = poly[-1]
            a = dot(u, p) - b
            for q in poly:
                t = dot(u, q) - b
                if (a < 0) != (t < 0):
                    out.append(plus(p, plus(q, p, -1), a / (a - t)))
                if t >= 0:
                    out.append(q)
                p, a = q, t
            return out

        def minimize(poly, fg):
            """Return the best sampled primal point/value, never a lower bound."""
            val = math.inf
            for _ in range(150):
                x = (
                    fsum(p[0] for p in poly) / len(poly),
                    fsum(p[1] for p in poly) / len(poly),
                )
                f, g = fg(x)
                if f < val:
                    val, z = f, x
                if max(dot(g, plus(x, p, -1)) for p in poly) < 3.0e-11:
                    break
                sub = clip_poly(poly, times(g, -1), -dot(x, g))
                if not sub:
                    break
                poly = sub
            return z, val

        def phi(a, s, t):
            return max(0.0, max(0.0, 4 * a - s) ** 2 - t) / (16 * a * a)

        BETA = 4096.0
        TAU = 0.0001

        def log_upper(x):
            """Rational upper bound for log(x), x >= 1."""

            def series(s):
                t = (s - 1) / (s + 1)
                terms = 12
                total = sum(t ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
                tail = t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
                return 2 * (total + tail)

            check(x >= 1, "log range")
            k = x.numerator.bit_length() - x.denominator.bit_length()
            if x < 2**k:
                k -= 1
            return k * series(F(2)) + series(x / 2**k)

        def rational_payment(pred, sample):
            """Certify the rounded model at a cut, independently of the primal solve.

            Treat every stored binary float as an exact rational. The recorded box
            clipped by the stored halfspaces is maintained by exact intersections.
            A point below the payment must satisfy every tangent cut below.
            """
            rows = [(tuple(map(F, e)), F(b), F(a), F(t)) for e, b, a, t, _ in pred.rows]
            e, b, _, _ = rows[-1]
            pred.exact_poly = clip_poly(pred.exact_poly, e, b + 1)
            poly = pred.exact_poly
            check(poly, "empty rational polygon")
            paid = (
                F(9, 16) * len(rows)
                + F(BETA) / 2 * sum(F(row[4][1]) ** 2 for row in pred.rows)
                + 18 * log_upper(F(pred.D))
            )
            z = tuple(map(F, sample))
            for _ in range(80):
                x, y = z
                value = (
                    (F(BETA) * y * y + F(TAU) * x * x) / 2 + F(pred.lin) * x + F(pred.off)
                )
                g = (F(TAU) * x + F(pred.lin), F(BETA) * y)
                for e, b, a, t in rows:
                    r = max(0, 4 * a - dot(e, z) + b)
                    if r * r > t:
                        value += (r * r - t) / (16 * a * a)
                        g = plus(g, e, -r / (8 * a * a))
                counts["rational payment planes"] += 1
                # Keep value + g.(p-z) <= paid. An empty polygon excludes
                # every such p without using feasibility of the sample.
                poly = clip_poly(poly, times(g, -1), value - dot(g, z) - paid)
                if not poly:
                    counts["rounded model payments certified"] += 1
                    return
                # Any rational evaluation point is valid. Rounding limits bit growth.
                z = tuple(F(float(sum(p[i] for p in poly) / len(poly))) for i in (0, 1))
            raise ArithmeticError(("payment not certified", len(rows)))

        class Predict:
            def __init__(self, box):
                self.poly = box
                self.exact_poly = [tuple(map(F, z)) for z in box]
                self.rows = []
                self.D = 1.0
                self.lin = self.off = self.v2 = self.paid = 0.0
                self.y2 = self.reward = 0.0

            def fg(self, z, price=None, base=None, new=None):
                x, y = z
                val = 0.5 * (BETA * y * y + TAU * x * x) + self.lin * x + self.off
                g = (TAU * x + self.lin, BETA * y)
                for e, b, a, t, _ in self.rows:
                    s = dot(e, z) - b
                    if base is not None:
                        r = 4 * a - dot(e, base) + b
                        if r <= 0:
                            continue
                        t = (0.5 * (r + t / r)) ** 2
                    part = phi(a, s, t)
                    val += part
                    if part:
                        g = plus(g, e, -(4 * a - s) / (8 * a * a))
                if price is not None:
                    u = x - price
                    l = u * u / self.DK
                    den = 1 + sqrt(1 + l)
                    val += BETA * (l / den - log1p(0.5 * l / den))
                    g = plus(g, (BETA * u / (self.DK * den), 0.0))
                if new:
                    e, b = new
                    s = dot(e, z) - b
                    val -= 0.375 * log(s)
                    g = plus(g, e, -0.375 / s)
                return val, g

            def predict(self, price, G):
                self.DK = self.D + 1 / G
                self.price = price
                self.m, _ = minimize(self.poly, lambda z: self.fg(z, price))
                return self.m

            def cut(self, e, star):
                m, c = self.m, self.price
                b = dot(e, m)
                check(
                    dot(e, star) - b >= 2 - 1.0e-7 and hypot(*e) <= 1 + 1.0e-9,
                    "target cut",
                    m,
                    e,
                    star,
                )
                self.poly = clip_poly(self.poly, e, b + 1.0)
                check(self.poly, "empty polygon")
                z, _ = minimize(self.poly, lambda x: self.fg(x, c, m, (e, b)))
                p = plus(z, m, -1)
                a = dot(e, p)
                check(a >= 1 - 1.0e-7, "infeasible update")
                u, u0 = z[0] - c, m[0] - c
                v = u / (self.DK * (1 + sqrt(1 + u * u / self.DK)))
                old = self.D
                self.D += 2 * (u * u + u0 * u0)
                self.v2 += v * v
                self.lin += BETA * v
                self.off -= BETA * v * c
                self.y2 += p[1] * p[1]
                self.reward += v * (star[0] - c)
                for row in self.rows:
                    row[3] += dot(row[0], p) ** 2
                    counts["old_cut_updates"] += 1
                self.rows.append([e, b, a, 0.0, p])
                self.paid += 0.5625 + BETA * 0.5 * p[1] ** 2 + 18 * log(self.D / old)
                sample, primal = minimize(self.poly, self.fg)
                close("transfer", self.fg(z)[0] - primal, 3.0e-5)
                check(primal >= self.paid - 5.0e-5, "primal diagnostic", primal, self.paid)
                rational_payment(self, sample)
                check(self.v2 + 1 / self.D <= 9 + 1.0e-10, "scalar diagnostic")
                xx, xy, yy = 1.0, 0.0, 1.0
                total = 0.0
                for e1, b1, a1, t1, p1 in reversed(self.rows):
                    x, y = e1
                    close(
                        "future_squares",
                        (x * x * (xx - 1) + 2 * x * y * xy + y * y * (yy - 1) - t1)
                        / (1 + t1),
                        1e-8,
                    )
                    total += phi(a1, dot(e1, star) - b1, t1)
                    xx += p1[0] ** 2
                    xy += p1[0] * p1[1]
                    yy += p1[1] ** 2
                ld = log(xx * yy - xy * xy)
                check(
                    total <= 18 * ld + 1.0e-7 and ld <= log(self.D) + self.y2 + 1.0e-7,
                    "reverse count",
                )
                check(
                    0.5 * len(self.rows)
                    <= 0.5 * TAU * star[0] ** 2
                    + BETA * (0.5 * star[1] ** 2 + self.reward)
                    + 1.0e-6,
                    "prefix",
                )
                counts["cuts"] += 1
                return v

        def normal_pdf(z):
            return exp(-z * z / 2) / sqrt(2 * pi)

        @functools.lru_cache(None)
        def rule(m):
            # m points per Gaussian standard deviation. Extend to nine deviations.
            return [(j / m, normal_pdf(j / m) / m) for j in range(-9 * m, 9 * m + 1)]

        class Oracle:
            """f(u)=offset+l*u+k*abs(u). The physical extension is piecewise affine."""

            def __init__(self, l, k, grad):
                self.l, self.k, self.grad = l, k, grad
                self.offset = 37.0
                self.calls = 0

            def batch(self, points):
                endpoints = [p / max(1.0, abs(p)) for p in points]
                self.calls += len(points)
                if self.grad:
                    flip = -1 if sum(endpoints) < 0 else 1
                    ans = []
                    for u in endpoints:
                        check(abs(0.5 * u) < 1, "open ray")
                        # One cell is exact on each such ray, ties may see the batch.
                        slope = self.l + self.k * (1 if u > 0 else -1 if u < 0 else flip)
                        ans.append(slope * u)
                else:
                    self.calls += 1
                    ans = [
                        (self.offset + self.l * u + self.k * abs(u)) - self.offset
                        for u in endpoints
                    ]
                return [(2 + v) * max(1.0, abs(p)) for p, v in zip(points, ans)]

        class Chart:
            def __init__(self, oracle, x, R, A, sigma, mu, correction=0.0):
                self.o, self.x, self.R, self.A = oracle, x, R, A
                self.sigma, self.mu, self.corr = sigma, mu, correction
                # Exact cell integration for the toy oracle by linear interpolation.
                # The analytic cross-check below uses l,k instead of these replies.
                v = oracle.batch([-2.0, -1.0, 0.0, 1.0, 2.0])
                self.base = v[0]
                self.slope = v[1] - v[0]
                self.jumps = [(i - 1.0, v[i + 2] - 2 * v[i + 1] + v[i]) for i in range(3)]
                self.lines = [
                    (v[i] - (i - 2) * (v[i + 1] - v[i]), v[i + 1] - v[i]) for i in range(4)
                ]

            def score(self, y, extra=0.0):
                """Integrate (A.22) on four affine cells, independently of obs().
                Given the standardized sum of the two Gaussian noises, the
                conditional second score is (z^2-1)/s^2. Its first two integrals
                at a cell endpoint use -z phi(z) and -(1+z^2) phi(z)."""
                p = self.x + self.R * y
                s = hypot(self.sigma, self.R * extra)
                lo = lo1 = total = 0.0
                for i, (a, b) in enumerate(self.lines):
                    if i < 3:
                        z = (i - 1.0 - p) / s
                        phi = normal_pdf(z)
                        hi, hi1 = -z * phi, -(1 + z * z) * phi
                    else:
                        hi = hi1 = 0.0
                    total += (a + b * p) * (hi - lo) + b * s * (hi1 - lo1)
                    lo, lo1 = hi, hi1
                return self.A * self.R**2 * (total / (s * s) + self.mu)

            def obs(self, y, extra=0.0):
                """Conditional value, slope and Hessian from an oracle stencil.
                The positive-part integral and its two Gaussian scores are exact."""
                x = self.x + self.R * y
                s = hypot(self.sigma, self.R * extra)
                f, g, h = self.base + self.slope * (x + 2), self.slope, 0.0
                for t, b in self.jumps:
                    z = (x - t) / s
                    w, p = 0.5 * erfc(-z / sqrt(2)), normal_pdf(z)
                    f += b * ((x - t) * w + s * p)
                    g += b * w
                    h += b * p / s
                return (
                    self.A * (f + 0.5 * self.mu * (x * x + (self.R * extra) ** 2)),
                    self.A * self.R * (g + self.mu * x),
                    self.A * self.R**2 * (h + self.mu),
                )

            def exact(self, z):
                a, p = z
                x, l, k = self.x + self.R * a, self.o.l, self.o.k
                s = hypot(self.sigma, p * self.R)
                f, g, h = l * x, l, 0.0
                # 2 max(1,|x|) = |x+1|+|x-1|.
                for v, w in [(x + 1, 1.0), (x - 1, 1.0), (x, k)]:
                    t = erf(v / (sqrt(2) * s))
                    u = sqrt(2 / pi) * exp(-0.5 * (v / s) ** 2)
                    f += w * (v * t + s * u)
                    g += w * t
                    h += w * u / s
                return (
                    self.A * (f + 0.5 * self.mu * (x * x + (self.R * p) ** 2)) - log(p),
                    (
                        self.A * self.R * (g + self.mu * x),
                        self.A * self.R**2 * (h + self.mu) * p - 1 / p,
                    ),
                )

            def target(self):
                # Independent bisections for the reference optimum and correct bin only.
                pl, pu = FLOOR, CEIL
                for _ in range(50):
                    p = (pl + pu) / 2
                    al, au = -LIMIT, LIMIT
                    for _ in range(50):
                        a = 0.5 * (al + au)
                        if self.exact((a, p))[1][0] > 0:
                            au = a
                        else:
                            al = a
                    if self.exact((a, p))[1][1] > 0:
                        pu = p
                    else:
                        pl = p
                return a, p

            def local_pool(self, y, m):
                a, p = y
                pool = [
                    (a + p * w, wt * self.obs(a + p * w)[0], 0.5 * w * w)
                    for w, wt in rule(m)
                ]

                def fg(z):
                    a1, p1 = z
                    t, g, h = 0.0, 0.0, 0.0
                    for v, w, c in pool:
                        u = (v - a1) / p1
                        obs = w * exp(min(40.0, c - u * u * 0.5)) * p / p1
                        t += obs
                        g += u * obs
                        h += (u * u - 1) * obs
                    return t - log(p1), (g / p1, (h - 1) / p1)

                return fg

        LIMIT, FLOOR, CEIL = 8.0, 0.0625, 4.0
        HX, H, RAD = 0.069, 0.049, 0.040
        THETA = RAD / (4 * H)
        TOL = 1.0e-5

        def local(chart, y, cur, b):
            """Refine any suspect local constraint or gap against closed formulas."""
            for m in (1, 2, 4, 8, 16, 32, 64):
                fg = chart.local_pool(y, m)
                ref = chart.local_pool(cur, m)(cur)[0]

                def project(x):
                    v = ((x[0] - y[0]) * H / HX, x[1] - y[1])
                    v = times(v, min(1.0, RAD / max(hypot(*v), 1.0e-25)))
                    return max(-LIMIT, min(LIMIT, y[0] + v[0] * HX / H)), max(
                        FLOOR, min(CEIL, y[1] + v[1])
                    )

                z = y
                for _ in range(90):
                    f, g = fg(z)
                    # Steepest step in local coordinates. The test boxes are inactive.
                    q = project(plus(z, ((HX / H) ** 2 * g[0], g[1]), -0.11 * z[1] ** 2))
                    if dist(q, z) < 1.0e-10:
                        break
                    z = q
                f, g = fg(z)
                val, gg = chart.exact(z)
                err = max(abs(f - val), dist(g, gg), abs(ref - chart.exact(cur)[0]))
                vi = dot(g, plus(z, y, -1)) + RAD * hypot(g[0] * HX / H, g[1])
                fail = f > (1 - THETA) * ref + THETA * b + TOL
                if err > 1.0e-8 or vi > TOL / 100:
                    counts["local_refinements"] += 1
                    if fail and val <= (1 - THETA) * chart.exact(cur)[0] + THETA * b + TOL:
                        counts["spurious_cuts"] += 1
                    continue
                close("local_score", err, 1e-8)
                check(
                    hypot((z[0] - y[0]) * H / HX, z[1] - y[1]) <= RAD + 1.0e-9, "locality"
                )
                if not fail:
                    return z, None
                direction = (-THETA * HX * g[0], -THETA * H * g[1])
                rhs = dot(g, plus(y, z, -1)) + TOL / 3
                check(
                    rhs > 3 * hypot(*direction), "invalid empirical plane", rhs, direction
                )
                # In these tests the plane itself gives the separating normal.
                return cur, times(direction, 1 / hypot(*direction))
            raise AssertionError(("local unresolved", y, cur, err, vi))

        def residual(chart, v, nd, score=False):
            if not score:
                return chart.obs(0.0, 1.0)[2] - fsum(
                    c * chart.obs(t * v, sqrt(1 - t * t))[2] for t, _, _, c in nd
                )
            # Integrate the uniform random index and the inner Gaussian noises.
            return (
                chart.score(0.0, 1.0)
                + chart.corr
                - fsum(
                    c * (chart.score(t * v, sqrt(1 - t * t)) + chart.corr)
                    for t, _, _, c in nd
                )
            )

        def aux(chart, M, S, nd, m, q=0.0, direct=False, score=False):
            """Integrate both independent copies conditional on each shared v.
            direct=True evaluates the tangent at q for a separate drift test."""
            G = dG = tangent = b0 = energy = de = 0.0
            for t, b, g, _ in nd:
                s = sqrt(1 - t * t * S)
                for z, r in rule(m):
                    y = t * M + s * z
                    if score and not direct:
                        h = chart.score(y)
                    else:
                        f, gf, h = chart.obs(y)
                    h += chart.corr
                    G += b * r * h
                    dG += b * t * r * h * z / s
                    b0 += g * t * r * y * h
                    if direct:
                        gf += y * chart.corr
                        tangent += (
                            g
                            * r
                            * (
                                chart.obs(q)[0]
                                + 0.5 * chart.corr * (q * q - y * y)
                                - f
                                + gf * (y - q)
                            )
                        )
            s = sqrt(1 - S)
            for z, r in rule(m):
                v = M + s * z
                # Independence given v lets us take this product of conditional
                # integrals. raw_pair() separately samples the signed probes.
                obs = residual(chart, v, nd, score) * residual(chart, v, nd, score)
                energy += r * obs
                de += r * z * obs / s
            return G, dG, b0, energy, de, tangent

        def refined_aux(chart, M, S, nd, eta):
            ref = aux(chart, M, S, nd, 24)
            prev = None
            for m in (1, 2, 4, 8, 16, 24):
                a = aux(chart, M, S, nd, m, score=True)
                err = max(abs(i - j) for i, j in zip(ref, a)) / eta
                if prev is not None and err < 2.0e-8:
                    close("price_inputs", err, 2.0e-8)
                    return a
                prev = a
                counts["price_refinements"] += 1
            raise AssertionError("price refinement")

        class Mark:
            def __init__(self):
                self.G = None
                self.total = None
                self.b = 1 / 1024

            def move(self, G, D, S):
                V = 1 / (G + 1 / D)
                new = exp(self.b * (25 * S / 32 - V))
                if self.G is not None:
                    before = self.total + self.Q * (G - self.G)
                    check(before > 0 and new <= before + 2e-11, "new scalar mark")
                    counts["scalar_resets"] += 1
                self.G = G
                self.total = new
                self.Q = self.b * V * V * new

        scalar_rule = quadrature_rule(4)

        def tilted(rng, L):
            return rng.choices(
                [z for z, _ in scalar_rule], [p * (1 + z / L) for z, p in scalar_rule]
            )[0]

        def solve(chart, rng):
            nd = nodes(3, 0.5)
            eta = nd[0][0] / 4
            q, pstar = chart.target()
            star = (q / HX, pstar / H)
            optimum = chart.exact((q, pstar))[0]
            b = math.ceil(optimum * 1.0e7) / 1.0e7
            cur = (0.0, 1.0)
            box = [
                (x / HX, y / H)
                for x, y in [(-LIMIT, FLOOR), (LIMIT, FLOOR), (LIMIT, CEIL), (-LIMIT, CEIL)]
            ]
            pred = Predict(box)
            M = S = 0.0
            marks = Mark()
            accepted = 0
            for _ in range(160):
                G, dG, b0, E, bE, _ = refined_aux(chart, M, S, nd, eta)
                check(G > 0.25 and E >= 0, "auxiliary guard")
                marks.move(G, pred.D, S)
                price = (b0 + 10 * bE + 0.05 * dG * marks.Q) / (eta * HX * G)
                m = pred.predict(price, G)
                while True:
                    y = plus(times(cur, 1 - THETA), (HX * m[0], H * m[1]), THETA)
                    z, e = local(chart, y, cur, b)
                    if e is not None:
                        break
                    check(
                        chart.exact(z)[0]
                        <= (1 - THETA) * chart.exact(cur)[0] + THETA * b + 1.01 * TOL,
                        "acceptance",
                    )
                    cur = z
                    accepted += 1
                    counts["acceptances"] += 1
                    if (
                        accepted >= 38
                        or chart.obs(cur[0], cur[1])[0] - log(cur[1]) - b < 2.0e-6
                    ):
                        gap = chart.exact(cur)[0] - optimum
                        close("box_gap", gap, 0.002)
                        return cur
                v = pred.cut(e, star)
                w = v / (5 * G)
                S += w * w
                check(S <= 0.5, "covariance", S)
                M += w * tilted(rng, 8)
                counts["biased_steps"] += 1
            raise AssertionError("toy horizon")

        def integrated(grad, seed):
            rng = random.Random(seed)
            sign = rng.choice([-1, 1])
            o = Oracle(sign * rng.uniform(0.58, 0.78), rng.uniform(0.055, 0.18), grad)
            A, mu, sig = 0.5, 0.28, 0.33
            x, R = 0.0, 1 / sqrt(mu * A)
            before = counts["cuts"]
            for j in range(4):
                A *= 2
                ch = Chart(o, x, R, A, sig, mu)
                a, p = solve(ch, rng)
                x, R = x + R * a, R * p
                check(R > 0 and abs(x) < 5, "frame")
                counts["chart_updates"] += 1
            out = x / max(1.0, abs(x))
            gap = o.l * out + o.k * abs(out) + abs(o.l) - o.k
            check(abs(out) <= 1 and 0 <= gap + 1.0e-12 and gap < 0.55, "projected gap", gap)
            counts["mixed_runs"] += int(counts["cuts"] - before >= 2)
            worst["toy_output_gap"] = max(worst["toy_output_gap"], gap)
            counts["stencil_calls"] += o.calls
            counts["gradient_runs" if grad else "value_runs"] += 1

        def drift(rng):
            ch = Chart(
                Oracle(0.47, 0.27, False),
                rng.uniform(-0.5, 0.6),
                0.79,
                1.2,
                0.6,
                0.24,
                0.11,
            )
            M, S = rng.uniform(-1.3, 1.3), rng.uniform(0.02, 0.21)
            nd = nodes(2, 0.7)
            eta = nd[0][0] / 4
            q = rng.uniform(-1, 1)
            G, dG, b0, E, bE, T = aux(ch, M, S, nd, 8, q, True)
            check(T >= 0, "tangent")
            # Explicitly test the common outer score and an incorrect replacement.
            vals = [(z, wt, residual(ch, M + sqrt(1 - S) * z, nd)) for z, wt in rule(8)]
            wrong = (
                2
                * sum(p * r for z, p, r in vals)
                * sum(z * p * r for z, p, r in vals)
                / sqrt(1 - S)
            )
            check(E >= -1.0e-12, "negative energy")
            if abs(wrong - bE) > 1.0e-5:
                counts["independent_outer_detected"] += 1
            Q = rng.uniform(0.3, 1.5)
            ew, gw = 4.2, 0.7
            c = (b0 + ew * bE + gw * Q * dG) / (eta * HX * G)
            v = rng.choice([-1, 1]) * rng.uniform(0.3, 0.7)
            B, L = 2.0, 9.0
            w = v / (B * G)
            check(S + w * w <= 0.5, "scalar size")
            expected = -(eta * HX / (B * L)) * v * (q / HX - c)
            kept = False
            for m in (1, 2, 3, 4, 6, 8):
                total = 0.0
                opposite = 0.0
                for z, wt in rule(m):
                    G1, _, _, E1, _, T1 = aux(ch, M + w * z, S + w * w, nd, m, q, True)
                    total += (
                        wt
                        * (1 + min(1, max(-1, z / L)))
                        * ((T1 - T) + ew * (E1 - E) + gw * Q * (G1 - G))
                    )
                    opposite += (
                        wt
                        * (1 - min(1, max(-1, z / L)))
                        * ((T1 - T) + ew * (E1 - E) + gw * Q * (G1 - G))
                    )
                if abs(total - expected) < 3.0e-10:
                    close("drift", total - expected, 3.0e-10)
                    counts["drift_identities"] += 1
                    if abs(expected) > 1.0e-5:
                        check(abs(opposite - expected) > 1.0e-5, "reversed bias undetected")
                        counts["reversed_bias_detected"] += 1
                    kept = True
                    break
                counts["drift_refinements"] += 1
            check(kept, "drift unresolved", total, expected)

        def raw_pair(rng, n=5000):
            # Genuine unintegrated two-probe rows, both query points fixed first.
            # Random stencils cover both oracle interfaces. This is a moment
            # diagnostic. It has sampling noise even for correct code.
            o = Oracle(0.25, 0.66, rng.randrange(2))
            ch = Chart(o, 0.23, 0.95, 1.0, 0.81, 0.45, 0.13)
            M, S = 0.94, 0.18
            nd = nodes(1, 0.77)
            true = aux(ch, M, S, nd, 16)
            sq = sqrt(1 - S)
            sums, sqs = [0.0] * 3, [0.0] * 3
            for _ in range(n):
                z = rng.gauss(0.0, 1.0)
                v = M + sq * z
                args = []
                for j in range(2):
                    b = 0.77 if rng.getrandbits(1) else 0.0
                    y = b * v + sqrt(1 - b * b) * rng.gauss(0.0, 1.0)
                    p = ch.x + ch.R * y
                    noise = rng.gauss(0.0, 1.0)
                    args.append((p + ch.sigma * noise, (noise**2 - 1), -2 if b else 2))
                replies = o.batch([a[0] for a in args])
                a, b = [
                    sg * (ch.A * ch.R**2 * (r * score / ch.sigma**2 + ch.mu) + ch.corr)
                    for r, (_, score, sg) in zip(replies, args)
                ]
                for i, u in enumerate((a * b, a * b * z / sq, a * a)):
                    sums[i] += u
                    sqs[i] += u * u
            for i, y in enumerate((true[3], true[4])):
                dev = abs(sums[i] - n * y) / sqrt(max(1.0e-30, sqs[i] - sums[i] ** 2 / n))
                close("pair_studentized", dev, 10.0)
            check(sums[2] / n > true[3] + 1.0, "single-probe variance control")
            counts["single_probe_detected"] += 1
            counts["raw_pairs"] += n

        # Dense symmetric two-by-two matrices are stored in (11,12,22) order.
        I = (1.0, 0.0, 1.0)
        ZERO = (0.0, 0.0, 0.0)

        def add(A, B, t=1.0):
            return tuple(a + t * b for a, b in zip(A, B))

        def scale(A, t):
            return tuple(t * a for a in A)

        def mv(A, v):
            return A[0] * v[0] + A[1] * v[1], A[1] * v[0] + A[2] * v[1]

        def rank(v):
            return v[0] * v[0], v[0] * v[1], v[1] * v[1]

        def pair(A, B):
            return A[0] * B[0] + 2 * A[1] * B[1] + A[2] * B[2]

        def tr(A):
            return A[0] + A[2]

        def eig(A):
            m = tr(A) * 0.5
            s = hypot(A[0] - m, A[1])
            return m - s, m + s

        def inv(A):
            a, b, c = A
            return scale((c, -b, a), 1 / (a * c - b * b))

        def sandwich(A, B):
            x, y = A[:2], A[1:]
            return dot(x, mv(B, x)), dot(x, mv(B, y)), dot(y, mv(B, y))

        def expm(A):
            lo, hi = eig(A)
            if hi - lo < 1.0e-14:
                return scale(I, exp(lo))
            return add(scale(I, exp(lo)), add(A, I, -lo), (exp(hi) - exp(lo)) / (hi - lo))

        def matrix_path(rng, k=32):
            def fresh():
                angle = rng.random() * pi
                return add(
                    scale(I, rng.uniform(0.125, 0.4)),
                    rank((cos(angle), sin(angle))),
                    10 ** rng.uniform(-1.0, 2.0),
                )

            G = fresh()
            D = I
            U = inv(G)
            V = inv(add(G, I))
            spent = ZERO
            b = 1 / 1024
            c = b / 32
            for i in range(k):
                u0, u = [(rng.uniform(-2, 2), rng.uniform(-2, 2)) for _ in range(2)]
                K = inv(add(D, U))
                v = times(mv(K, u), 1 / (1 + sqrt(1 + dot(u, mv(K, u)))))
                z = mv(U, v)
                A = add(scale(spent, c), V, -b)
                P = expm(A)
                Q = scale(sandwich(V, P), b)
                D = add(add(D, rank(u), 2), rank(u0), 2)
                spent = add(spent, rank(z))
                newG = fresh()
                newV = inv(add(newG, inv(D)))
                delta = add(newG, G, -1)
                mark = tr(P) + pair(Q, delta)
                new = tr(expm(add(scale(spent, c), newV, -b)))
                check(new <= mark + 2.0e-11 and mark >= 0, "matrix mark", new, mark)
                check(tr(P) - pair(Q, G) > 0, "low-child mark")
                if abs(P[1] * (V[0] - V[2]) - V[1] * (P[0] - P[2])) > 1.0e-10:
                    counts["noncommuting"] += 1
                counts["matrix_resets"] += 1
                G, U, V = newG, inv(newG), newV
            counts["matrix_paths"] += 1

        def fourier_price(rng):
            """Check vector drift with the parent Q of (A.16), reduced weights
            and a small two-node interpolant, against a second calculation of
            the tilted tangent and unreset marks in an oblique 2D chart.
            F(y)=y'Ky/2 - sum amp*cos(a'y+b). Its Hessian is positive by norm."""
            K = (1.38, 0.19, 1.17)
            waves = [
                ((1.25, 0.74), rng.random() * 4.0, 0.19),
                ((-0.63, 1.42), rng.random() * 5.0, 0.16),
            ]
            check(eig(K)[0] > sum(dot(u, u) * c for u, b, c in waves), "Fourier PSD")
            nd = nodes(2, 0.73)
            eta = nd[0][0] / 4
            M = (rng.uniform(-2, 2), rng.uniform(-2, 2))
            S = (0.14, -0.056, 0.19)
            Q = (0.39, -0.29, 1.4)
            q = (0.63, -0.71)
            ew, gw = 13.0, 0.8
            fq = dot(q, mv(K, q)) / 2 - sum(c * cos(dot(u, q) + b) for u, b, c in waves)
            # Matrix cosine series of the conditional residual. The two factors
            # share V, so their averaged dot product uses sum AND difference waves.
            terms = []
            for u, b, c in waves:
                r2 = dot(u, u)
                terms.append(((0.0, 0.0), b, scale(rank(u), c * exp(-0.5 * r2))))
                for t, _, _, l in nd:
                    terms.append(
                        (
                            times(u, t),
                            b,
                            scale(rank(u), -l * c * exp(-0.5 * (1 - t * t) * r2)),
                        )
                    )
            pairs = []
            for u, b, A in terms:
                for v, e, D in terms:
                    for sign in (1, -1):
                        pairs.append((plus(u, v, sign), b + sign * e, 0.5 * pair(A, D)))

            def evaluate(x, H):
                G = ZERO
                b0 = dq = de = (0.0, 0.0)
                tang = energy = 0.0
                for t, w, g, _ in nd:
                    m, C = times(x, t), add(I, H, -t * t)
                    mat = K
                    hy = mv(K, m)
                    lval = fq + 0.5 * (dot(m, mv(K, m)) + pair(K, C)) - dot(q, mv(K, m))
                    for u, b, c in waves:
                        var = dot(u, mv(C, u))
                        a = dot(u, m)
                        h = c * exp(-0.5 * var)
                        co, si = cos(a + b), sin(a + b)
                        mat = add(mat, rank(u), h * co)
                        hy = plus(hy, u, h * (a * co - var * si))
                        lval += h * ((a - dot(q, u)) * si + (1 + var) * co)
                        dq = plus(dq, u, -w * h * si * t * dot(u, mv(Q, u)))
                    G = add(G, mat, w)
                    b0 = plus(b0, hy, t * g)
                    tang += g * lval
                C = add(I, H, -1)
                for u, b, c in pairs:
                    k = c * exp(-0.5 * dot(u, mv(C, u)))
                    energy += k * cos(dot(u, x) + b)
                    de = plus(de, u, -k * sin(dot(u, x) + b))
                check(tang >= -1.0e-9 and energy >= -1.0e-9, "nonnegative potentials")
                return tang + ew * energy + gw * pair(Q, G), G, b0, de, dq

            # First obtain the parent G, then recompute the price contraction
            # and the old affine value with the resulting parent Q.
            G = evaluate(M, S)[1]
            U = inv(G)
            D = (1.71, 0.24, 1.19)
            V = inv(add(G, inv(D)))
            B, L = 3.0, 9.0
            zeta = 2.0**(-10)
            Ae = add(scale(S, zeta*B*B/32), V, -zeta)
            Q = scale(sandwich(V, expm(Ae)), zeta)
            old, G, b0, de, dq = evaluate(M, S)
            u = (rng.uniform(-1.0, 1.0), rng.uniform(-1.0, 1.0))
            uu = mv(inv(add(D, U)), u)
            v = times(uu, 1 / (1 + sqrt(1 + dot(u, uu))))
            w = times(mv(U, v), 1 / B)
            nextS = add(S, rank(w))
            check(eig(nextS)[1] < 0.5, "2D covariance")
            c = times(mv(U, plus(plus(b0, de, ew), dq, gw)), 1 / (eta * HX))
            drift0 = -eta * HX / (B * L) * dot(v, plus(times(q, 1 / HX), c, -1))
            for m in (1, 2, 4, 8):
                drift1 = fsum(
                    p
                    * (1 + max(-1, min(z / L, 1)))
                    * (evaluate(plus(M, w, z), nextS)[0] - old)
                    for z, p in rule(m)
                )
                if abs(drift1 - drift0) < 5.0e-11:
                    break
                counts["vector_refinements"] += 1
            close("vector_price", drift1 - drift0, 5.0e-11)
            L2 = 16.0
            drift2 = fsum(
                p * (1 + z / L2) * (evaluate(plus(M, w, z), nextS)[0] - old)
                for z, p in quadrature_rule(16)
            )
            close("positive_cubature_price", drift2 - drift0 * L / L2, 5.0e-11)
            counts["Jacobi price drifts"] += 1
            for vec, factor, key in (
                (de, ew, "missing_square_detected"),
                (dq, gw, "missing_mark_detected"),
            ):
                if abs(drift1 - (drift0 - factor * dot(w, vec) / L)) > 1.0e-8:
                    counts[key] += 1
            counts["vector_drifts"] += 1

        def product_tree():
            """Adaptive, coupled stake choices with exact independent step coins."""
            states = {(F(1), F(1)): F(1)}
            for j in range(4):
                nxt = collections.defaultdict(F)
                for (x, y), prob in states.items():
                    for public in [-1, 1]:
                        s = x * (1 if x < y else -1) * public / 3
                        t = y * (1 if y < 2 * x else -1) * public / 2
                        for i in [-1, 1]:
                            for k in [-1, 1]:
                                nxt[x + i * s, y + k * t] += prob / 8
                states = nxt
                check(
                    sum(x * y * prob for (x, y), prob in states.items()) == 1,
                    "product process",
                )
                check(
                    sum(prob for (x, y), prob in states.items() if min(x, y) >= 2)
                    <= F(1, 4),
                    "product tail",
                )
                counts["coupled_states"] += len(states)
            check(
                sum((1 + F(i, 3)) * (1 + F(i, 2)) / 2 for i in [-1, 1]) > 1,
                "shared coin control",
            )

        def ray_ties():
            # Deliberately put the same kink at some queried midpoints. Use four
            # legal whole-batch rules and every chain length in a short range.
            for m in range(1, 41):
                for k in range(m):
                    b = F(2 * k + 1, 2 * m)
                    true = 1 - 2 * b
                    for tie in (F(1), F(-1), F(0), F((-1) ** (m + k), 3)):
                        approx = (m - 1 - 2 * k + tie) / m
                        check(abs(approx - true) <= 2 * F(1, m), "midpoint tie")
                        counts["ray_ties"] += 1

        def guard_controls():
            # Construct actual sharp small-curvature states using a positive
            # Hessian bump. A low G must give a large conditional square.
            for n in (1, 2, 3, 4, 8):
                nd = nodes(n, 0.5)
                M, S = 14.0 / nd[0][0], 0.48

                def H(m, s):
                    return sqrt(2 / (1 + s * s)) * exp(-0.5 * m * m / (1 + s * s))

                G = sum(b * H(t * M, sqrt(1 - t * t * S)) for t, b, _, _ in nd)
                E = 0.0
                for z, wt in rule(8):
                    v = M + sqrt(1 - S) * z
                    E += (
                        wt
                        * (1 - sum(c * H(t * v, sqrt(1 - t * t)) for t, _, _, c in nd)) ** 2
                    )
                check(
                    G < 0.25 and E > 0.9 and G + sqrt(E) >= 1 - 1.0e-9,
                    "low curvature",
                    G,
                    E,
                )
                counts["low_guard_controls"] += 1

        algebra()
        product_tree()
        ray_ties()
        guard_controls()
        for j in range(paths):
            rng = random.Random(19000 + seed + j)
            drift(rng)
            fourier_price(rng)
            raw_pair(rng)
            for _ in range(8):
                matrix_path(rng)
            if j < 4:
                integrated(bool(j % 2), seed + j)
        check(
            counts["mixed_runs"] and counts["old_cut_updates"] and counts["noncommuting"],
            "insufficient exercised paths",
            counts,
        )
        check(
            counts["missing_square_detected"]
            and counts["missing_mark_detected"]
            and counts["independent_outer_detected"]
            and counts["reversed_bias_detected"]
            and counts["single_probe_detected"],
            "mutation control",
        )
        print("Largest absolute drift discrepancy in the scalar test: %.3g" % worst["drift"])


    def phase_paths(rng, trials):
        # Full cheap phases on absolute value + affine examples, including tilted kinks.
        # Smoothed values are closed Gaussian integrals of the perspective extension.
        from math import erfc, pi

        for k in range(max(25, trials // 15)):
            t = rng.choice([-1, 1, 0, rng.uniform(-1, 1)])
            b = rng.choice([0.0, 0.01, 0.38, 0.5, 0.86, 1.0])
            a = (1 - b) * rng.choice([-1, 1])

            def f(x, a=a, b=b, t=t):
                return 2 + b * (abs(x - t) - abs(t)) + a * x

            q = min([-1.0, 1.0, t], key=f)
            x = 0.0
            for delta in [0.5, 0.25, 0.125, 0.0625, 0.03125]:
                sig = delta / 256
                jumps = [(-1, a - b + f(-1)), (t, 2 * b), (1, f(1) - a - b)]

                def smooth(w, jumps=jumps, sig=sig):
                    y, g = -f(-1) * w, -f(-1)
                    for pos, h in jumps:
                        z = (w - pos) / sig
                        mass = erfc(-z / sqrt(2)) / 2
                        y += h * ((w - pos) * mass + sig * exp(-z * z / 2) / sqrt(2 * pi))
                        g += h * mass
                    return y, g

                require(f(x) - f(q) <= 2 * delta + 1e-11, "phase entry")
                require(f(q) - 1e-11 <= smooth(q)[0] <= f(q) + delta / 32, "phase bias")
                s = 1.0
                while s**3 > sig:
                    s /= 2
                theta = s * s
                r = s**3
                v = 0.0
                # Stop when the desired inequality has become true; subsequent accepts only decrease F.
                for _ in range(int(40 / theta)):
                    base = smooth(x)[0]
                    if base - f(q) <= delta * 0.5:
                        break
                    y = (1 - theta) * x + theta * v
                    lo, hi = y - r, y + r
                    if smooth(lo)[1] >= 0:
                        z = lo
                    elif smooth(hi)[1] <= 0:
                        z = hi
                    else:
                        for j in range(55):
                            z = (lo + hi) / 2
                            if smooth(z)[1] < 0:
                                lo = z
                            else:
                                hi = z
                    val, g = smooth(z)
                    drop = base - val
                    require(g * (y - z) >= abs(g) * r - 1e-12, "local boundary inequality")
                    require(
                        drop
                        >= theta * (base - smooth(q)[0])
                        + r * abs(g)
                        + theta * g * (q - v)
                        - 1e-11,
                        "phase tangent",
                    )
                    if drop >= theta * delta / 8:
                        x = z
                        counts["phase accepts"] += 1
                    else:
                        require(g != 0, "nonzero on rejection")
                        new = min(1, max(-1, v - math.copysign(s, g)))
                        require(
                            (v - q) ** 2 - (new - q) ** 2 >= theta - 1e-12, "phase rejects"
                        )
                        v = new
                x = min(1, max(-1, x))
                require(f(x) - f(q) <= delta + 1.0e-11, "phase exits")
        require(
            counts["phase accepts"] > 0 and counts["phase rejects"] > 0, "phase coverage"
        )


    def geometry(rng, trials):
        # Scalar extremal bounds and diagonal Gaussian examples, including floor and ceiling.
        for p in [17, 18, 31, 1000]:
            L = p**4
            for d in [1, 3, 10**4, 10**10]:
                C = 1024 * (isqrt(d - 1) + 1) * p**2
                require(
                    1 / 16 + 40 / C < 0.08 and 0.16 + 0.4 + 1 - log(2) < 1, "handoff gap"
                )
                require(
                    log(80) + 6.25**2 / 2 < 24
                    and 400 * d * 16 * p * p / C <= 6.25 * sqrt(d),
                    "ramp price",
                )
                require(
                    10 / 16 + 1 / (512 * L) < log(2)
                    and (10 * sqrt(L) - 1 / (16 * sqrt(L))) ** 2 / 2 > 30 * L * log(2),
                    "density comparison",
                )
                for g in [0, d / 2, d, 1.0e10 * d]:
                    require(
                        5 * g + 35 * d + 200 * (g + 4 * d) / C <= 40 * (d + g), "all laws"
                    )
        for _ in range(trials):
            p = 10 ** rng.uniform(-9, 9)
            jp = p - 1 - log(p)
            require(jp >= -1e-13 and jp + log(p) >= -1 - 1e-13, "entropy tangent")
            require(2 * jp + log(p) > log(2) - 1 - 1e-12, "doubling minimum")
            if p >= 1:
                require(log(p) <= sqrt(2 * max(0, jp)) + 1e-12, "positive log")
            lam = 10 ** rng.uniform(-14, 7)
            C = 2048.0
            x = max(1 / 16, min(C, 1 / sqrt(lam)))
            E = max(0, x * x * lam - 1)
            D = max(0, 1 - x * x * lam)
            gap = lam * (1 - x * x) / 2 + log(x)
            require(15 * E + (1 - 1 / C) * D <= gap + 1.0e-9, "spectral transfer")
            y = 1 + rng.uniform(-0.032, 0.032)
            m = rng.uniform(-1, 1)
            r4 = -1.5 * log(y) - 0.5 * log(4 - 3 * y) + 6 * m * m / (4 - 3 * y)
            require(
                -1e-12 <= r4 <= 10 * (y - 1) ** 2 + 7 * m * m + 1.0e-12,
                "local likelihood ratio",
            )
            # Ordinary Gaussian reweighting and drift use different likelihoods.
            v = rng.uniform(-2, 2)
            A = rng.uniform(-2, 2)
            B = rng.uniform(-2, 2)
            q = rng.uniform(-1, 1)

            def extension(z, q=q):
                p = max(1, abs(z))
                return p * (2 + q * (z / p))

            require(
                extension(v * A + (1 - v) * B)
                <= v * extension(A) + (1 - v) * extension(B) + 1.0e-10
                if 0 <= v <= 1
                else abs(extension(A) - extension(B)) <= 5 * abs(A - B) + 1.0e-10,
                "perspective checks",
            )


    def rotated_tests():
        """Rational rotations of diagonal SPD geodesics and rounded parent curvature.
        Along a fixed eigenbasis these dyadic powers are points of a geodesic
        for the affine-invariant metric. The algorithm uses Euclidean coordinates.
        """
        I = eye(2)

        def rot(x):
            f = (1 - x * x) / (1 + x * x)
            g = 2 * x / (1 + x * x)
            return [[f, -g], [g, f]]

        def frame(a, b, T):
            return mul(T, mul(diag([a, b]), transpose(T)))

        for k in (0, 1, 4, 10, 24, 52, 99):
            for r in (F(0), F(1, 7), F(1, 2), F(1, 2**25), F(999, 1000)):
                P = rot(r)
                O = rot(r + F(1, 3))
                M = 2**k
                require(mul(P, transpose(P)) == I, "orthogonal change")
                R = frame(F(M), F(1, M), P)
                require(mul(R, frame(F(1, M), F(M), P)) == I, "SPD inverse")
                G = add(R, I, F(1, 8))
                D = frame(F(1), F(M), O)
                J = inv(D)
                V = inv(add(G, J))
                for t in (F(0), F(1, 2**100), F(1, 3), F(2**90)):
                    h = [t, -t / 2]
                    u = mv(P, h)
                    A = outer(u)
                    S = inv(add(D, A, 2))
                    L = mul(V, mul(sub(J, S), V))
                    measured = add(G, outer([F(1, 3), F(2, 3)]), F(1, 2**90))
                    K = inv(add(D, inv(measured)))
                    z = mv(V, mv(J, u))
                    require(
                        psd(add(scale(L, 9), outer(z), -1 / (1 + dot(u, mv(K, u))))),
                        "empirical column",
                    )
                    V0 = inv(add(measured, J))
                    err = mv(sub(V, V0), mv(J, u))
                    require(
                        dot(err, err) <= (1 + dot(u, mv(K, u))) * (F(192, 2**90)) ** 2,
                        "rounded resolvent",
                    )
                # Floor, ceiling and interior eigenvalues. E and depletion have opposite signs.
                C = F(2**14)
                floor = F(1, 16)
                for x, y in ((floor, C), (floor, F(1)), (F(1, 2), C), (F(1), F(2))):
                    P0 = frame(x, y, P)
                    E = frame(F(1, 15) if x == floor else F(0), F(0), P)
                    depletion = frame(F(0), F(1, 2) if y == C else F(0), P)
                    Z = sub(scale(E, 16), scale(depletion, 1 / C))
                    H = mul(inv(P0), mul(sub(add(I, E), depletion), inv(P0)))
                    require(sub(mul(H, P0), inv(P0)) == Z, "spectral signs")
                    require(
                        tr(mul(Z, sub(I, P0))) == 15 * tr(E) + (1 - 1 / C) * tr(depletion),
                        "spectral trace identity",
                    )
                    rotated = mul(R, P0)
                    require(mul(inv(P0), inv(R)) == inv(rotated), "physical frame order")
        # Check precision and bias inequalities on a logarithmic scale.
        for h in [17, 20, 1000, 10**6]:
            lam = h**4
            require(257 * lam < (3800 - 3000 - 1) * lam * log(2), "settlement rounding")
            require(
                9 * (F(1, 32768) + 144 * F(1, 32768) ** 2) < F(1, 1024), "rank coefficients"
            )
            require(2 * F(1, 1024) ** 2 < F(1, 8192), "inverse coefficients")
            require(
                160000 - 2 * 48300 - 24000 > 20 and 300000 - 161000 > 1000,
                "sampling margins",
            )
            require(
                201 + (1 - 192000) / 2 < -30000 and 200 - 48000 < -30000, "clipping margins"
            )
            require(
                2 * (128 * lam) * 6 - 18 * lam - 2 * log(256 * lam, 2) > 1000 * lam,
                "Hermite root",
            )
            require(5 * sqrt(2) * 9 * sqrt(exp(1)) < 4096 / 32, "signed Taylor margin")


    def phase_scales():
        """Exact finite substitutions in the phase diagram, including ancillary Euclidean lower examples."""
        for alpha in (F(1, 20), F(1, 6), F(24, 100), F(1, 4), F(26, 100), F(1), F(8)):
            descent, boundary, frame = 2 * alpha, (1 + 2 * alpha) / 3, F(1, 2)
            power = min(descent, boundary, frame)
            require(power == (descent if alpha < F(1, 4) else frame), "power exponents")
        for j in (1, 2, 4, 8, 16, 31, 63, 127, 257):
            # Final phase at epsilon = d^(-1/4), with d an exact fourth power.
            d = 1 << (4 * j)
            bits = (2 * d).bit_length()
            window = F(isqrt(bits), 1024 * (1 << (3 * j)))
            s = F(1)
            while s**3 > window:
                s /= 2
            steps = 40 / (s * s)
            require(
                s**3 <= window < 8 * s**3
                and steps**3 * bits < 4 * 40**3 * 8192**2 * isqrt(d)**3,
                "boundary logarithmic saving",
            )
        for h in (17, 18, 27, 64, 127, 1000, 10**5):
            lam = h**4
            k = lam.bit_length() - 1
            nu = 1 + isqrt((lam - 1) // k)
            for d in (1, 2, 3, 64, 65, 10**20 + 1):
                d0 = isqrt(d - 1) + 1
                H = d0 * h * h * (1 + isqrt(nu - 1))
                rounds = 4 * lam * (2 * (2**70 * lam * H) + 2)
                # Fourth powers clear the fractional exponents and the log divisor.
                scale4 = d0**4 * lam**11
                require(
                    2**(4 * 73) * scale4 <= k * rounds**4 < 2**(4 * 76) * scale4,
                    "frame logarithmic saving",
                )
        for j in (16, 20, 24):
            d, t = 1 << (4 * j), F(1, 1 << j)
            # Q=d^3 gives U <= 8+24j. This t is an admissible upper choice.
            require(t * t * d >= 16 * (8 + 24 * j), "finite angular bound")
            b = 1 - t
            s = b / (1 + 3 * t)
            M = b / (1 + t)
            for n in (1, 2, 3, 4, 8, 16, 32, 64):
                a2 = (1 - F(1, d))**2 / sum(b**(2*i) for i in range(n))
                gap2 = M**2 * a2 * (b * s)**(2 * (n - 1))
                retained = (1 - F(3, d*d)) * (1 - F(1, 500*d))
                require(
                    (n + 1) * gap2 * retained**2 > 1, "exact reciprocal lower",
                )



    rng = Random(20261222)
    phase_scales()
    metric_tests(rng, 800)
    true_column_tests()
    check_constants()
    rotated_tests()
    quadrature()
    quadrature_numeric()
    boundary_tests(rng)
    obstruction_tests()
    chart_tests(20261222, 10)
    phase_paths(rng, 800)
    geometry(rng, 800)
    print("Gaussian calculations and reduced trajectories completed.")


def stress_checks():
    """Independent finite stress tests and negative controls.

    Exact unless explicitly labeled floating. Small two-slab active-set
    examples test the resampling inequality outside the size hypotheses.
    A separate compressed construction uses admissible sparse parameters.
    """
    from fractions import Fraction as Q
    from collections import Counter
    from itertools import combinations, product
    from functools import lru_cache
    from math import isqrt, gcd, ceil, fsum, comb
    from random import Random

    PS=(Q(1), Q(3,2), Q(2), Q(3), Q(4), Q(10), None)
    H=Q(1,2)
    P4=Q(1,4)
    hits=Counter()
    def expect(x, label, *who):
        if not x:
            raise ArithmeticError((label,who))
        hits[label]+=1
    def rec(p):
        return 1/p if p else Q(0)
    def name(p):
        return str(p) if p else 'inf'
    def point(p,a):
        if a>=P4: return H
        if p and p<=2: return 2*a
        if p and (3*p-2)*a<=1: return p*a
        return (1+2*a)/3

    def primal(beta,a):
        # Vertex enumeration over (log_d N,log_d B), retaining the size constraints.
        # For the dense row restrict b<=0.
        gamma=max(0,H-beta)
        rows=[(-1,0,0),(0,-1,0),(-1,1,0),(0,2,1),(1,1,1),
              (1,gamma,H),(H,-gamma,a)]
        if beta>=H: rows.append((0,1,0))
        vertices=set()
        for (l,r,z),(f,g,o) in combinations(rows,2):
            det=l*g-r*f
            if not det: continue
            x=Q(z*g-r*o,det)
            b=Q(l*o-f*z,det)
            if all(c*x+d*b<=e for c,d,e in rows):
                vertices.add((x,b))
        return max(vertices)

    def branch_grid():
        # Neighbors, the two change points, arbitrarily fine probes, large accuracy.
        for p in PS+(Q(10001,5000),Q(19999,10000),Q(10**9)):
            beta=rec(p)
            a0=1/(3*p-2) if p and p>2 else Q(0)
            grid={Q(1,10**15),Q(1,100),Q(1,8),Q(1,6),Q(1,2),Q(1),Q(13),P4}
            for c in [a0,P4]:
                for t in [Q(1,1000),Q(1,10**14),Q(0)]:
                    grid.update((c-t,c+t))
            if a0: grid.update((a0/2,(a0+P4)/2))
            for a in sorted(v for v in grid if v>0):
                x,b=primal(beta,a)
                # Derive upper powers independently from R, U, physical bias and descent.
                values=[H, Q(2,3)*(max(0,H-beta)+beta+a)]
                if p: values.append(max(2,p)*a)
                expect(x==min(values)==point(p,a),'LP vertex vs upper and branch',p,a,x,b)
                if beta<H:
                    expect((b==x)==(a<=a0),'first knot support',p,a,x,b)
                    expect((b==0)==(a>=P4),'second knot support',p,a,x,b)
            for a in [Q(1,8),P4,Q(1),Q(5)]:
                wide=(1+2*a)/3
                if a>P4:
                    expect(wide>H and point(p,a)==H,'reject extended cube curve',p,a)

    def lcm(a,b):
        return a*b//gcd(a,b)
    def ilog(n):
        return n.bit_length()-1
    def floor_power(D,s,r,A=0):
        # d=2^D+s with s=-1 or +1. For 0<r<=1, |d^r-2^(D*r)|<1
        # (<=1 at r=1). D*r and A are chosen integral, 2^A divides 2^(D*r).
        if r==0: return 1
        e=Q(D*r)-A
        expect(0<r<1 and e.denominator==1 and e>0,'non-dyadic floor conditions')
        return (1<<int(e))-(s<0)

    def finite():
        # Qwidth+1=d^9. Use ln2 in (.69,.70), ln(10^6) in (13,14).
        # Neither d nor the resulting row count is forced to be a power of two.
        for p in PS:
            beta=rec(p)
            a0=1/(3*p-2) if p and p>2 else 0
            grid={Q(1,84),Q(1,8),P4-Q(1,84),P4,P4+Q(1,84),Q(1,2),Q(1),Q(2)}
            if a0: grid.update([a0/2,a0-Q(1,84),a0,a0+Q(1,84),(a0+P4)/2])
            for a in sorted(grid):
                x,b=primal(beta,a)
                base=lcm(x.denominator,b.denominator)
                D=base*ceil(Q(50000,base))
                while True:
                    lo=13*100+15*(D-1)*69
                    hi=14*100+15*(D+1)*70
                    k=1
                    while 100*k<hi: k*=2
                    if 50*k<lo: break
                    D+=base
                for s in (-1,1):
                    d=(1<<D)+s
                    if beta>=H:
                        # For a>=1/4 the sqrt(d/k) branch is always smaller.
                        N=isqrt(d//(k<<20))
                        if a<P4: N=min(N,floor_power(D,s,2*a,10))
                        B=1
                        C=2
                    else:
                        A=ceil(8*p) if p else 8
                        N=floor_power(D,s,x,A*ilog(k))
                        B=min(N,floor_power(D,s,b))
                        C=8*k
                    m=d//B
                    expect(1<=B<=N and m*B<=d<(m+1)*B and m>=B,'integer geometry')
                    if B==1:
                        expect((1024*N)**2*k<=m,'dense hiding')
                    else:
                        expect(m>=2**18*N*k,'matrix budget')
                        # Use a lower bound for B^(2 beta), then square N delta <= 1/128.
                        bpow=1<<int(2*beta*ilog(B))
                        expect((N*(1<<29)*k*k)**2<=m*bpow,'sparse hiding',p,a,s)
                    # Sufficient binary lower bound for a_gap^2 * d^(2 alpha).
                    e=int(2*a*ilog(d)+max(0,1-2*beta)*ilog(B))
                    lower=floor_power(D,s,2*a) if beta>=H and a<P4 else (1<<e)
                    expect((16*C)**2*N<=lower,'gap vs tolerance',p,a,s)
                    expect(m<=d and 2*m*1024<4096*d,'dilation incl both radii')
                    expect(3200*(d**9)*d**3<10**6*(d**9)*d**6,'failure union')
                    hits['non-dyadic instances']+=1

    def norm(v,p):
        if not p: return max(map(abs,v))
        a=max(map(abs,v))
        if not a: return 0.
        return a*fsum((abs(x)/a)**float(p) for x in v)**float(1/p)
    def dot(v,w):
        return sum(a*b for a,b in zip(v,w))
    def difference(x,y):
        return tuple(a-b for a,b in zip(x,y))
    def scale(a,x):
        return tuple(a*y for y in x)
    def geometry():
        rnd=Random(8519)
        for p in PS:
            beta=rec(p)
            q=1/(1-beta) if beta!=1 else None
            for d in (2,3,17,127):
                R=d**float(max(H-beta,0))
                U=d**float(max(beta-H,0))
                # f is a max of affine supports, with a dual-unit flat slope and spikes.
                flat=[d**float(beta-1)]*d
                forms=[(flat,-0.2),([1.]+[0.]*(d-1),0.),([-1.]+[0.]*(d-1),-0.3)]
                expect(all(abs(norm(v,q)-1)<2e-13 for v,_ in forms),'floating dual normalization')
                def f(u):
                    expect(norm(u,p)<=1+1e-12,'floating feasible oracle')
                    return max(dot(v,u)+c for v,c in forms)
                def E(x):
                    t=max(1.,norm(x,p))
                    return t*(2.+f(scale(1/t,x))-f([0.]*d))
                def G(z):
                    return (E(scale(R,z))-2)/(5*R*U)
                for _ in range(45):
                    x,y=([rnd.uniform(-7,7) for j in range(d)] for i in range(2))
                    if _%3==0: x=[0.]*(d-1)+[10**6]
                    w=rnd.uniform(0.,1.)
                    z=[w*u+(1-w)*v for u,v in zip(x,y)]
                    expect(G(z)<=w*G(x)+(1-w)*G(y)+1e-9 and
                           abs(G(x)-G(y))<=norm(difference(x,y),2)+1e-10,'floating convex extension')
                    u=scale(1/norm(y,p),y)
                    expect(norm(u,2)<=R+1e-12 and
                           abs(5*R*U*G(scale(1/R,u))-(f(u)-f([0.]*d)))<1e-11,
                           'floating normalized pullback')
                # Negative controls: a cube vertex leaves the unit 2-ball without R,
                # an l1 dual-unit slope has 2-norm sqrt(d), not 1.
                if p is None: expect(norm([1.]*d,2)>1 and R>1,'floating reject cube with unit Euclidean radius')
                if p==1: expect(norm(flat,2)>1 and U>1,'floating reject wrong l1 Lipschitz conversion')
        for M in (1,2,3,5,7,11):
            # All choices of tie signs at all M simultaneous kinks, including extremes.
            mid=[Q(2*j+1,2*M) for j in range(M)]
            expect(all(0<t<1 for t in mid),'strict interior only')
            weights=[Q(2**j,2**M-1) for j in range(M)]
            slope=[sum(w*(int(t>b)-int(t<b)) for b,w in zip(mid,weights)) for t in mid]
            target=sum(w*(1-2*b) for b,w in zip(mid,weights))
            for signs in product([-1,1],repeat=M):
                integral=(sum(slope)+dot(signs,weights))/M
                expect(abs(integral-target)<=Q(1,M),'all simultaneous midpoint ties')
        huge=10**400
        expect((huge+Q(2,19))-huge==Q(2,19),'baseline before rounding')

    # Independent active-set solver for the tiny q=1 polytope. Scale the target
    # 8(y-h) and the right hand sides by 32 to make every input integral.
    OLD=((1,0,1,0),(0,1,0,-1))
    FACETS=[(scale(s,u),16) for u in OLD for s in (-1,1)]
    FACETS += [(tuple(s*int(i==j) for j in range(4)),32) for i in range(4) for s in (-1,1)]
    FACETS += [(a,64) for a in product((-1,1),repeat=4)]
    @lru_cache(None)
    def det(A):
        if not A: return 1
        if len(A)==1: return A[0][0]
        return sum((-1)**i*c*det(tuple(r[:i]+r[i+1:] for r in A[1:]))
                   for i,c in enumerate(A[0]) if c)
    @lru_cache(None)
    def normals(ids):
        rows=tuple(FACETS[i][0] for i in ids)
        L=tuple(tuple(dot(u,v) for u in rows) for v in rows)
        de=det(L)
        if not de: return 0,(),()
        adj=tuple(tuple((-1)**(i+j)*det(tuple(r[:j]+r[j+1:] for r in L[:i]+L[i+1:]))
                        for j in range(len(L))) for i in range(len(L)))
        return de,adj,rows

    @lru_cache(None)
    def tiny(z):
        y=scale(256,z)
        y=tuple(int(v) for v in y)
        expect(scale(256,z)==y,'exact input grid')
        deficits=tuple(dot(u,y)-b for u,b in FACETS)
        order=sorted(range(len(FACETS)),key=lambda i:-deficits[i])
        for size in range(5):
            for active in combinations(order,size):
                ids=tuple(sorted(active))
                den,adj,rows=normals(ids)
                if not den: continue
                rhs=[deficits[i] for i in ids]
                lam=tuple(dot(r,rhs) for r in adj)
                if min(lam,default=0)<0: continue
                v=[den*c for c in y]
                for w,g in zip(lam,rows):
                    for i in range(4): v[i]-=w*g[i]
                if any(dot(g,v)>den*c for g,c in FACETS): continue
                expect(all(dot(g,v)==den*FACETS[j][1] for g,j in zip(rows,ids)),
                       'exact primal and dual certificate')
                v=scale(Q(1,32*den),v)
                coeff=[Q(0),Q(0)]
                for j,w in zip(ids,lam):
                    if j<4: coeff[j//2]+=Q(w*(-1 if j%2==0 else 1),256*den)
                return (dot(z,v)-dot(v,v)/16)/2,coeff
        raise ArithmeticError('active-set search failed')

    def flips():
        # m=B=2 is deliberately below the asymptotic threshold. (21) and (23)
        # are algebraic identities/inequalities independent of that threshold.
        opts=((-1,0),(1,0),(0,-1),(0,1))
        cols=tuple(a+b for a,b in product(opts,repeat=2))
        fails_wrong=0
        joint=0
        for y in [(0,0,0,0),(1,0,1,0), (10**12,-10**11,10**12,10**11),
                  (10**14,0,0,0), (Q(5,32),Q(-7,32),Q(19,32),Q(-1,32)),
                  (Q(5,8),Q(1,4),Q(-1,8),1)]:
            vals={h:tiny(difference(y,h)) for h in cols}
            mu=sum(a for a,b in vals.values())/16
            V={}
            for h in cols:
                z,c=vals[h]
                joint+=int(all(c))
                r=difference(difference(y,scale(c[0],OLD[0])),scale(c[1],OLD[1]))
                wrong=difference(r,h)
                chi=lambda u,i:min(1,abs(u[i]))
                ij=[i for i,x in enumerate(h) if x]
                val=Q(0)
                for j in (0,2):
                    i=j+int(h[j]==0)
                    for o in opts:
                        hp=h[:j]+o+h[j+2:]
                        ip=j+int(o[0]==0)
                        inc=vals[hp][0]-z
                        expect(inc<=chi(r,i)+chi(r,ip) and abs(inc)<=1,'two-slab swaps')
                        fails_wrong+=int(inc>chi(wrong,i)+chi(wrong,ip))
                        val+=max(Q(0),inc)**2/4
                V[h]=val
                expect(val<=2*sum(chi(r,i)**2 for i in ij)+sum(chi(r,i)**2 for i in range(4)),
                       'resampled residual variance')
            signed_moments({h:t[0] for h,t in vals.items()}, V, ONE)
            for j in (1,2,3,4,5,8):
                a=sum(abs(v[0]-mu)**(2*j) for v in vals.values())/16
                b=(sum(abs(v[0]-mu)**j for v in vals.values())/16)**2
                c=sum(V[h]*(abs(vals[h][0]-mu)+1)**(2*j-2) for h in cols)/16
                expect(a<=b+j*j*c,'oriented moments')
        expect(fails_wrong==103 and joint==53,'reject subtracting fresh column')
        print('Exact small polytope: %d joint nonzero slab multipliers, %d violations with wrong residual.'%(joint,fails_wrong))

    def saturated():
        # Simultaneously binding finite-q budget and two old slabs, genuine scales.
        # Identical rows are recorded by multiplicity. Each group has B coordinates.
        # h_0,h_1,h_2 choose distinct positions 0,1,2, with positive signs.
        d=1<<288
        k=2048 # Qwidth+1=d^3, 13+9*288*.69>1024 and 14+9*288*.70<2048
        t=Q(16*k,1<<144)
        for p in (3,4,10,None):
            B=1<<p if p else 8
            N=B
            m=d//B
            q=Q(p,p-1) if p else Q(1)
            amp=Q(2,B) if p else Q(1,B)
            root=H if p else 1
            expect((not p or root**(p-1)==amp) and amp*root*B==1,'exact q budget saturation')
            expect(m>=2**18*N*k and (128*N*(1<<22)*k*k)**2<=m,'genuine sparse parameters')
            frac=(1+t/amp)/2
            expect((m*frac).denominator==1 and 0<frac<1,'integral row multiplicities')
            lam=Q(1,4)
            c=(2**65,-2**40)
            raw=primal_val=dual_val=cost=Q(0)
            sl=[Q(0),Q(0)]
            for weight,sgn in ((frac,1),(1-frac,-1)):
                for j,count in [(0,1),(1,1),(2,B-2)]:
                    sign=(sgn,-sgn,1)[j]
                    v=sign*amp
                    x=v/8+sign*lam*q*root+(c[j] if j<2 else 0)
                    z=x-(c[j] if j<2 else 0)
                    expect(0<abs(v)<1 and z-v/8==lam*q*root*sign,'exact KKT coordinate')
                    if j<2: sl[j]+=weight*v
                    raw+=count*weight*v*z
                    cost+=count*weight*v*v/16
                    primal_val+=count*weight*(v*x-v*v/16)
                    dual_val+=count*weight*(v*z-v*v/16-lam*amp*root)
            expect(sl==[t,-t] and min(c[i]*sl[i] for i in range(2))>0,'opposite binding slabs')
            dual_val+=lam+t*sum(map(abs,c))
            expect(dual_val==primal_val==raw-cost+t*sum(map(abs,c)) and 0<primal_val<1,
                   'exact duality at huge prefix spike')
            # y=x+h_2. K(h_2)=1 implies W(y)<=W(x)+1<2.
            expect(1+primal_val<2 and c[0]>10**18,'large query in small-score regime')

    def local():
        # Nonorthogonal dense columns. A small dyadic fraction of rows is replaced
        # by all-plus signs, so every distinct correlation is delta/8, not zero.
        m=1<<160
        k=1024
        t=Q(8*isqrt(k),isqrt(m))
        r=Q(1,1024*m*m)
        N=5
        rho=t/8
        expect((m*(1-rho)/2**N).denominator==1 and (m*rho).denominator==1 and
               N*t<=Q(1,128),'nonorthogonal exact multiplicities')
        signs=list(product((-1,1),repeat=N))+[(1,)*N]
        weights=[(1-rho)/2**N]*(2**N)+[rho]
        def inner(v,w):
            return sum(s*a*b for s,a,b in zip(weights,v,w))
        cols=tuple(zip(*signs))
        expect(all(inner(x,y)==(1 if i==j else rho)
                   for i,x in enumerate(cols) for j,y in enumerate(cols)),'dense correlated Gram')
        # A proper exact radius certificate, not an inference from sampled outputs.
        # At zero the unshifted relaxed optimizer is zero and each translated one is
        # -h_j. Throughout ||y||<=r, every translated coordinate stays saturated.
        expect(r<Q(7,8) and 8*r/isqrt(m)<t/2 and rho<t/2 and
               2*r/isqrt(m)<4*t and 2*r/isqrt(m)<Q(15,16)-4*N*t-r/isqrt(m),
               'whole dense ball certificate')
        for j,h in enumerate(cols):
            expect(all(abs(inner(h,g))<=t/2 for l,g in enumerate(cols) if l!=j),
                   'all translated omitted slabs')
            y=scale(-1,h)
            expect(inner(y,y)-inner(y,y)/16==Q(15,16) and
                   inner(y,scale(t,y))-inner(scale(t,y),scale(t,y))/16<t,
                   'reject putting own slab back')
        # Comparator and scaling including the extra smoothing radius.
        u=tuple(map(sum,signs))
        expect(inner(u,u)==N+N*(N-1)*rho,'correlated comparator')
        for p in PS:
            beta=rec(p)
            ratio_power=Q(1,2**(160*(beta.denominator-beta.numerator)+beta.denominator))
            expect(ratio_power<1 and
                   (Q(15,16)-4*N*t-r/isqrt(m)-2*N*t)/4-Q(1,256)-Q(1,4096)>Q(1,8),
                   'smoothed margin')
            expect((inner(u,u)<=4*N if p and p<=2 else max(map(abs,u))**2<=(8*k)**2*N),
                   'dense p comparator')

    # No numerical linear algebra library. Use the adjugate and all principal
    # minors, so near rank-one equalities are decided exactly.
    I=tuple(tuple(Q(i==j) for j in range(3)) for i in range(3))
    def add(A,B,c=1):
        return tuple(tuple(a+c*b for a,b in zip(r,s)) for r,s in zip(A,B))
    def sm(c,A):
        return tuple(scale(c,r) for r in A)
    def outer(v):
        return tuple(scale(x,v) for x in v)
    def mv(A,v):
        return tuple(dot(row,v) for row in A)
    def mat(A,*rest):
        for B in rest:
            A=tuple(tuple(dot(r,s) for s in zip(*B)) for r in A)
        return A
    def inv(A):
        return tuple(tuple(Q((-1)**(i+j)*det(tuple(r[:i]+r[i+1:] for r in A[:j]+A[j+1:])),det(A))
                           for j in range(3)) for i in range(3))
    def psd(A):
        return (A==tuple(zip(*A)) and all(det(tuple(tuple(A[i][j] for i in idx) for j in idx))>=0
                       for l in (1,2,3) for idx in combinations(range(3),l)))

    def settlement():
        rnd=Random(4213)
        def vec():
            return tuple(Q(rnd.randrange(-6,7),rnd.randrange(1,6)) for _ in range(3))
        neg=0
        for trial in range(45):
            D=add(I,outer(vec()),(1,2**20,2**135)[trial%3])
            G=add(sm(Q(1,8),I),outer(vec()))
            Ghat=add(G,outer(vec()),Q(1,1<<72))
            Gn=add(sm(Q(1,8),I),outer(vec()),(0,2**18,1)[trial%3])
            R=inv(D)
            K=inv(add(D,inv(Ghat)))
            V=inv(add(G,R))
            w=vec()
            a=dot(w,mv(K,w))
            h=Q(1,2)
            while a*h*h>=1: h/=2
            u=scale(2*h/(1-a*h*h),w)
            b=(1+a*h*h)/(1-a*h*h)
            expect(b**2==1+dot(u,mv(K,u)) and mat(D,R)==I,'rational noncommuting data')
            u0=vec() if trial%2 else (0,0,0)
            Rn=inv(add(add(D,outer(u),2),outer(u0),2))
            Vn=inv(add(Gn,Rn))
            dG=add(Gn,G,-1)
            E=add(Vn,V,-1)
            A=mat(V,dG,V)
            L=mat(V,add(R,Rn,-1),V)
            expect(add(E,A)==add(L,mat(E,add(Gn,Rn),E)),'exact inverse settlement')
            z=scale(1/(1+b),mv(V,mv(R,u)))
            measured=scale(1/(1+b),mv(inv(Ghat),mv(K,u)))
            expect(measured==scale(1/(1+b),mv(inv(add(Ghat,R)),mv(R,u))),'exact measured column')
            W=outer(z)
            expect(psd(add(sm(9,L),W,-1)),'rank charge in dimension three')
            zeta=Q(1,1024)
            X=sm(zeta,add(sm(Q(1,32),W),E,-1))
            expect(psd(add(sm(zeta,A),add(X,mat(X,X)),-1)),'noncommuting square in dimension three')
            if not trial%2:
                # Using G^-1 R u rather than (G+R)^-1 R u changes its line.
                bad=scale(1/(1+b),mv(inv(G),mv(R,u)))
                neg+=int(not psd(add(sm(9,L),outer(bad),-1)))
        expect(neg==23,'reject unshifted column')
        print('Wrong inverse in the rank charge fails in %d of 23 rank-one trials.'%neg)
        det.cache_clear()

    @lru_cache(None)
    def normal(j):
        return 1 if j==0 else 0 if j%2 else (j-1)*normal(j-2)
    def moment(j,mu,var):
        return sum(comb(j,b)*mu**(j-b)*normal(b)*var**(b//2) for b in range(0,j+1,2))
    def monic_hermite(m):
        t,u=[1],[0,1]
        for j in range(1,m):
            v=[0]+u
            for i,x in enumerate(t): v[i]-=j*x
            t,u=u,v
        return u
    def remainder(j,h):
        p=[0]*j+[1]
        while len(p)>=len(h):
            u=p[-1]
            for i,b in enumerate(reversed(h)): p[-1-i]-=u*b
            p.pop()
        return sum(v*normal(i) for i,v in enumerate(p))

    def drift():
        # Quadrature moments by polynomial division modulo the Jacobi polynomial.
        # The n-point rule evaluates any polynomial like its remainder. This
        # calculation uses no approximate roots, no walk count, and no path sampling.
        for m in (4,9,16):
            h=monic_hermite(m)
            moments=[remainder(j,h) for j in range(2*m+1)]
            L=4*isqrt(m)
            tilted=[moments[i]+Q(moments[i+1],L) for i in range(2*m)]
            expect(all(tilted[j]==normal(j)+Q(normal(j+1),L) for j in range(2*m-1))
                   and tilted[-1]!=Q(normal(2*m),L),'tilted degree boundary')
            for t in (Q(0),Q(1,64),Q(1)):
                for u,s,w in [(Q(-8,3),Q(1,9),Q(-1,11)),(Q(0),Q(1,5),Q(1,32))]:
                    v=1-t*t*s
                    for j in range(min(2*m-1,19)):
                        lhs=sum(comb(j,i)*(t*w)**i*tilted[i]*moment(j-i,t*u,v-t*t*w*w)
                                for i in range(j+1))
                        rhs=moment(j,t*u,v)+(j*t*w*moment(j-1,t*u,v)/L if j else 0)
                        expect(lhs==rhs,'exact affine Gaussian drift')
        # Conditional product with arbitrary coupled decisions made before each
        # fresh coin. Immediate stopping at zero or a nonnegative markdown allowed.
        base=[Q(4,7),Q(2),Q(1,9)]
        for signs in product((-1,1),repeat=3):
            def stake(bits):
                v=[base[j]*(1+Q(signs[j]*bits[j],2)) for j in range(3)]
                return v[0]*v[1]*v[2]
            expect(sum(stake(b) for b in product((-1,1),repeat=3))/8==
                   base[0]*base[1]*base[2],'private coins product')
        expect((stake((1,1,1))+stake((-1,-1,-1)))/2>base[0]*base[1]*base[2],
               'reject common private coin')

    def levels():
        # The larger of the two lower lines for the current score versus every
        # later level. Check at the switch, where the margin is smallest.
        t=Q(1,256)
        for u in (Q(0),t):
            switch=1+Q(3,20)-u
            for h in (1,2,7,18,103):
                for A in (0,switch-Q(1,10**8),switch,switch+Q(1,10**8),2,10**42):
                    lower=max(Q(3,20)-u,A-1)-Q(1,64)-4*t
                    upper=(2**h*(A+Q(1,16))+1)/128**h
                    expect(lower-upper>Q(1,20),'minimum cross-level margin')
        # l=2^((D-K)/2-11) exactly where d=2^D and k=2^K.
        for K in (246,302,516):
            D=2**(K-2)//2 # ln(10^6) + 7 D ln 2 lies between 2^(K-1) and 2^K
            expect(50*(1<<K)<1300+7*D*69<1400+7*D*70<100*(1<<K),'level k')
            ell=(D-K)//2-11
            for a in (P4,P4+Q(1,10**6),Q(1),Q(15)):
                count=1+(K//56 if a==P4 else int((a-P4)*D/14))
                expect(ell+ilog(count)+1<=D-8,'level length vs dimension')
                loss=0  # levels restart the stopping rule for every p
                expect(a*D-12-Q(ell+loss,2)-7*(count-1)-6>1,'multilevel gap at fixed powers')

    def run_suite():
        branch_grid()
        finite()
        geometry()
        flips()
        saturated()
        local()
        settlement()
        drift()
        levels()
        print("Stress tests and negative controls completed.")

    run_suite()


def packing_checks():
    """A discrete noise law of mean infinity norm one, with unequal mixture weights."""
    from itertools import combinations
    d = 10
    shifts = [tuple(5*int(i in I) for i in range(d)) for I in combinations(range(d), 2)]
    check(len(shifts) > 4*d, "cube packing size")
    laws = [{u: F(2, 3), (u[0]+3,)+u[1:]: F(1, 3)} for u in shifts]
    proposal = Counter()
    total = len(laws)*(len(laws)+1)//2
    for j, law in enumerate(laws, 1):
        for x, mass in law.items():
            proposal[x] += j*mass/total
    check(sum(proposal.values()) == 1, "common proposal")
    def dist(x, u):
        return max(abs(a-b) for a, b in zip(x, u))
    costs = []
    for u, law in zip(shifts, laws):
        check(sum(p*dist(x, u) for x, p in law.items()) == 1, "noise bias")
        check(all(dist(u, v) > 4 for v in shifts if v != u), "disjoint cubes")
        mass = sum(p for x, p in proposal.items() if dist(x, u) <= 2)
        cost = sum(p*p/proposal[x] for x, p in law.items())
        check(mass*cost >= F(1, 4), "cube mass and likelihood moment")
        costs.append(cost)
    check(max(costs) > d, "reweighting obstruction")
    # Flat shifts in Section 8. Correlated noise with a rare large outlier.
    # Scale v by sqrt(d), taking d=4. The proposal is the exact mixture.
    signs = list(product((-1,1),repeat=4))
    noise = {(0,)*4:F(3,4), (1,)*4:F(1,5), (16,)*4:F(1,20)}
    check(sum(w*max(z) for z,w in noise.items())==1, "correlated noise")
    for r in (16,32,64):
        joint = {}
        proposal = Counter()
        for v,z in product(signs,noise):
            y = tuple(x+r*s//2 for x,s in zip(z,v))
            joint[v,y] = noise[z]/len(signs)
            proposal[y] += joint[v,y]
        def event(v,y):
            return dot(y,y)<=(8+r)**2 and dot(v,y)>=r
        prob = sum(w for (v,y),w in joint.items() if event(v,y))
        ref = sum(w for y,w in proposal.items() for v in signs if event(v,y))/len(signs)
        moment = sum(len(signs)*w*w/proposal[y] for (_,y),w in joint.items())
        check(prob>=HALF and prob*prob<=moment*ref and ref<prob,
              "flat-shift event and joint likelihood")


def weight_sizes():
    """d=2^D, Lambda=2^H, Q=2^Lambda, eps=2^-E, C_A=64."""
    for D in (512,2048,4096,8192):
        for H in (16,D//2):
            for E in (18,D//16,(D-H)//4):
                J = D-4*E-H
                check(J >= 0 and E >= 18 and D+E+1 <= 2**H and
                      2*(15+6*D+2**H) <= 64*2**H, "weight width")
                # D_* <= 1+log X, with X=2^J. exp(D_*/64) <= 2^(D_*/32).
                factor = 1+J*F(7,10)
                nmax = F(2**(2*E),2**43)*factor
                second = 2**ceil(factor/32)
                check(nmax*nmax * 2**20 * (64*2**H) * 8192*second <= 2**D,
                      "weight hiding")
                check(F(1600*second,2**D)+F(4,8192)+F(2,4096)<F(1,200),
                      "weight exceptional probability")


if __name__ == "__main__":
    main()
