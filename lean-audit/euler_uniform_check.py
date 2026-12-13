from fractions import Fraction as F
from itertools import product


def monics(q, d):
    return (tuple(cs)+(1,) for cs in product(range(q), repeat=d))


def divides(q, p, f):
    a = list(f)
    for i in range(len(a)-1, len(p)-2, -1):
        v = a[i]
        for k, c in enumerate(p):
            a[i-len(p)+1+k] = (a[i-len(p)+1+k]-v*c) % q
    return not any(a)


def mul(q, a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % q
    return tuple(c)


def run(q, N):
    primes = []
    for d in range(1,N+1):
        for f in monics(q,d):
            if not any(divides(q,p,f) for p in primes if 2*(len(p)-1) <= d):
                primes.append(f)
    R, s = F(2), F(7,4)
    rho = s/R
    assert 1 < s < R and R*R <= q and s**4 >= q
    D = (1+s)/(1-rho)**2
    checks = 0
    targets = [(1,), (0,1), (0,0,1), mul(q,(0,1),(1,1)), (1,0,1)]
    for h in targets:
        b = [F(0)]*(N+1)
        for j in range(N+1):
            for f in monics(q,j):
                w = F(1,q**j)
                for p in primes:
                    if len(p) <= len(f) and divides(q,p,f) and not divides(q,p,h):
                        w *= -F(1,q**(len(p)-1)-1)
                b[j] += w
        c = [F(1)]+[F(0)]*N
        M = F(1)
        V = F(1)
        for p in primes:
            m = len(p)-1
            Q = q**m
            sign = F(1) if divides(q,p,h) else -F(1,Q-1)
            old = c[:]
            c = [old[j]+sum((old[j-e*m]*sign/F(Q**e) for e in range(1,j//m+1)),F(0)) for j in range(N+1)]
            u = R**m/Q
            M *= 1+abs(sign)*u/(1-u)
            V *= 1+sign/F(Q-1)
        assert b == c
        assert sum(abs(v)*R**j for j,v in enumerate(b)) <= M
        assert abs(sum(b)-V) <= M/R**(N+1)
        a = [b[0]]+[b[j]-b[j-1] for j in range(1,N+1)]
        assert sum(j*a[j] for j in range(N+1)) == N*b[N]-sum(b[:N])
        assert sum(j*abs(a[j])*s**j for j in range(N+1)) <= D*M
        checks += 5
    return dict(q=q,N=N,primes=len(primes),targets=len(targets),checks=checks)


if __name__ == '__main__':
    print(run(5,4))
    print(run(7,3))



def signed_box_check(q, M, N):
    # M=1 keeps exact independent exponent enumeration small.
    primes = list(monics(q, 1))
    assert M <= 1 <= N
    t = F(1, 2)
    tau = 1/(q*t)
    targets = [(1,), (0,1), (0,0,1), (0,1,1), (1,0,1)]
    checks = 0
    for h in targets:
        polynomials = {}
        for es in product(range(N+1), repeat=len(primes)):
            f = (1,)
            c = F(1)
            for p, e in zip(primes, es):
                for _ in range(e):
                    f = mul(q,f,p)
                if e and not divides(q,p,h):
                    c *= -F(1,q-1)
            assert f not in polynomials
            polynomials[f] = c
        checks += 1
        assert len(polynomials) == (N+1)**len(primes)
        checks += 1
        low = {f for j in range(M+1) for f in monics(q,j)}
        assert low <= polynomials.keys()
        checks += 1
        box_signed = sum(c*F(1,q)**(len(f)-1) for f,c in polynomials.items())
        prod_signed = F(1)
        prod_mass = F(1)
        for p in primes:
            c = F(1) if divides(q,p,h) else -F(1,q-1)
            prod_signed *= 1+c*sum((F(1,q)**e for e in range(1,N+1)),F(0))
            prod_mass *= 1+abs(c)*sum((t**e for e in range(1,N+1)),F(0))
        assert box_signed == prod_signed
        checks += 1
        mass = sum(abs(c)*t**(len(f)-1) for f,c in polynomials.items())
        assert mass == prod_mass
        checks += 1
        low_signed = sum(polynomials[f]*F(1,q)**(len(f)-1) for f in low)
        assert abs(box_signed-low_signed) <= tau**(M+1)*mass
        checks += 1
    return dict(q=q,M=M,N=N,box=(N+1)**len(primes),targets=len(targets),checks=checks)


if __name__ == '__main__':
    print(signed_box_check(5,1,1))
    print(signed_box_check(5,1,2))
    print(signed_box_check(7,1,1))
    print(signed_box_check(7,1,2))
