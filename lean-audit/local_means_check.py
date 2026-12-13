"""Independent finite-field checks for LocalMeans. Pure Python.

Test prime fields and quadratic extensions with an irreducible x^2-c.
Use crt_check's independent polynomial routines for zero Wronskians.
"""
from itertools import product
from crt_check import monics, factor, derivative, mul, sub, divrem


def local_checks(p, c=None):
    if c is None:
        elems = list(range(p))
        zero = 0
        mulf = lambda a, b: a*b % p
        subf = lambda a, b: (a-b) % p
    else:
        elems = list(product(range(p), repeat=2))
        zero = (0, 0)
        assert c not in {x*x % p for x in range(p)}
        mulf = lambda a, b: ((a[0]*b[0]+c*a[1]*b[1]) % p,
                            (a[0]*b[1]+a[1]*b[0]) % p)
        subf = lambda a, b: ((a[0]-b[0]) % p, (a[1]-b[1]) % p)
    squares = {mulf(x,x) for x in elems}
    chi = lambda x: 0 if x == zero else (1 if x in squares else -1)
    single = pairs = powers = 0
    for a in elems:
        assert sum(chi(subf(x,a)) for x in elems) == 0
        single += 1
        for x in elems:
            y = chi(subf(x,a))
            for e in range(1,9):
                assert y**e == (0 if not y else y if e % 2 else 1)
                powers += 1
        for b in elems:
            assert sum(chi(subf(x,a)) for x in elems if x != b) == -chi(subf(b,a))
            for e, f in product(range(1,5), repeat=2):
                if e % 2 and (f % 2 == 0 or a != b):
                    s = sum(chi(subf(x,a))**e * chi(subf(x,b))**f for x in elems)
                    assert s == (-1 if f % 2 else -chi(subf(b,a)))
                    pairs += 1
    print(f"F_{len(elems)}: {single} single sums, {pairs} exponent-pair sums, {powers} powers; PASS")
    return single, pairs, powers


def gcd(a,b,p):
    while b:
        a,b=b,divrem(a,b,p)[1]
    return a


def zero_wronskians(p):
    count = zero = 0
    for d in range(1,5):
        for f in monics(d,p):
            for k in range(3):
                for B in monics(k,p):
                    if len(gcd(f,B,p)) != 1:
                        continue
                    count += 1
                    D = sub(mul(B,derivative(f,p),p),mul(derivative(B,p),f,p),p)
                    if not D:
                        zero += 1
                        assert derivative(f,p) == ()
                        assert any(e > 1 for _,e in factor(f,p)[1])
    print(f"F_{p}: {count} coprime Wronskians, {zero} vanishing; PASS")
    return count,zero


if __name__ == '__main__':
    for p,c in ((3,None),(5,None),(7,None),(3,2),(5,2)):
        local_checks(p,c)
    for p in (3,5):
        zero_wronskians(p)
