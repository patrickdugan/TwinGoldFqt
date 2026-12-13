"""Independent finite enumeration of arithmetic counts (prime fields only).

Run: python3 crt_check.py
Zero is (), coefficients are in ascending order. No dependencies.
The small fields test arithmetic, not the paper's large-q hypothesis.
"""
from collections import Counter, defaultdict
from itertools import product


def trim(a, p):
    a = [v % p for v in a]
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def add(a, b, p):
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))], p)


def sub(a, b, p):
    return add(a, tuple(-v for v in b), p)


def mul(a, b, p):
    if not a or not b:
        return ()
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c, p)


def power(a, e, p):
    b = (1,)
    for _ in range(e):
        b = mul(b, a, p)
    return b


def divrem(a, b, p):
    assert b
    q = [0] * max(0, len(a)-len(b)+1)
    while a and len(a) >= len(b):
        k = len(a)-len(b)
        c = a[-1]*pow(b[-1], -1, p) % p
        q[k] = c
        a = sub(a, (0,)*k + tuple(c*x for x in b), p)
    return trim(q, p), a


def monics(n, p):
    for a in product(range(p), repeat=n):
        yield a + (1,)


def factor(a, p):
    assert a
    lam = a[-1]
    a = trim([v*pow(lam, -1, p) for v in a], p)
    out = []
    for d in range(1, len(a)):
        if 2*d > len(a)-1:
            break
        for P in monics(d, p):
            if 2*d > len(a)-1:
                break
            e = 0
            while True:
                q, r = divrem(a, P, p)
                if r:
                    break
                a = q
                e += 1
            if e:
                out.append((P, e))
        if a == (1,):
            break
    if a != (1,):
        out.append((a, 1))
    return lam, tuple(out)


def derivative(a, p):
    return trim([i*a[i] for i in range(1, len(a))], p)


def bounded(m, p):
    for a in product(range(p), repeat=m+1):
        yield trim(a, p)


def check_sign_classes(p, Q, C, d):
    q2 = power(Q, 2, p)
    factors = factor(Q, p)[1]
    assert all(e == 1 for _, e in factor(C, p)[1])
    groups = defaultdict(list)
    for Y in bounded(len(Q)-1+d//2, p):
        V = divrem(mul(C, power(Y,2,p), p), q2, p)[1]
        groups[V].append(Y)
    for group in groups.values():
        Y0 = group[0]
        seen = set()
        for Y in group:
            code = []
            for P, b in factors:
                mod = power(P,b,p)
                plus = not divrem(sub(Y,Y0,p),mod,p)[1]
                minus = not divrem(add(Y,Y0,p),mod,p)[1]
                assert plus or minus
                code.append(plus)
            enc = (tuple(code), divrem(Y,Q,p)[0])
            assert enc not in seen
            seen.add(enc)
        assert len(group) <= 2**len(factors)*p**(d//2+1)
    return len(groups), sum(map(len,groups.values()))


def check_derivatives(p,d,Q,H,V):
    ds = Counter(derivative(W,p) for W in monics(d,p))
    t = (d+p-1)//p
    assert len(ds) == p**(d-t)
    assert set(ds.values()) == {p**t}
    q2 = power(Q,2,p)
    exceptional = {P for P,_ in factor(H,p)[1]}
    counts = Counter()
    bins = Counter()
    for r in ds:
        D = add(mul(q2,r,p), V,p)
        if not D:
            continue
        lam, fac = factor(D,p)
        A,G,Y = (1,),(1,),(1,)
        for P,e in fac:
            if e%2:
                if P in exceptional:
                    G = mul(G,P,p)
                else:
                    A = mul(A,P,p)
            Y = mul(Y,power(P,e//2,p),p)
        C = mul((lam,),mul(A,G,p),p)
        assert mul(C,power(Y,2,p),p) == D
        assert len(Y)-1 <= len(Q)-1+d//2
        assert not divrem(sub(D,V,p),q2,p)[1]
        counts[A] += 1
        bins[len(A)-1] += 1
    B = p*2**len(exceptional)*2**len(factor(Q,p)[1])*p**(d//2+1)
    assert all(v <= B for v in counts.values())
    assert all(v <= p**nu*B for nu,v in bins.items())
    return len(ds), sum(counts.values()), len(counts)


def main():
    cases = groups = solutions = 0
    for p in (3,5):
        X = (0,1)
        X1 = (1,1)
        for Q in ((1,), X, power(X,2,p), mul(X,X1,p)):
            for C in ((1,), X, X1, mul(X,X1,p)):
                for d in (0,1,2):
                    g,s = check_sign_classes(p,Q,C,d)
                    cases += 1
                    groups += g
                    solutions += s
    print(f"sign congruences: {cases} cases, {groups} nonempty classes, {solutions} solutions; PASS")
    cases = derivatives = nonzero = parts = 0
    for p in (3,5):
        for d in range(1,5):
            for Q in ((1,), (0,1), (0,0,1), (0,1,1)):
                H = mul(Q,(1,1),p)
                for V in ((1,), (0,1), ()):
                    g,s,a = check_derivatives(p,d,Q,H,V)
                    cases += 1
                    derivatives += g
                    nonzero += s
                    parts += a
    print(f"derivative and fixed-A counts: {cases} cases, {derivatives} derivatives, {nonzero} nonzero D, {parts} part bins; PASS")


if __name__ == '__main__':
    main()
