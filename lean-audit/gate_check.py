"""Finite regression for GateDeletion using direct polynomial arithmetic.

The fields here are intentionally small. No geometric estimate is assumed.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, isqrt

from crt_check import add, derivative, divrem, factor, monics, mul, power, sub, trim


def box(t, p):
    for coefficients in product(range(p), repeat=t):
        yield trim(coefficients, p)


def check_slices(p, P):
    """Compare the complete list on the deleted class to its parametrization."""
    e = len(P) - 1
    field = list(box(e, p))
    counts = Counter()
    for t in range(5):
        zs = list(box(t, p))
        fibers = {a: set() for a in field}
        for z in zs:
            fibers[divrem(z, P, p)[1]].add(z)
        for a, actual in fibers.items():
            if t < e:
                assert len(actual) <= 1
            else:
                assert actual == {add(a, mul(P, y, p), p) for y in box(t-e, p)}
            counts['slices'] += 1
    # Include constant, nonunit, and nonconstant invertible multipliers.
    for A, B in product([(), (1,), (1, 1)], [(), P, (1,), (0, 1)]):
        images = {z: divrem(add(A, mul(B, z, p), p), P, p)[1] for z in field}
        if not divrem(B, P, p)[1]:
            assert len(set(images.values())) == 1
        else:
            assert set(images.values()) == set(field)
        counts['affine maps'] += 1
    squares = {divrem(mul(z, z, p), P, p)[1] for z in field if z}

    def chi(x, a):
        y = sub(x, a, p)
        return 0 if not y else 1 if y in squares else -1

    # The gate is at the first root as in fiberLocalAt.
    for a, b, i, j, gate in product(field[:3], field, range(5), range(5), (False, True)):
        exponents = Counter({a: i})
        exponents[b] += j
        odd = {z for z, k in exponents.items() if k % 2}
        deleted = {z for z, k in exponents.items() if k and not k % 2}
        if gate:
            deleted.add(a)
        assert len(odd) + len(deleted) <= (i > 0) + (j > 0) + gate
        for x in field:
            raw = 0 if gate and x == a else chi(x, a)**i * chi(x, b)**j
            reduced = int(x not in deleted)
            for z in odd:
                reduced *= chi(x, z)
            assert raw == reduced
            counts['local values'] += 1
    return counts


def check_mean(p, t, data, *, double_quadratic=False):
    """Direct evaluation in residue fields of possibly different degrees."""
    tables = []
    complete = Fraction(1)
    m = r = support = 0
    for P, a, b, i, j, gate in data:
        e = len(P)-1
        field = list(box(e, p))
        assert factor(P, p)[1] == ((P, 1),)
        assert a in field and b in field
        squares = {divrem(mul(z, z, p), P, p)[1] for z in field if z}
        values = {(): 0}
        values.update({z: 1 if z in squares else -1 for z in field if z})
        w = {x: 0 if gate and x == a else
             values[sub(x, a, p)]**i * values[sub(x, b, p)]**j for x in field}
        tables.append((P, w))
        complete *= Fraction(sum(w.values()), p**e)
        m += e*((i > 0)+(j > 0)+gate)
        odd = (i+j) % 2 if a == b else i % 2 + j % 2
        r += e*odd
        support += e*(odd > 0)
    assert len({P for P, _ in tables}) == len(tables)
    if double_quadratic:
        assert (r, support) == (4, 2)
    else:
        assert r <= 2
    assert support <= 2 and t < sum(len(P)-1 for P, _ in tables)
    restricted = 0
    for z in box(t, p):
        v = 1
        for P, w in tables:
            v *= w[divrem(z, P, p)[1]]
        restricted += v
    error = abs(Fraction(restricted, p**t) - complete)
    # Ceiling in the denominator makes this a stronger rational check.
    bound = 2*sum(Fraction(comb(m, i), (isqrt(p)+1)**i) for i in range(t-1, m+1))
    assert error <= bound
    print(f'p={p} t={t} odd_degree={r} budget={m} error={error} bound>={bound}')



def check_overlap():
    """Test both signed multipliers and a target with zero derivative."""
    p, X, R = 3, (0, 1), (1, 1)

    def offset(A, u):
        return sub(mul(A, derivative(u, p), p), mul(derivative(A, p), u, p), p)

    def numerator(A, u, y):
        return offset(A, add(u, mul(A, y, p), p))

    cross = 0
    for Q, B, u, v in [((1,), (1,), (), (1,)), ((1,), (2,), (), (1, 0, 0, 2)),
                        (X, (1,), (1,), (0, 1, 1)), (X, (2,), (1,), (1, 0, 2))]:
        T = sub(mul(Q, v, p), mul(B, u, p), p)
        if not divrem(T, R, p)[1]:
            continue
        A, D = mul(Q, R, p), mul(B, R, p)
        E = mul(power(R, 2, p), offset(mul(A, B, p), T), p)
        assert E
        for a, y in product(box(1, p), monics(4, p)):
            first = numerator(A, add(u, mul(Q, a, p), p), y)
            second = numerator(D, add(v, mul(B, a, p), p), y)
            assert E == sub(mul(power(A, 2, p), second, p), mul(power(D, 2, p), first, p), p)
            cross += 1
    images = 0
    for L, d, s in [(X, 5, 1), ((1, 0, 1), 8, 2), ((0, 2, 1), 8, 2)]:
        seen = set()
        for y in monics(d, p):
            if divrem(numerator(R, (1,), y), L, p)[1]:
                continue
            for z in box(s, p):
                out = add(y, mul(X, power(z, p, p), p), p)
                assert out not in seen and len(out) == d+1 and out[-1] == 1
                assert derivative(out, p) == add(derivative(y, p), power(z, p, p), p)
                seen.add(out)
        assert 0 < len(seen) <= p**d
        images += len(seen)
    print(f'Cross identities {cross}, distinct probe images across three tests {images}')



def check_averaged_classes():
    """Count the new classes and their derivative boxes for both signs."""
    total = Counter()
    for p in (3, 5):
        d = 5
        Q, B0, u = (0, 1), (1, 1), (1,)
        for reflected in (False, True):
            B = (p-1, p-1) if reflected else B0
            # The reflected target has full degree d+2 and leading coefficient two.
            v = (2, 2) + (0,)*(d-2) + ((0, 2) if reflected else (1,))
            T = sub(mul(Q, v, p), mul(B, u, p), p)
            assert T[-1] == (2 if reflected else 1)
            assert len(T)-1 == d+1+reflected
            assert divrem(T, B, p)[1] and divrem(T, Q, p)[1]
            G = mul(mul(Q, B, p), T, p)
            for degree in (1, 2):
                primes = [R for R in monics(degree, p)
                          if factor(R, p)[1] == ((R, 1),) and divrem(G, R, p)[1]]
                if not primes:
                    continue
                R = primes[0]
                D = d-degree
                t = (D+p-1)//p
                W = set()
                bad = 0
                for a in box(degree, p):
                    x = add(u, mul(Q, a, p), p)
                    y = add(v, mul(B, a, p), p)
                    bad += int(not divrem(x, R, p)[1] or not divrem(y, R, p)[1])
                    fibers = {}
                    for Y in monics(D, p):
                        w = add(a, mul(R, Y, p), p)
                        assert w not in W and divrem(w, R, p) == (Y, a)
                        W.add(w)
                        C = add(x, mul(mul(Q, R, p), Y, p), p)
                        Z = add(y, mul(mul(B, R, p), Y, p), p)
                        assert sub(mul(Q, Z, p), mul(B, C, p), p) == T
                        fibers.setdefault(derivative(Y, p), set()).add(Y)
                    for ys in fibers.values():
                        Y0 = next(iter(ys))
                        assert ys == {add(Y0, power(z, p, p), p) for z in box(t, p)}
                    total['boxes'] += len(fibers)
                assert bad <= 2 and W == set(monics(d, p))
                total['bad classes'] += bad
                total['reflected' if reflected else 'ordinary'] += len(W)
    assert total['reflected'] and total['ordinary'] and total['bad classes']
    print('Averaged split', dict(total))


if __name__ == '__main__':
    check_averaged_classes()
    check_overlap()
    total = Counter()
    for p in (3, 5):
        for degree in (1, 2):
            for P in monics(degree, p):
                if factor(P, p)[1] == ((P, 1),):
                    total.update(check_slices(p, P))
    print(dict(total))
    Q = (1, 0, 1)
    X = (0, 1)
    Y = (1, 1)
    check_mean(3, 2, [(Q, (), X, 1, 2, True), (X, (), (), 3, 1, False)])
    check_mean(3, 3, [(Q, X, X, 1, 1, False), (X, (), (1,), 1, 1, True),
                      (Y, (1,), (), 0, 0, True)])
    check_mean(19, 3, [(Q, (), (), 0, 0, True), (X, (), (1,), 1, 0, False),
                      (Y, (), (1,), 1, 0, False)])
    check_mean(19, 3, [(Q, X, X, 0, 2, False), (X, (), (), 0, 0, True),
                      (Y, (), (), 4, 0, False)])
    # Two different odd translates in F_9 give four geometric roots
    # but a single quadratic period. The extra class is a genuine gate.
    check_mean(3, 2, [(Q, (), X, 1, 1, False), (Y, (1,), (), 0, 0, True)],
               double_quadratic=True)
    print('PASS')
