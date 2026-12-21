"""The local rank test for six points. Operations use the seventh cyclotomic basis."""

PRIMES = (103, 109, 151, 199, 211, 223, 313, 367, 373,
          379, 421, 463, 523, 577, 751, 823, 967)


def rank(rows, p):
    """Rank over the prime field by elimination in successive columns."""
    a = [[v % p for v in row] for row in rows]
    r = 0
    for j in range(len(a[0])):
        for i in range(r, len(a)):
            if a[i][j]:
                a[i], a[r] = a[r], a[i]
                break
        else:
            continue
        inv = pow(a[r][j], -1, p)
        for i in range(r + 1, len(a)):
            c = a[i][j] * inv % p
            a[i] = [(v - c*w) % p for v, w in zip(a[i], a[r])]
        r += 1
    return r


def test(p):
    m = p*p

    def reduce7(v):
        return tuple((a-v[6]) % m for a in v[:6])

    def xi(j):
        return reduce7([int(i == j % 7) for i in range(7)])

    def add(x, y):
        return tuple((a+b) % m for a, b in zip(x, y))

    def sub(x, y):
        return tuple((a-b) % m for a, b in zip(x, y))

    def scale(x, c):
        return tuple((c*a) % m for a in x)

    def product(x, y):
        b = [0]*7
        for i, u in enumerate(x):
            for j, v in enumerate(y):
                b[(i+j) % 7] += u*v
        return reduce7(b)

    def power(x, exponent):
        z = xi(0)
        while exponent:
            if exponent % 2:
                z = product(z, x)
            x = product(x, x)
            exponent //= 2
        return z

    def inverse(x):
        # Every residue unit has order dividing p*(p^6-1) modulo p^2.
        y = power(x, p*(p**6-1)-1)
        assert product(x, y) == xi(0)
        return y

    def conjugate(x):
        return reduce7([x[0], 0, *x[1:][::-1]])

    def tr(x):
        return add(x, conjugate(x))

    one = xi(0)
    zero = scale(one, 0)
    r = product(sub(xi(1), one), inverse(sub(xi(3), one)))
    inverse(add(one, r))  # The ordinate at the central point is a unit.
    g = product(product(xi(-5), r), power(inverse(sub(one, r)), 2))
    assert conjugate(g) == g
    num = sub(one, power(g, p**3-1))
    assert all(k % p == 0 for k in num)
    c = tuple(k//p for k in num)
    h = power(scale(g, 4), p**2)
    x0 = xi(5*pow(p, -1, 7))
    z = product(h, x0)
    d = (p-1)//2
    terms = [zero]
    t = z
    for j in range(1, d+1):
        terms.append(scale(t, j))
        t = product(t, add(one, z))
    L = terms[d]
    B = sub(power(add(one, z), d), one)
    V = zero
    partial = 0
    for i in range(1, p, 2):
        partial = (partial + pow(i, -1, p)) % p
        coefficient = scale(sub(c, scale(one, 4*partial)), pow(i, -1, p))
        V = add(V, product(coefficient, terms[(p-i)//2]))

    # The three coordinates in the real cubic field are each stored
    # using all six coefficients of the ambient cyclotomic algebra.
    columns = [tr(product(L, a)) + tr(product(B, a)) + tr(product(V, a))
               for a in map(xi, range(6))]
    for w in (one, tr(xi(1)), tr(xi(2))):
        f = power(w, p)
        columns.append(sub(f, w) + scale(product(c, f), -1) + zero)
    return rank(columns, p)


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    for p in PRIMES:
        assert test(p) == 9, p
    print("Local ranks", len(PRIMES), list(PRIMES))


if __name__ == '__main__':
    verify()
