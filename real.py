"""Further class group and common tests."""
if __package__:
    from .sieve import prime, auxiliary, filter_axes
else:
    from sieve import prime, auxiliary, filter_axes


def negative_product(p):
    # Compute the relative product up to p-adic units modulo p^5.
    mod = p**6
    W = [pow(i, p**5, mod) for i in range(p)]
    rows = [[sum(a for a in range(i, 7*p, p) if a % 7 in (d, 7-d))
             for i in range(p)] for d in (1, 3, 2)]
    sq = [x*x % mod for x in W]
    ans = 1
    h = W[:]
    for j in range(1, p-1, 2):
        t = sum(i*x for i, x in enumerate(h)) % mod
        if j != p-2:
            assert t % p == 0
            ans = ans * (t//p) % (p**5)
        else:
            assert t % p != 0
        a, b, c = (sum(x*y for x,y in zip(h,row)) % mod for row in rows)
        assert (a-c) % p == (b-c) % p == 0
        u, v = (a-c)//p, (b-c)//p
        ans = ans * (u*u-u*v+v*v) % (p**5)
        h = [x*y % mod for x,y in zip(h,sq)]
    return ans


def real_test(p, q):
    # Fourier determinants for the base and mixed characters.
    def root(n):
        return next(z for x in range(2,q) if (z:=pow(x,(q-1)//n,q)) != 1)
    xi, zeta = root(7), root(p)
    log = {pow(zeta,j,q):j for j in range(p)}
    def val(i,k):
        z = pow(xi,i,q)*pow(zeta,k,q)
        return log[pow(1-z,(q-1)//p,q)]
    B = [val(0,k) for k in range(1,p)]
    A = [[val(i,k)+val(7-i,k) for k in range(1,p)] for i in (1,3,2)]
    sq = [x*x % p for x in range(1,p)]
    det = 1
    h = sq[:]
    for j in range(2,p-1,2):
        a,b,c = [sum(x*y for x,y in zip(h,row)) % p for row in A]
        t = sum(x*y for x,y in zip(h,B)) % p
        u,v = a-c,b-c
        det = det*t*(u*u-u*v+v*v) % p
        h = [x*y % p for x,y in zip(h,sq)]
    return det


# Exponent, auxiliary prime, real-unit prime, valuation
ROW_IV = [
    (103, 4327, 59123, 3),
    (109, 9157, 35099, 1),
    (151, 4229, 69763, 1),
    (199, 5573, 89153, 1),
    (211, 8863, 35449, 2),
    (223, 24977, 46831, 1),
    (313, 13147, 13147, 4),
    (367, 56519, 71933, 2),
    (373, 15667, 41777, 1),
    (379, 15919, 15919, 3),
    (421, 11789, 11789, 1),
    (463, 19447, 226871, 1),
    (523, 43933, 65899, 2),
    (577, 113093, 161561, 2),
    (751, 31543, 315421, 3),
    (823, 92177, 92177, 2),
    (967, 27077, 27077, 3),
]


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    assert len(ROW_IV) == len({p for p,_,_,_ in ROW_IV}) == 17
    for p,q,r,k in ROW_IV:
        assert 13<=p<1000 and prime(p)
        assert prime(q) and prime(r) and (q-1)%(7*p)==(r-1)%(7*p)==0
        assert auxiliary(p,q) and filter_axes(p)
        n = negative_product(p)
        assert 0<=k<=4 and n%p**k == 0 and n%p**(k+1) != 0
        assert real_test(p,r)
    print("IV, class and common checks",len(ROW_IV),[p for p,_,_,_ in ROW_IV])


if __name__ == '__main__':
    verify()

