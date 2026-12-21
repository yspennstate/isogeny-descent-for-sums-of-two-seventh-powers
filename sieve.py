"""Exact arithmetic for the descent on sums of seventh powers. Python 3.8+."""
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def class_test(p, twist):
    # Teichmuller lifts and the nontrivial conductor-seven characters.
    M = p*p
    W = [pow(i, p, M) for i in range(p)]
    sides = (1, 3, 2)
    def weight(i, d):
        return sum(a * (1 if a % 7 == d else -1 if twist else 1)
                   for a in range(i, 7*p, p) if a % 7 in (d, 7-d))
    C = [[weight(i, d) for i in range(p)] for d in sides]
    h = [1]*p if twist else W[:]
    sq = [x*x % M for x in W]
    for j in range(2 if twist else 1, p-1, 2):
        if twist:
            h = [x*y % M for x, y in zip(h, sq)]
        elif sum(i*x for i, x in enumerate(h)) % M == 0:
            return False
        u, v, w = (sum(x*y for x, y in zip(h, row)) % M for row in C)
        if twist:
            assert u % p == v % p == w % p == 0
            if (u-v+w) % M == 0:
                return False
            a, b = (u-w)//p, (v+w)//p
            norm = a*a+a*b+b*b
        else:
            assert (u-w) % p == (v-w) % p == 0
            a, b = (u-w)//p, (v-w)//p
            norm = a*a-a*b+b*b
            h = [x*y % M for x, y in zip(h, sq)]
        if norm % p == 0:
            return False
    return True


def twist_unit(p):
    # Work with the inverse of -1/(2+t), reducing by t^3=1+2t-t^2.
    def mul(x, y):
        c = [0]*5
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                c[i+j] += a*b
        for i in (4, 3):
            c[i-1] -= c[i]
            c[i-2] += 2*c[i]
            c[i-3] += c[i]
        return tuple(a % (p*p) for a in c[:3])
    h = (1,0,0)
    b = (2,1,0)
    n = p**3-1
    while n:
        if n % 2:
            h = mul(h, b)
        b = mul(b, b)
        n //= 2
    x, y, z = h
    if p % 7 == 1:
        return all((x-1+y*t+z*t*t) % (p*p) for t in range(p)
                   if (t**3+t*t-2*t-1) % p == 0)
    return h != (1,0,0)


def trace(x, q):
    # E_{x,1} at q
    a2 = -(x-1)**2 % q
    a4 = (-2*x**4+x**3-5*x*x+x-2) % q
    a6 = (x**6-6*x**5+8*x**4-13*x**3+8*x*x-6*x+1) % q
    chi = [-1]*q
    chi[0] = 0
    for i in range(1, q):
        chi[i*i % q] = 1
    return -sum(chi[(((i+a2)*i+a4)*i+a6) % q] for i in range(q))


def auxiliary(p, q):
    z = next(t for i in range(2, q)
             if (t := pow(i, (q-1)//7, q)) != 1)
    Z = [pow(z, i, q) for i in range(7)]
    power = [pow(i, (q-1)//p, q) for i in range(q)]
    # Three anti-ratios, omitting a pair when a term vanishes.
    for i in range(1, q):
        if i in (1, q-1):
            continue
        for j in (1, 2, 3):
            a, b = power[(i+Z[j]) % q], power[(i+Z[-j]) % q]
            if a*b and a != b:
                break
        else:
            return False
    a = trace(0, q)
    if any((trace(i, q)-a) % p == 0 for i in (1, -1)):
        return False
    # Unit exponents from the images of 1+z,1+z^2,1+z^4.
    generator = next(e for e in power if e > 1)
    log = {pow(generator, j, q): j for j in range(p)}
    x, y, w = (log[power[(1+Z[i]) % q]] for i in (1, 2, 4))
    return (x*w-y*y) % p != 0


def filter_axes(p):
    # Expand (a+xi)^p mod p^2. At all lifts a+pj the result is the same.
    m = p*p
    d = [0]*7
    d[p % 7] = 1
    d = [v-d[6] for v in d[:6]]
    # The coefficient at the least nonconstant index with d_i != 0
    # determines the proportionality scalar modulo p^2.
    k = next(i for i in range(1, 6) if d[i])
    coefs = [1]+[p*pow(i, -1, p)*(-1 if i % 2 == 0 else 1)
                 for i in range(1, p)]+[1]
    for a in range(p):
        v = [0]*7
        b = 1
        for i in range(p, -1, -1):
            v[i % 7] += coefs[i]*b
            b = b*a % m
        v = [(x-v[6]) % m for x in v[:6]]
        c = (v[k]*d[k]) % m
        assert c % p == 1
        if all((v[i]-c*d[i]) % m == 0 for i in range(1, 6)):
            lift = (v[0]*pow(c, -1, m)-d[0]) % m
            assert lift % p == a
            if lift:
                return False
    return True


def split(p):
    m = p*p
    def f(t):
        return t**3+t*t-2*t-1
    roots = [i-p*(f(i)//p*pow(3*i*i+2*i-2, -1, p) % p) for i in range(p) if f(i) % p == 0]
    assert len(roots) == 3 and all(f(t) % m == 0 for t in roots)
    def log(x):
        return (pow(x, p-1, m)-1)//p
    gs = [log(5*t*t-4*t-3) for t in roots]
    rs = [log(-1-t) for t in roots]
    if not all(gs) or (gs[0]*rs[1]-gs[1]*rs[0]) % p == 0:
        return False
    for t in roots:
        r = (-1-t) % m
        L = ((r-pow(r, p, m))//p) % p
        if not L:
            continue
        a = sum(pow(r, i, p)*pow(i, -2, p) for i in range(1, p))
        b = sum(pow(r, i-1, p)*pow(i, -1, p) for i in range(1, p))
        if (b*L+2*a) % p:
            return True
    return False


ROW_I = [
    (13, 547), (17, 239), (19, 2129), (23, 967), (29, 2437),
    (31, 1303), (41, 1723), (43, 3011), (47, 659), (53, 743),
    (71, 6959), (73, 6133), (83, 1163), (89, 7477), (107, 1499),
    (113, 1583), (127, 19559), (137, 7673), (139, 5839), (167, 14029),
    (173, 9689), (179, 32579), (181, 7603), (191, 18719), (197, 27581),
    (227, 12713), (229, 9619), (239, 3347), (251, 14057), (269, 3767),
    (281, 27539), (317, 44381), (331, 13903), (359, 50261), (383, 16087),
    (419, 5867), (431, 24137), (443, 6203), (449, 6287), (479, 40237),
    (487, 61363), (503, 7043), (509, 7127), (521, 51059), (563, 7883),
    (569, 23899), (571, 39971), (599, 8387), (641, 35897), (661, 27763),
    (701, 29443), (709, 59557), (719, 10067), (743, 41609), (853, 131363),
    (857, 83987), (859, 132287), (863, 72493), (911, 127541), (919, 25733),
    (937, 26237), (941, 52697), (947, 13259), (977, 13679), (983, 13763),
    (991, 69371),
]

ROW_II = [
    (37, 3109), (163, 11411), (277, 7757), (347, 19433), (389, 16339),
    (491, 48119), (557, 31193), (617, 51829), (631, 17669), (683, 28687),
    (739, 20693), (809, 67957), (821, 34483), (883, 37087), (953, 120079),
]


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    assert len(ROW_I) == 66 and len(ROW_II) == 15
    assert len({p for p, _ in ROW_I+ROW_II}) == 81
    for twist, row in [(False, ROW_I), (True, ROW_II)]:
        for p, q in row:
            assert 13 <= p < 1000 and prime(p)
            assert prime(q) and (q-1) % (7*p) == 0
            assert auxiliary(p, q) and filter_axes(p)
            assert class_test(p, twist)
            if twist:
                assert p % 7 in (1, 2, 4) and twist_unit(p)
            elif p % 7 in (1, 6):
                assert split(p)
        print("II" if twist else "I", len(row), [p for p, _ in row])


if __name__ == '__main__':
    verify()
