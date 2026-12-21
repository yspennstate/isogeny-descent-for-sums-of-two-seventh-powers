"""Additional integer checks for the three-point descent. Run python3 rank.py."""
if __package__:
    from .sieve import prime, auxiliary, filter_axes, ROW_I, ROW_II
else:
    from sieve import prime, auxiliary, filter_axes, ROW_I, ROW_II


# Relative class number modulo p^3, up to a p-adic unit.
def relative(p):
    m=p**4
    W=[pow(i,p**3,m) for i in range(p)]
    def weight(i,d):
        return sum(a*(1 if a%7==d else -1) for a in range(i,7*p,p) if a%7 in (d,7-d))
    rows=[[weight(i,d) for i in range(p)] for d in (1,3,2)]
    w2=[i*i%m for i in W]
    h=[1]*p
    ans=1
    for _ in range(2,p-1,2):
        h=[x*y%m for x,y in zip(h,w2)]
        a,b,c=(sum(x*y for x,y in zip(h,r))%m for r in rows)
        assert a%p==b%p==c%p==0
        a,b,c=a//p,b//p,c//p
        u,v=a-c,b+c
        ans=ans*(a-b+c)*(u*u+u*v+v*v)%(p**3)
        if not ans: return 0
    return ans


# Determinant test on the anti-invariant residue classes.
def full_rank(p):
    m=p*p
    def mul(x,y):
        c=[0]*5
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                c[i+j]+=a*b
        for i in (4,3):
            c[i-1]-=c[i]
            c[i-2]+=2*c[i]
            c[i-3]+=c[i]
        return tuple(a%m for a in c[:3])
    def add(x,y):
        return tuple((a+b)%m for a,b in zip(x,y))
    def sc(x,b):
        return tuple(a*b%m for a in x)
    e,t,k=(1,0,0),(0,1,0),(2,1,0)
    def power(x,n):
        y=e
        while n:
            if n%2: y=mul(x,y)
            x=mul(x,x)
            n//=2
        return y
    def norm(x):
        return mul(mul(x,power(x,p)),power(x,p*p))[0]%p
    U=add(power(k,p**3-1),sc(e,-1))
    assert all(x%p==0 for x in U)
    U=tuple(x//p for x in U)
    sign=1 if p%7 in (1,2,4) else -1
    if p%7 in (1,6):
        pval=add(U,sc((-2,1,0),1-sign))
        return all((pval[0]+pval[1]*i+pval[2]*i*i)%p for i in range(p) if (i**3+i*i-2*i-1)%p==0)
    t0=power(t,p**2)
    V=sc(mul(add(t0,(-2,0,0)),add(e,mul(sc((3,2,0),-sign),power(add(sc(t0,2),(3,0,0)),p**3-2)))),pow(2,-1,p))
    return (norm(add(V,U))-sign*norm(V))%p


# Fourier determinant of the real unit test modulo p.
def plus(p,q):
    def root(n):
        return next(z for x in range(2,q) if (z:=pow(x,(q-1)//n,q))!=1)
    xi,zeta=root(7),root(p)
    log={pow(zeta,j,q):j for j in range(p)}
    def val(i,k):
        z=pow(xi,pow(3,i,7),q)*pow(zeta,k,q)
        return log[pow(1-z,(q-1)//p,q)]
    A=[[val(i,k)-val(i+3,k) for k in range(1,p)] for i in range(3)]
    h=list(range(1,p))
    h2=[x*x%p for x in h]
    det=1
    for j in range(1,p-1,2):
        a,b,c=[sum(x*y for x,y in zip(h,row))%p for row in A]
        u,v=a-c,b+c
        det=det*(a-b+c)*(u*u+u*v+v*v)%p
        h=[x*y%p for x,y in zip(h,h2)]
    return det


ROW_III = [
    (59, 5783), (61, 1709), (67, 1877), (79, 2213), (97, 6791),
    (101, 4243), (131, 5503), (149, 12517), (157, 4397), (193, 21617),
    (233, 9787), (241, 26993), (257, 21589), (263, 11047), (271, 7589),
    (283, 11887), (293, 36919), (307, 8597), (311, 13063), (337, 80207),
    (349, 39089), (353, 74131), (397, 11117), (401, 16843), (409, 28631),
    (433, 36373), (439, 18439), (457, 31991), (461, 45179), (467, 26153),
    (499, 20959), (541, 181777), (547, 45949), (587, 8219), (593, 24907),
    (601, 25243), (607, 50989), (613, 77239), (619, 17333), (643, 54013),
    (647, 9059), (653, 27427), (659, 9227), (673, 47111), (677, 9479),
    (691, 48371), (727, 152671), (733, 143669), (757, 116579), (761, 31963),
    (769, 32299), (773, 32467), (787, 22037), (797, 11159), (811, 22709),
    (827, 81047), (829, 34819), (839, 82223), (877, 110503), (881, 37003),
    (887, 74509), (907, 152377), (929, 13007), (971, 54377), (997, 27917),
]

# Primes for the real-unit test when they differ from the auxiliary prime.
LOCAL = {349:127037, 547:451823, 877:552511, 997:586237}


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    assert len(ROW_III)==65
    assert len({p for p,q in ROW_I+ROW_II+ROW_III})==146
    real=[]
    for p,q in ROW_III:
        assert 13<=p<1000 and prime(p)
        assert prime(q) and (q-1)%(7*p)==0
        assert auxiliary(p,q) and filter_axes(p)
        assert full_rank(p)
        a=relative(p)
        assert a
        if a%(p*p)==0:
            r=LOCAL.get(p,q)
            assert prime(r) and (r-1)%(7*p)==0 and plus(p,r)
            real.append(p)
    assert len(real)==17
    print("III",len(ROW_III),[p for p,q in ROW_III])
    print("Real-unit tests",real)


if __name__=='__main__':
    verify()

