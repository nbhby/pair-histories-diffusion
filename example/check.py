"""Exact event masses and diffusion coefficients. Bit labels here are 1 to 5."""
import json
from fractions import Fraction as F
from itertools import combinations,product
bits=set(range(1,6))
def law(j):
    w=[F(0)]*32
    for size,prob,inc in [(2,F(3,4),F(2,3)), (4,F(1,4),F(1,2))]:
        choices=list(combinations(sorted(bits-{j}),size))
        for c in choices:
            m=sum(1<<(i-1) for i in c)
            w[m]+=prob*(1-inc)/len(choices)
            w[m+(1<<(j-1))]+=prob*inc/len(choices)
    assert sum(w)==1 and w[0]==0
    return w
def marks(w,i,j):
    return [sum(w[m] for m in range(32) if (m>>(i-1))%2==a and (m>>(j-1))%2==b)
            for a,b in product([0,1],repeat=2)]
a,b=law(5),law(4)
for i,j in combinations(sorted(bits),2):
    assert marks(a,i,j)==marks(b,i,j)==[F(1,8),F(1,4),F(1,4),F(3,8)]
def example(e):
    w=[(1-e)*x+e*y for x,y in zip(a,b)]
    rate=sum(x for m,x in enumerate(w) if bin(m&15).count('1')%2)
    assert rate==e/2
    return w,rate/(2*(1+rate))
u,d=example(F(1,17))
v,r=example(F(16,17))
assert sorted(u)==sorted(v) and all(bool(x)==bool(y) for x,y in zip(u,v))
assert d==F(1,70) and r==F(4,25)
print(json.dumps(dict(pairs=10,masks_with_mass=sum(map(bool,u)),diffusion=[str(d),str(r)]),indent=2))
