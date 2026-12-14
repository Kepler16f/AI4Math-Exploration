from fractions import Fraction as F
from math import comb
from functools import lru_cache

@lru_cache(None)
def p(r,s):
    assert 4 <= r <= 10 and r <= s <= 14 and s <= 2**r-1
    if r == 4:
        return F((15-s)*168,2**12)
    return min(p(r-1,s-j)*F(8-j,8)
               for j in range(1,min(s-r+1,(s-1)//2)+1))

# e > 8/3 and e < 11/4, by its series.
elo,ehi=F(8,3),F(11,4)
D=1+2*127*7
for r in range(4,11):
    b=p(r,14); hazard=b*2**30/(168*ehi*D)
    print(f'rank {r}: {b}, hazard > {hazard} ~ {float(hazard):.6f}')
    if r==4:
        assert hazard>53 and 4*15*2**40 < elo**53
    else:
        assert hazard>79 and 4*comb(1023,14)<elo**79
D=1+2*511*15
assert F(2**36,4*31)/(ehi*D)>393 and 4*2**390<elo**393
# Five hyperplanes of F_2^4 with trivial total intersection.
for w,expected in [(2,395),(3,389),(4,391)]:
    normals=[1,2,4,8,(1<<w)-1]
    union=0
    for v in range(16):
        degree=sum((v&a).bit_count()%2==0 for a in normals)
        union+=32-2**(5-degree)
    assert union==expected and union>379
    print(f'weight {w}: union including zero {union}')
# Jensen bound h>=6 in both dimensions: h/(h+1)*(1-2^(-(h+1)/2)) is increasing.
# At h=6, use 2^(-7/2)<1/8, giving 2*6/7*7/8=3/2, strictly.
# At h=5 when a pair intersects in dimension <=b-2, size-biased mean <= 29/10.
f=lambda d:F(1, d)*(1-F(1,2**d))
sharp=F(1,10)*f(2)+F(9,10)*f(3)
assert sharp==F(3,10)
assert 5*2**8*sharp==384 and 5*2**10*sharp==1536
assert 4*127-(6*15+2*16)==386
assert 4*127-(6*15+3*16)+(7+3*3)==386
assert 4*511-(5*63+127)==1602
print('All exact arithmetic checks passed.')
