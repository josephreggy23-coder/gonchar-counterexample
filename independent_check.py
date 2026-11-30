from flint import fmpz_poly,fmpq,ctx
ctx.prec=256
def G(d):
    z=fmpz_poly([0,1]); return ((z-1)**d-z-1)*z**(d-1)+(z-1)**d
import itertools
for d in range(2,18):
    Z=[r for r,m in G(d).complex_roots()]
    A=[(r.real,r.imag) for r in Z if abs(r)<1 and abs(r-1)<1]
    o=lambda a,b,c:(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    hit=None
    for p in A:
        for t in itertools.combinations([q for q in A if q is not p],3):
            s=[o(t[0],t[1],p),o(t[1],t[2],p),o(t[2],t[0],p)]
            if all(x>0 for x in s) or all(x<0 for x in s): hit=(p,t); break
        if hit: break
    print(d,len(Z),'in A2:',len(A),'HIT '+str([tuple(round(float(x.mid()),6) for x in q) for q in (hit[0],)+hit[1]]) if hit else 'none')
