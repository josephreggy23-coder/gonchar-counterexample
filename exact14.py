# independent: stdlib only, exact integers. d=14; |G(w/N)| < rho^27 with G monic => a zero within rho.
from fractions import Fraction as F
d=14;n=2*d-1;K=220;N=10**K
def mul(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def pw(a,k):
    r=(1,0)
    for _ in range(k):r=mul(r,a)
    return r
def H(w):
    s=pw((w[0]-N,w[1]),d); t=(s[0]-(w[0]+N)*N**(d-1),s[1]-w[1]*N**(d-1)); t=mul(t,pw(w,d-1))
    return (t[0]+s[0]*N**(d-1),t[1]+s[1]*N**(d-1))   # N^n G(w/N)
def c(z):return F(z[0]),F(z[1])
def newton(x,y):
    w=(int(F(x)*N),int(F(y)*N))
    for _ in range(14):
        h=H(w); e=10**(K//2); g=H((w[0]+e,w[1])); D=(g[0]-h[0],g[1]-h[1]); m=D[0]**2+D[1]**2
        q=mul(h,(D[0],-D[1])); w=(w[0]-q[0]*e//m,w[1]-q[1]*e//m)
    return w
pts=[newton(*s) for s in (("0.469135305576646","-0.650265723025882"),("0.473224354857769","-0.411154404066310"),("0.477233016110996","-0.247279813401499"))]
pts.append((pts[0][0],-pts[0][1]))
P=60 # round to 10^-P? keep full
rho=F(1,10**6)
import sys
ok=True
for w in pts:
    h=H(w); ok&= F(h[0]**2+h[1]**2,N**(2*n))<rho**(2*n)
    X,Y=F(w[0],N),F(w[1],N)
    ok&= X**2+Y**2<(1-2*rho)**2 and (X-1)**2+Y**2<(1-2*rho)**2
o=lambda p,q,r:F((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]),N*N)
a,p,b,cc=pts
D=[o(a,b,p),o(b,cc,p),o(cc,a,p)]
print(ok,[float(x) for x in D])
# each det changes by at most 2*(2+2)*rho... bound 20*rho
ok&= min(D)>20*rho or max(D)<-20*rho
print("CERTIFIED" if ok else "FAIL")
