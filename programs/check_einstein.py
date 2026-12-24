# The linearised Einstein equations Ric = -(n+1) g computed from the full Riemannian Kottler metric f dt^2 + dr^2/f + r^2 gamma,
# arithmetic modulo p = 2^31-1, power series in r - r1. The dimension n, k^2, w^2 and the mass are random residues. The metric is written on
# (t, r, theta) x S^(n-1), with a scalar harmonic S(theta) on the horizon, in the gauge X_a = 0, H_T = 0. Needs numpy.
# 1. The fields built from a solution of the master equation solve the equations.  2. For fixed w and k the solution space has dimension two.
import numpy as np, random, sys
p=2**31-1; L=6; rnd=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
inv=lambda a: pow(int(a)%p,p-2,p)
class T:
    B=1
    def __init__(s,a=None,b=None):
        s.a=np.zeros((3,3,L),np.int64) if a is None else a; s.b=np.zeros((3,3,L,T.B),np.int64) if b is None else b
    def __add__(s,o): o=lift(o); return T((s.a+o.a)%p,(s.b+o.b)%p)
    __radd__=__add__
    def __neg__(s): return T((-s.a)%p,(-s.b)%p)
    def __sub__(s,o): return s+(-lift(o))
    def __rsub__(s,o): return lift(o)-s
    def __mul__(s,o):
        if not isinstance(o,T): o=int(o)%p; return T(s.a*o%p,s.b*o%p)
        a=np.zeros((3,3,L),np.int64); b=np.zeros((3,3,L,T.B),np.int64)
        for it,(x,y) in enumerate(((s,o),(o,s))):
            for i,j,k in zip(*np.nonzero(x.a)):
                c=int(x.a[i,j,k])
                if it==0: a[i:,j:,k:]=(a[i:,j:,k:]+c*y.a[:3-i,:3-j,:L-k])%p
                b[i:,j:,k:]=(b[i:,j:,k:]+c*y.b[:3-i,:3-j,:L-k])%p
        return T(a,b)
    __rmul__=__mul__
    def inv(s):
        y=lift(inv(s.a[0,0,0]))
        for _ in range(5): y=y*(2-s*y)
        return y
    def d(s,v):
        m=[3,3,L][v]; r=T()
        for i in range(1,m):
            q=[slice(None)]*3; q[v]=i; w=list(q); w[v]=i-1
            r.a[tuple(w)]=s.a[tuple(q)]*i%p; r.b[tuple(w)]=s.b[tuple(q)]*i%p
        return r
def lift(o):
    if isinstance(o,T): return o
    r=T(); r.a[0,0,0]=int(o)%p; return r
def pm(a,b):
    c=[0]*L
    for i in range(L):
        for j in range(L-i): c[i+j]=(c[i+j]+a[i]*b[j])%p
    return c
def pi(a):
    c=[inv(a[0])]+[0]*(L-1)
    for k in range(1,L): c[k]=-sum(a[j]*c[k-j] for j in range(1,k+1))*c[0]%p
    return c
pd=lambda a:[(j+1)*a[j+1]%p for j in range(L-1)]+[0]
pa=lambda *t:[sum(z)%p for z in zip(*t)]
ps=lambda k,a:[k*x%p for x in a]
one=[1]+[0]*(L-1); half=inv(2)
def power(r,e):      # r^e as series for residue e:  y' = e y / r, value at r1 free -> normalised 1
    y=[1]+[0]*(L-1); ri=pi(r)
    for k in range(L-1): y[k+1]=e*pm(y,ri)[k]*inv(k+1)%p
    return y
def rank_null(M):
    M=[list(map(int,r)) for r in M]; piv=[]; r=0; nc=len(M[0])
    for c in range(nc):
        q=next((i for i in range(r,len(M)) if M[i][c]%p),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]; iv=inv(M[r][c]); M[r]=[x*iv%p for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: k=M[i][c]; M[i]=[(x-k*y)%p for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(nc) if c not in piv]; N=[]
    for fr in free:
        v=[0]*nc; v[fr]=1
        for i,c in enumerate(piv): v[c]=-M[i][fr]%p
        N.append(v)
    return r,N
class Bg: pass
def background(K,n=None,r1=None,x1=None,k2=None,w2=None,m0=False):
    b=Bg(); R=lambda:rnd.randrange(2,p); b.K=K; b.n=n or R(); b.r=[r1 or R(),1]+[0]*(L-2)
    b.x=ps(x1 or R(),power(b.r,1-b.n)); b.f=pa(ps(K,one),pm(b.r,b.r),ps(-1,b.x)); b.k2=b.n if m0 else (k2 or R()); b.w2=R() if w2 is None else w2
    b.m=(b.k2-b.n*K)%p; b.H=pa(ps(b.m,one),ps(b.n*(b.n+1)*half,b.x)); return b
def equations(b,h,static=False,cosS=False):
    # h = (Ftt,Frr,Ftr,F): arrays (L,B) of series coefficients of lower components; returns rows [component][order s] of coefficient vectors
    n,K=b.n,b.K; N=n-1; q=rnd.randrange(2,p)
    if K==1: s0=2*q*inv(1+q*q)%p; c0=(1-q*q)*inv(1+q*q)%p
    elif K==0: s0,c0=q,1
    else: s0=2*q*inv(1-q*q)%p; c0=(1+q*q)*inv(1-q*q)%p
    S0,S1=(c0,-s0%p) if cosS else (rnd.randrange(p),rnd.randrange(p))
    def ser(v,c):
        t=T()
        for j,z in enumerate(c[:[3,3,L][v]]):
            e=[0,0,0]; e[v]=j; t.a[tuple(e)]=z%p
        return t
    s=ser(1,[s0,c0,-K*s0*half]); S=ser(1,[S0,S1,(-N*c0*inv(s0)*S1-b.k2*S0)*half])
    c,d=rnd.randrange(p),rnd.randrange(p)
    P=ser(0,[c,-b.w2*d,-b.w2*c*half]); Q=ser(0,[d,c,-b.w2*d*half])       # P'=-w2 Q, Q'=P
    if static: P=ser(0,[1,0,0]); Q=ser(0,[1,0,0])
    def E(prof,z):                                                       # epsilon part prof(r)*z(t,theta)
        t=T()
        for i,j in zip(*np.nonzero(z.a[:,:,0])): t.b[i,j]=prof*int(z.a[i,j,0])%p
        return t
    PS,QS=P*S,Q*S; r,f,fi=ser(2,b.r),ser(2,b.f),ser(2,pi(b.f)); Ftt,Frr,Ftr,F=h; Z=T()
    g=[[f+E(Ftt,PS),Z,E(Ftr,QS)],[Z,r*r+(r*r)*E(2*F%p,PS),Z],[E(Ftr,QS),Z,fi+E(Frr,PS)]]     # order (t,theta,r)
    det=(g[0][0]*g[2][2]-g[0][2]*g[0][2]).inv()
    G=[[g[2][2]*det,Z,-(g[0][2]*det)],[Z,g[1][1].inv(),Z],[-(g[0][2]*det),Z,g[0][0]*det]]
    W=r*s; W=W+W*E(F,PS); R3=range(3)
    dg=[[[g[i][j].d(k) for k in R3] for j in R3] for i in R3]
    su=lambda it:sum(it,T())
    low=[[[ (dg[l][j][k]+dg[l][k][j]-dg[j][k][l])*half for k in R3] for j in R3] for l in R3]
    Ga=[[[su(G[i][l]*low[l][j][k] for l in R3 if (i-l)%2==0) for k in R3] for j in R3] for i in R3]
    dW=[W.d(i) for i in R3]; Wi=W.inv(); lam=n+1
    he=[[dW[i].d(j)-su(Ga[l][i][j]*dW[l] for l in R3) for j in R3] for i in R3]; out={}
    for i in R3:
        for j in range(i,3):
            Ric=su(Ga[l][i][j].d(l)-Ga[l][i][l].d(j)+su(Ga[l][l][u]*Ga[u][i][j]-Ga[l][j][u]*Ga[u][i][l] for u in R3) for l in R3)
            out['tzr'[i]+'tzr'[j]]=Ric-he[i][j]*Wi*N+g[i][j]*lam
    bx=su(G[i][j]*he[i][j] for i in R3 for j in R3 if (i-j)%2==0); gr=su(G[i][j]*dW[i]*dW[j] for i in R3 for j in R3 if (i-j)%2==0)
    out['ff']=(1-gr)*(N-1)-W*bx+W*W*lam
    for k,v in out.items(): assert not v.a[0,0,:L-2].any(),('background',k)
    return {k:v.b[0,0,:L-2] for k,v in out.items()}
def fields(b,u0,u1,spoil=0):   # the fields as functions of u, from the author's paper on scalar-type mode stability, with sigma^2 = w^2; F_rt is proportional to d/dt P = -w^2 Q
    n=b.n; ri=pi(b.r); Hi=pi(b.H); fi=pi(b.f); fp=pd(b.f)
    V1=pm(ps(b.k2*half,pm(b.f,pm(pm(ri,ri),Hi))),pa(ps(2*b.m,one),ps(-(n+1)*(n-2)+spoil,b.x)))
    hh=pa(ps(n*half-1,ri),pm(pd(b.H),Hi)); g1=pa(ps(2,hh),ps(-1,pm(fp,fi))); g0=pm(pa(V1,ps(b.w2,one)),pm(fi,fi)); u=[u0,u1]+[0]*(L-2)
    for k in range(L-2): u[k+2]=(sum(g1[j]*(k-j+1)*u[k-j+1]+g0[j]*u[k-j] for j in range(k+1)))*inv((k+2)*(k+1))%p
    du=pd(u); fu=pm(b.f,du); rp=power(b.r,2-n); c=pm(rp,ps(half,Hi)); r=b.r
    A=lambda sg:pa(ps(2*b.w2,pm(r,fi)),ps(sg*b.k2,ri),pm(pm(r,V1),fi)); rf=pm(pm(r,fp),fi); rh=ps(2,pm(r,hh))
    F=pm(c,pa(ps(b.k2*inv(n),pm(u,ri)),fu))
    X=ps(-1,pm(c,pa(pm(A(1),u),pm(fu,pa(ps(n+2,one),ps(-1,rf),rh))))); Y=pm(c,pa(pm(A(-1),u),pm(fu,pa(ps(2-n,one),ps(-1,rf),rh))))
    Zt=pm(ps(2,c),pa(pm(u,pa(one,ps(-half,rf))),pm(r,du)))
    Ftt=pm(b.f,pa(X,ps(2,F))); Frr=pm(fi,pa(Y,ps(2,F))); Ftr=ps(-b.w2,Zt)
    return [Ftt,Frr,Ftr,F],u,(X,Y,Zt)
def sp(b,static=False,cosS=False,trace=False):          # all solutions as series: rank computation; dimension of the space of (value, first derivative) at r1
    h=[np.zeros((L,4*L),np.int64) for _ in range(4)]
    for i in range(4):
        for k in range(L): h[i][k,i*L+k]=1
    rows=[]
    for _ in range(1 if cosS else 2):
        e=equations(b,h,static,cosS); rows+=[r for v in e.values() for r in v]
    if trace:
        fi=pi(b.f)
        for k in range(L-1):
            v=[0]*(4*L)
            for j in range(k+1): v[j]=fi[k-j]; v[L+j]=b.f[k-j]
            v[3*L+k]=2*(b.n-2)%p; rows.append(v)
    r,N=rank_null(rows); proj=[[v[i*L+k] for i in range(4) for k in range(2)] for v in N]; return rank_null(proj)[0],N
if __name__=='__main__':
    fail=0
    def report(name,ok):
        global fail; fail+=not ok; print(('ok      ' if ok else 'FAILED  ')+name)
    def tensor(ff): return [np.array([[ff[0][i][k],ff[1][i][k]] for k in range(L)],np.int64) for i in range(4)]
    T.B=2
    for K in (1,0,-1):
        for w2 in (None,None,0):                        # the highest order of the series is not used: it contains a coefficient of u beyond the truncation
            b=background(K,w2=w2); e=equations(b,tensor([fields(b,1,0)[0],fields(b,0,1)[0]]),static=(w2==0))
            report('K=%2d %s: the fields of the master equation solve the linearised Einstein equations'%(K,'w=0 ' if w2==0 else 'w!=0'),not any(v[:L-3].any() for v in e.values()))
        b=background(K); e=equations(b,tensor([fields(b,1,0,1)[0],fields(b,0,1,1)[0]]))
        report('K=%2d control: a changed potential is rejected'%K,any(v[:L-3].any() for v in e.values()))
    T.B=4*L
    for name,kw,want in (('m != 0, w != 0',{},2),('m != 0, w = 0',dict(w2=0),2),('l = 1 with condition (E1), w != 0',dict(m0=True),2),
                         ('l = 1 with condition (E1), w = 0',dict(m0=True,w2=0),2),('control: l = 1 without (E1), gauge freedom left',dict(m0=True,ctrl=1),4)):
        for K in ((1,) if 'm0' in kw else (1,0,-1)):
            k2=dict(kw); c=k2.pop('ctrl',0); b=background(K,**k2); m0='m0' in kw; st=kw.get('w2')==0
            d,N=sp(b,static=st,cosS=m0,trace=m0 and not c)
            report('K=%2d %s: dimension of the solution space %d, expected %d'%(K,name,d,want),d==want)
            if st: report('K=%2d %s: F_tr = 0'%(K,name),not any(v[2*L+k] for v in N for k in range(2)))
    print('RESULT ALL CHECKS PASSED' if not fail else 'RESULT %d FAILED'%fail); sys.exit(1 if fail else 0)
