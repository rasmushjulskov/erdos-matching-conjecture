"""Direct expected entries of every unmarked block, including the boundary."""
from functools import cache
from itertools import combinations
from sample import Q, FEATURES, dot, mean, gram, mask, tuples


class Plain:
    def band(self,tag,C,L,D,S=None):
        k,r,n = self.obs.k,self.obs.r,self.obs.n
        a = Q(r-1,n-r-1)
        b = a*Q(r-2,n-r-2)
        indices = range(len(C))
        def minus(M):
            return [[M[i][j]-L[i][j] for j in indices] for i in indices]
        R,W = minus(C),minus(D)
        self.sums(tag+' lower',indices,lambda i,j:W[i][j]+a*R[i][j])
        self.sums(tag+' upper',indices,lambda i,j:b*R[i][j]-W[i][j])
        if S is not None:
            Z = minus(S)
            self.sums(tag+' square',indices,lambda i,j:
                      a*b*R[i][j]+(b-a)*W[i][j]-Z[i][j])
            entries = [(p,i) for p in (0,1) for i in indices]
            self.sums(tag+' mixed',entries,lambda u,v:[R,W,Z][u[0]+v[0]][u[1]][v[1]])

    def projections(self,marked=False):
        s = self.obs
        data = [s.g,s.w]
        if marked:
            data.extend([[int(z==c) for z in s.countX] for c in (0,1)])
        centered = [[a-mu for a in v] for v in data for mu in [mean(v)]]
        linear = [s.linear(v) for v in centered]
        disjoint = [[-a/s.rho for a in s.disjoint(v)] for v in centered]
        def form(vectors,dual,scale):
            return [[scale*dot(row,col) for col in dual] for row in vectors]
        C = form(centered,centered,Q(1,len(s.X)))
        C[1][1] = s.hbar*(1-s.hbar)*Q((s.r-1)*(s.n-s.r),s.r*(s.n-s.r+1))
        L = form(linear,linear,s.s)
        D = form(centered,disjoint,Q(1,len(s.X)))
        if marked:
            top = [s.linear(s.countX)]+linear[:2]
            self.matrix('count linear',form(top,top,s.s))
            self.band('anchor',C,L,D)
            return
        S = form(disjoint,disjoint,Q(1,len(s.X)))
        self.matrix('linear',L)
        self.band('base',C,L,D,S)
        self.ge('total energy',s.A**2*C[0][0]+2*s.A*s.B*C[1][0]+s.B**2*C[1][1]-s.b**2*s.v)
        self.ge('ordered projections',L[0][1])
        self.ge('first',s.b**2*s.v-Q(3,400*s.m)-Q(11,100)*s.e)
        kt = s.disjoint(s.T)
        for t in 'wv':
            self.ge('residual cap',mean([row[t]*s.U[i]*kt[i] for row,(i,j,z)
                                         in zip(s.weights,s.rows)]))
        self.matrix('joint linear',mask(s.L,[i for i in range(len(FEATURES)) if i!=3]))
        self.band('joint',*[mask(M,range(3,len(FEATURES))) for M in (s.C,s.L,s.D)])

    def local(self):
        s = self.obs
        raw = s.site
        x = [[i,i*i,i**3,i**4] for i in s.c]
        c = [(s.C0-i)*(s.J0+i)*s.s for i in s.c]
        self.matrix('power',gram(x,[s.s]*s.n))
        self.matrix('power cap',gram([v[:3] for v in x],c))
        x = [[1]+v[:3] for v in x]
        self.matrix('power mass',gram(x,[s.s/s.r]*s.n))
        self.matrix('power support',gram([v[:3] for v in x],[i/s.r for i in c]))
        self.sums('power covariance',[2,3],lambda i,j: s.v*raw(i+j)-raw(i+1)*raw(j+1))
        q,v = s.e,s.v
        values = [1,q,v,raw(3),raw(4),q*q,q*v,v*v]
        values.extend(s.moment(t,p) for t,p in FEATURES if t=='h' and p or t=='t' and p==(1,1))
        self.outer('scalars',values)
        self.ge('clique gap',s.hbar-Q(264,1000))
        for val,(lo,hi) in [(s.e,self.er),(s.v,self.vr)]:
            for a in (val-lo,hi-val,(val-lo)*(hi-val)):
                self.outer('range',[1,s.e,s.v],a)

    def state(self,t,features,marker=None,extra=None):
        """One Gram matrix by multiplying the features on each observation."""
        s = self.obs
        @cache
        def integral(p,h,fields):
            w = lambda extra=():s.moment(t,p,tuple(sorted(fields+extra)),marker,h)
            if extra is None:
                return w()
            if extra=='low':
                return (w(('U',))-(s.A-s.hbar)*w()/(s.m*s.rho*s.b)
                        -w(('J',))/(s.m*s.b))
            if extra=='small':
                cap = 1-Q(s.r,s.r-1)*s.B/(1+s.B/(s.r-1))
                return (cap-s.hbar)*w()+s.rho*w(('J',))
            assert extra=='U'
            return w(('U',))
        out = []
        for p,a,u,g in features:
            row = []
            for q,b,v,h in features:
                row.append(a*b*integral(tuple(sorted(p+q)),g+h,tuple(sorted(u+v))))
            out.append(row)
        return out

    def plain_states(self):
        s = self.obs
        def terms(d):
            return [(p,1,(),0) for p in tuples(d)]+[((),1,(z,),0) for z in ('U','J')]
        extended = terms(3)+[(p,c,(),0) for p in [(),(1,),(2,),(1,1)] for c in (s.e,s.v)]
        extended += [((1,1,1,1),1,(),0),((),s.site(3),(),0),((),s.site(4),(),0)]
        for t,name in zip('wvdhq','wvdho'):
            self.matrix('state '+name,self.state(t,extended))
            self.matrix('fourth '+name,self.state(t,terms(4)))
        small = [(p,1,(),0) for p in [(),(1,),(2,),(1,1)]]+[((),c,(),0) for c in (s.e,s.v)]
        for t in 'wvh':
            self.matrix('residual '+t,self.state(t,small,extra='low' if t=='h' else 'U'))
            if t!='h':
                self.matrix('smaller rank '+t,self.state(t,small,extra='small'))

    def boundary(self):
        s = self.obs
        for p in tuples(3):
            if p:
                # The equality must vanish, even on a fractional instance.
                self.equal('insertion',0)
        H = dict(zip(s.Y,s.h))
        # Sum over UNordered pairs, taking the difference of the two flags.
        data = []
        for i,X in enumerate(s.X):
            l,q = sum(s.c[j] for j in X),sum(s.c[j]**2 for j in X)
            delh = {j:H[tuple(z for z in X if z!=j)] for j in X}
            for a,b in combinations(X,2):
                t,u = s.c[a],s.c[b]
                w = Q(delh[a]-delh[b])*(u-t)/len(s.rows)
                assert w>=0
                if w:
                    cap = [(t-u)**2,(self.Cu-t)*(self.Cu-u),(self.Ju+t)*(self.Ju+u),
                           (self.Cu-t)*(self.Ju+u)+(self.Cu-u)*(self.Ju+t)]
                    data.append(([1,l,t+u,q,l*l,(t+u)*l],w,s.U[i],cap))
        assert data
        for field in [False,True]:
            vectors = [line[:3 if field else 6] for line,*_ in data]
            weights = [w*z if field else w for _,w,z,_ in data]
            self.matrix('boundary '+str(field),gram(vectors,weights))
            for j in range(4):
                weights2 = [f[j]*w for (*_,f),w in zip(data,weights)]
                self.matrix('boundary cap',
                            gram([v[:1 if field else 2] for v in vectors],weights2))

    def plain(self):
        self.projections()
        self.plain_states()
        self.boundary()
        self.local()

