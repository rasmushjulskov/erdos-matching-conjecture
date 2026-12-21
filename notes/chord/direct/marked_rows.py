"""Independent marked inequalities computed on the two explicit set layers."""
from sample import Q, gram, mean, powers


class MarkedRows:
    def site_tests(self):
        s = self.obs
        q,l,z,cp,c,j = s.q,s.sep,s.z,s.Cp,self.Cu,self.Ju
        left = -s.tau*c
        self.ge('top mean',q)
        self.ge('separation',q-l)
        self.ge('separation',l-z)
        for t in (q,l,z):
            self.ge('top range',t+s.tau*q)
            self.ge('top range',cp-t)
            self.ge('top range',(t-left)*(c-t))
        def test(name,ids,degree,power,lo,hi):
            base = [powers(s.c[i],degree)[power:] for i in ids]
            self.matrix(name,gram(base,[s.s]*len(ids)))
            for suffix,a,b in [(' interval',True,True),(' upper',False,True),(' lower',True,False)]:
                weights = [s.s*((s.c[i]-lo) if a else 1)*((hi-s.c[i]) if b else 1) for i in ids]
                self.matrix(name+suffix,gram([u[:-1] for u in base],weights))
        test('top',s.mark,4,0,left,c)
        test('other',s.ordinary,4,1,-j,c)
        vecs = [powers(s.c[i],4) for i in s.ordinary]
        self.matrix('other all',gram(vecs,[s.s/s.r]*s.P))
        self.matrix('other interval all',gram([v[:3] for v in vecs],
                       [s.s*(c-s.c[i])*(s.c[i]+j)/s.r for i in s.ordinary]))
        self.matrix('top interval refined',gram([powers(u,3) for u in s.c[:s.m]],
                       [s.s*(u-left)*(cp-u) for u in s.c[:s.m]]))
        self.ge('top variance',s.Vm)
        self.ge('other variance',s.Va)
        for high in (cp,c):
            self.ge('top quadratic',mean([(high-u)*(u-l) for u in s.c[:s.m]]))
        self.ge('top variance',mean([(c-u)*(u-left) for u in s.c[:s.m]]))
        self.matrix('top indicator',gram([[v,v*v,v*int(i<s.m)] for i,v in enumerate(s.c)],
                                           [s.s]*s.n))

    def costs(self):
        s = self.obs
        q,l,cp,c = s.q,s.sep,s.Cp,self.Cu
        lo,hi = self.interval
        u,w,t,y,p,r = s.u0,s.u1,s.t0,s.t1,s.p0,s.p1
        for a in [u,w,t,y,p,r]:
            self.ge('probability',a)
            self.ge('probability',1-a)
        for a,b in [(p,t),(r,y)]:
            self.ge('at least one',a-b)
            self.ge('at most all',b-a/s.m)
        self.ge('weakest failure',r-p)
        self.ge('positive gap',s.pi-(Q(1,25) if s.k in (3,4) else Q(1,2*s.k)))
        self.ge('exterior range',(s.pi-lo)*(hi-s.pi))
        self.ge('top range',(q-l)*(c-q))
        # Count each failure explicitly, retaining the number of marks.
        upper,lower,last = Q(0),Q(0),Q(0)
        mult = []
        for j,(f,counts,_) in enumerate(s.layers()):
            layer = (s.X,s.Y)[j]
            missing = [(1-z)*s.coefs[j]/len(f) for z in f]
            mult.append(s.layers()[j][2]*mean([(1-a)*int(k>=2) for a,k in zip(f,counts)]))
            for z,k,row in zip(missing,counts,layer):
                if k:
                    upper += z*(len(row)-k)/s.r
                    lower += z*max(k-2,0)
                if s.m-1 in row and k>=2:
                    last += z/s.s
        self.ge('largest loss',upper)
        a,b = self.er
        h,k = self.vr
        exterior = Q(1,30) if s.k in (3,4) else Q(1,20 if self.area in ('y','corner') else 25)
        signs = mult+[lower,u-w,y-t,s.pi-lo,hi-s.pi,u-lo,hi/(1-s.beta)-u,
                      1-u-p,1-w-r,c-q,last,s.W-exterior]
        for z in signs:
            self.ge('loss',z)
            for x in [s.e-a,b-s.e,s.v-h,k-s.v,c-q,q,s.pi-lo,hi-s.pi]:
                self.ge('loss product',z*x)

    def selector(self):
        s = self.obs
        def bound(h):
            # For a nonzero failure count interpolate between d=1 and d=m.
            total = Q(0)
            for j,(p,t,prob) in enumerate([(s.p0,s.t0,1-s.beta),(s.p1,s.t1,s.beta)]):
                v = (s.m*t-p)/(s.m-1)
                total += prob*((p-v)*s.avoid(j,s.m,1)**h+v)
            return total
        r = s.selector_mean
        h = s.beta-(1+Q(1,2*s.m))*r
        o = Q(1,s.m) if s.k in (3,4) else Q(3,4*s.m)
        self.ge('selector',r)
        self.ge('selector',bound(1)-r)
        self.ge('selector',h)
        self.matrix('selector',[[bound(2),r,h],[r,1,0],[h,0,o*o*(1/self.interval[0]-1)]])

    def ordered(self):
        s = self.obs
        q,l,z,v = s.q,s.sep,s.z,s.v
        c,J = self.Cu,self.Ju
        for u in (l,z):
            for high,lo in [(c,-s.tau*c),(c,Q(0)),(s.Cp,-s.tau*s.Cp)]:
                cost = Q(0)
                for i,x in enumerate(s.c):
                    margin = (high-lo)**2 if i<s.m else 0
                    cost += (x-u)*(margin-(x-lo)**2)
                self.ge('cubic',s.s*cost)
            self.ge('separation',(u+s.tau*q)*(q-u))
            for a in [v-self.vr[0],self.vr[1]-v]:
                for b in [u+s.tau*c,c-u]:
                    self.ge('separation',a*b)
        tail = s.c[s.m:]
        for upper in (z,self.upper):
            self.ge('ordered tail',s.s*sum((upper-a)*a*a for a in tail))
        mean_c = mean(tail)
        vec = [[a-mean_c,(a-mean_c)**2] for a in tail]
        self.ge('central',s.s*sum((a+J)*a*a for a,h in vec))
        self.ge('central',s.s*sum((z-a)*(a-mean_c)**2 for a in tail))
        self.ge('central',s.s*sum((z-a)*(a+J)*(a-mean_c)**2 for a in tail))
        self.matrix('central',gram(vec,[s.s]*s.P))

    def extra_scalars(self):
        s = self.obs
        lo,hi = self.interval
        a,b = self.er
        u,w = self.vr
        q,z,l,e,v,c = s.q,s.z,s.sep,s.e,s.v,self.Cu
        h,j,k = (s.site(n,True) for n in [2,3,4])
        S,T = s.site(3),s.site(4)
        V,x,y = s.Va,s.u0,s.u1
        self.outer('marked means',[1,v,q,h,q*q,q*v,e,q*e,e*v,S,j,T,k,e*e,v*v,x,y])
        self.outer('joint means',[1,e,v,q,h,q*q,V,z,x,y,s.pi,l,j,S])
        gap = mean([(c-t)*(t-l) for t in s.c[:s.m]])
        for t in [q,c-q,q+s.tau*q,z+s.tau*q,l-z,self.sharp-z,V,gap,s.Vm/s.s0,
                  s.pi-lo,hi-s.pi,x,y,x-y,e-a,b-e,v-u,w-v]:
            self.outer('marked range',[1,q,v,z,x,y,e],t)
        for t in [w-V,w-v+s.Vm,(c-q)*(q-l),hi-s.pi,s.pi-lo,gap]:
            self.ge('marked variance',t*V)
        for t in [c-q,q]:
            self.ge('marked variance',t*s.Vm)
        for t in [(e-a)*(b-e),(v-u)*(w-v),1-x,h,s.Vm,s.W,1-s.W]:
            self.outer('marked products',[1,e,v,q,x,y],t)

    def traces(self):
        s = self.obs
        def scalars(l):
            return [((),a,(),0) for a in l]
        q = s.q
        base = scalars([1,q,q*q,s.e,s.v,s.site(2,True),s.u0,s.u1])
        base += [((1,),1,(),0),((1,),q,(),0),((2,),1,(),0),((1,1),1,(),0),
                 ((),1,('U',),0),((),1,('J',),0)]
        extra = [((),q,(),1),((),1,(),1),((),1,(),2),((1,),1,(),1)]
        supported = scalars([1,q,s.e,s.v,s.u0,s.u1])+[((1,),1,(),0)]
        for t in 'wvdhq':
            for j in (0,1,2):
                vec = base+extra if j==1 else base
                label = str(j)+t
                self.matrix('trace '+label,self.state(t,vec,marker=j))
                if t in 'wvh':
                    vec = [supported[:],supported+[extra[1]],supported[:1]][j]
                    self.matrix('trace positive '+label,self.state(t,vec,marker=j,
                                extra='low' if t=='h' else 'U'))

    def marked(self):
        self.site_tests()
        self.costs()
        self.selector()
        self.links()
        self.ordered()
        self.projections(marked=True)
        self.traces()
        self.extra_scalars()

