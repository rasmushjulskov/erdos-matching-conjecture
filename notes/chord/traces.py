"""Traces on rows with zero, one and at least two of the first k-1 labels."""
from math import prod
from fractions import Fraction as Q
from algebra import Poly, gram, join, combine
from sampling import collect, memo, split


class Conditional:
    @memo
    def exterior_raw(self, drop, p):
        out = Poly()
        for (ground, pattern), count in collect(p):
            k = len(ground)
            c = self.law.coefficient(1-drop*self.y, self.P, pattern, k)
            out += count*c*prod(self.tail(d) for d in ground)/self.s0**k
        return out

    @memo
    def whole(self, lower, count, h, p):
        if not count:
            assert not h
            return self.exterior_raw(lower, p)
        return sum(self.exterior_raw(lower+1, q)*self.top(h+sum(a))
                   for q, a in split(p))/self.s0

    @memo
    def inserted(self, count, h, p):
        # Given the number of marks on X, condition on deleting a mark.
        z = self.term('h', count, h, p)
        x, y = self.x, self.y
        prob = y/(self.P-x*(1-(count+1)*y))
        for q, a in split(p):
            if a:
                j = sum(a)
                z += prob*(self.term('h',count,h,q)*self.tail(j)/self.s0
                           -x*self.term('h', count,h,join(q,(j,)))
                           +(x*self.term('h',1,h+j,q) if count else 0))
        if count:
            value = sum(self.top(h+sum(a))*self.term('h',0,0,q) for q,a in split(p))
            return (1-y)*z+y*value/self.s0
        return z

    @memo
    def term(self, t, count, h=0, p=(), us=()):
        """Conditional expectation given zero or one marks, with state weight t.

        h is the power of the unique mark's coefficient. p are powers summed
        over the row. us lists the fields evaluated on the upper member.
        """
        assert count in (0,1) and (count or h == 0)
        if t == 'q':
            return self.term('o',count,h,p,us)-self.term('h',count,h,p,us)
        if t == 'v':
            return self.term('g',count,h,p,us)-self.term('w',count,h,p,us)
        if t == 'g':
            return self.term('p',count,h,p,us)-self.term('d',count,h,p,us)
        if not us:
            if t in ('p','o'):
                return self.whole(int(t=='o'),count,h,p)
            if t == 'w':
                return self.inserted(count,h,p)
            if not h and not p:
                return dict(h=[self.z1,1-self.t1], d=[1-self.z0,self.t0])[t][count]
        if t == 'o' and not count and 'l' in self.options:
            # Empty lower bin. The upper count is either zero or one.
            g = self.term('p',0,0,p,us)
            f = Poly()
            for q,a in split(p):
                if a:
                    g += self.y*(-1)**len(a)*self.term('p',0,0,join(q,(sum(a),)),us)
                f += (-1)**len(a)*self.term('p',1,sum(a),q,us)
            return (1-self.y)*g+self.y*f
        return self.var('bin', t, count, h, p, us)

    @memo
    def pooled(self, t, p, us):
        if t == 'q':
            return self.pooled('o',p,us)-self.pooled('h',p,us)
        if not us:
            return self.raw(t,p)
        if len(us) == 1:
            return self.field(t,us[0],p)
        assert not p and len(us) == 2
        return self.square(t,*us)

    @memo
    def residual_bin(self, t, p, us):
        a,b = (self.E,self.T1) if t in ('o','h','q') else (self.D,self.E)
        return (self.pooled(t,p,us)-a*self.term(t,0,0,p,us)-b*self.term(t,1,0,p,us))

    def bins(self):
        one, q = Poly(1), self.q
        vec = [one,q,q*q,self.e,self.v,self.top(2),self.z0,self.z1]
        rows = [(0,(),(),i) for i in vec]
        rows += [(0,(1,),(),one), (0,(1,),(),q), (0,(2,),(),one), (0,(1,1),(),one),
                 (0,(),('U',),one), (0,(),('J',),one)]
        marked = [(1,(),(),q),(1,(),(),one),(2,(),(),one),(1,(1,),(),one)]
        pos = [(0,(),(),i) for i in [one,q,self.e,self.v,self.z0,self.z1]]+[(0,(1,),(),one)]
        for t in ('w','v','d','h','q'):
            for j in (0,1,2):
                def state(h,p,f):
                    if j == 2:
                        assert not h
                        return self.residual_bin(t,p,f)
                    return self.term(t,j,h,p,f)

                def val(i,l):
                    h,p,f,a = i
                    k,r,w,b = l
                    return a*b*state(h+k,join(p,r),join(f,w))

                def positive(i,l):
                    h,p,_,a = i
                    k,r,_,b = l
                    p = join(p,r)
                    z = state(h+k,p,('U',))
                    if t == 'h':
                        z -= ((1-self.x*self.y)*(self.A-self.h)*state(h+k,p,())
                              +self.x*state(h+k,p,('J',)))/self.b
                    return a*b*z

                name = str(j)+t
                basis = rows+marked if j == 1 else rows
                self.psd('trace '+name, gram(basis, val))
                if t in ('w','v','h'):
                    active = pos+[(1,(),(),one)] if j == 1 else pos
                    if j == 2 and 't' not in self.options:
                        active = active[:1]
                    self.psd('trace positive '+name, gram(active, positive))

    def anchor(self):
        # The degree-one projections of both upper count indicators are
        # multiples of the centred mark count.
        p = [self.D, self.E]
        x, y, b, B, A = self.x, self.y, self.b, self.B, self.A
        variance = self.s0*(1-y/self.n)
        proj = [p[j]*(j-1/self.n) for j in (0,1)]
        h = self.var('anchor')
        fields = [(b*self.s0*self.q-B*h)/A, h]
        C,L,D = self.base_forms
        self.psd('count linear', [[variance]+fields] + [[fields[i]]+L[i] for i in (0,1)])
        F = B/(1-y+B*y)
        delta = -self.change*(1-y)**2/((1-y+B*y)*(1-y+b*y))

        def pair(kind,i,j):
            if kind == 0:
                return p[i]*(int(i==j)-p[j])
            if kind == 1:
                return proj[i]*proj[j]/variance
            if i+j == 0:
                return p[0]*(delta+(1-x*y)*F)
            return p[1]*delta/(1-y if i+j == 2 else 1)

        def vector(kind,j):
            if kind == 0:
                return [p[j]*(self.term(t,j)-self.mean[t]) for t in 'gw']
            if kind == 1:
                return [u*proj[j]/variance for u in fields]
            U = p[j]*(self.term('p',j,0,(),('U',))-self.u)
            J = p[j]*self.term('p',j,0,(),('J',))
            return [(b*U-B*J)/A,J]

        def extend(kind,base):
            R = [a[:] for a in base]
            for i in (0,1):
                u = vector(kind,i)
                for j in (0,1):
                    R[j].append(u[j])
                R.append(u+[Poly(pair(kind,i,j)) for j in (0,1)])
            return R
        self.band('anchor',extend(0,C),extend(1,L),extend(2,D))
