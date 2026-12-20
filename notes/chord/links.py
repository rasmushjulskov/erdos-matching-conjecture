"""One-point restrictions obtained by removing the k-1 marks and one more label."""
from fractions import Fraction as Q
from algebra import gram
from sampling import memo


class Restrictions:
    @memo
    def exterior_link(self, layer, j):
        # s times the sum of c_i^j u_{layer,i} off the marks.
        # Degree zero returns y times the result throughout this file.
        if not j:
            return self.tail(0)*[self.z0, self.z1][layer]
        t = ['g', 'h'][layer]
        return self.s0*self.P/(1-layer*self.y)*self.term(t, 0, 0, (j,))

    @memo
    def single_hit(self, layer, j):
        # Coefficient before multiplication by s, conditional on exactly one mark.
        if not j:
            return (1-(1+layer)*self.y)*[self.t0, self.t1][layer]
        t = ['d', 'q'][layer]
        return self.term(t, 1, 0, (j,))-self.term(t, 1, j)

    def omission(self, layer):
        return 1-self.x*(1-(1+layer)*self.y)/self.P

    def chord(self, layer, failures, positive, sharp):
        """Upper bound on the increase in selector cost from failed marks."""
        d = self.ft if layer else self.dt
        y = self.y/(1-self.y)
        jump = d*(1-y)/(1-y+self.x*y) if layer else d/(1-y)
        z = (1-d)*failures
        if sharp:
            z -= (1-d-jump)*self.x/(1-self.x)*(positive-failures)
        return z

    def cover_cost(self, sharp, j=None):
        def cost(i):
            t, p = [(self.t0,self.p0), (self.t1,self.p1)][i]
            off = self.omission(i)
            # P(d>0 | i absent) >= (P(d>0)-P(i present))/P(i absent).
            if j is None:
                return self.chord(i, t/off, (p+off-1)/off, sharp)
            omitted = (self.tail(j)*t-self.s*self.single_hit(i,j))/off
            return self.chord(i, omitted, self.tail(j)*(p+off-1)/off, sharp)
        return (1-self.ft)/self.dt*cost(0)+cost(1)

    def link_gap(self, j, sharp):
        return (self.cover_cost(sharp, j)-(1-self.ft)*self.exterior_link(0,j)
                - self.ft*self.exterior_link(1,j))

    def exterior_budget(self, j):
        t = self.tail(j)
        nxt = self.tail(j+1)*(1 if j else self.y)
        return ((self.Cp-self.eta*(1-self.B*self.x*self.y))*t - nxt
                + self.eta*(self.A*self.exterior_link(0,j)
                            + self.B*(1-self.x*self.y)*self.exterior_link(1,j))
                - self.a0*self.T0*self.single_hit(0,j)
                - self.a1*self.T1*self.single_hit(1,j))

    @memo
    def mark_budget(self, j):
        return (self.Cp*self.top(j)-self.top(j+1)
                -self.a0*self.T0*self.term('d', 1, j)
                -self.a1*self.T1*self.term('q', 1, j))

    def links(self):
        def high(sharp):
            return self.Cp-self.eta*(1-self.B*self.x*self.y) + (
                   self.eta*self.a/(1-self.ft))*self.cover_cost(sharp)
        self.link_upper, self.sharp = high(False), high(True)
        self.ge('link point', self.sharp-self.z)
        self.ge('link point', self.link_upper-self.z)

        # The zero-degree moments are stored with an extra y.
        # Use the basis (y,c,c^2) and the separate constant term.
        def budget(name, fn):
            terms = [fn(j) for j in range(5)]
            self.ge(name, terms[0])
            self.psd(name, gram(range(3), lambda i,j: terms[i+j]*(self.y if not i*j else 1)))
        budget('exterior budget', self.exterior_budget)
        budget('link cost', lambda j: self.link_gap(j,False))
        budget('link sharp', lambda j: self.link_gap(j,True))
        f = self.mark_budget
        self.psd('mark budget', gram(range(2), lambda i,j: f(i+j)))
        self.psd('mark budget cap', gram(range(2), lambda i,j: self.Csharp*f(i+j)-f(i+j+1)))
        self.psd('mark budget floor', gram(range(2), lambda i,j: f(i+j+1)-self.sep*f(i+j)))

        # Conditional first moments on a shifted slice of exterior labels.
        for layer, t in enumerate(('g','h')):
            for m in (0, 1):
                size = 1-(layer+m)*self.y
                d1 = self.term(t,m,0,(1,))-(self.term(t,m,1) if m else 0)
                d1 += size*self.q/self.P*self.term(t,m)
                d2 = self.term(t,m,0,(2,))-(self.term(t,m,2) if m else 0)
                d2 -= size*self.tail(2)*self.term(t,m)/(self.s0*self.P)
                self.ge('ordered link', d1)
                self.ge('ordered link', (self.z-self.tau*self.q)*d1-d2)
                self.ge('ordered link', d2+(self.Jmax+self.tau*self.q)*d1)
            bad = ['d','q'][layer]
            self.ge('ordered mark', self.q*self.term(bad,1)-self.term(bad,1,1))
