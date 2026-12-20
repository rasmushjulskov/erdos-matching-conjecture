"""Ordinary coefficients split at the last of the first k-1 labels."""
from fractions import Fraction as Q
from algebra import Poly, gram, outer
from sampling import memo
from model import Chord
from traces import Conditional
from links import Restrictions


BINS = {'small': (Q(3, 100), Q(7, 50)),
        'medium': (Q(7, 50), Q(13, 50)),
        'large': (Q(13, 50), Q(1))}


class Marked(Conditional, Restrictions, Chord):
    def __init__(self, interval, options='', exterior=Q(1,25)):
        super().__init__('star', options)
        self.interval = interval
        self.exterior = exterior
        self.split = BINS[interval] if isinstance(interval, str) else interval
        x, y = self.x, self.y
        self.P = (1+x)*(1-y)  # kt multiplied by x/r
        self.s = x*self.s0
        self.Cp = self.C-self.fac*self.B*y*self.n*(1-self.h)/self.b
        self.bt, self.Bt = [self.graph.parameter(k) for k in ('bt', 'Bt')]
        ty = y/(1-y)
        self.ft = self.bt/(1-ty+self.bt*ty)
        self.Ft = self.Bt/(1-ty+self.Bt*ty)
        self.dt, self.Dt = (1-ty)*self.ft, (1-ty)*self.Ft
        self.T0, self.T1 = (1-self.E)/(1-y), self.E*(1-y)/(1-y+x*y)
        self.q = self.top(1)/self.s0
        self.sep = self.var('sep')
        self.z = self.var('z')
        self.Vm = self.top(2)-self.s0*self.q**2
        self.Va = self.tail(2)-self.s0*self.tau*self.q**2
        self.z0, self.z1, self.t0, self.t1, self.p0, self.p1 = (
            self.var(i) for i in ('z0', 'z1', 't0', 't1', 'p0', 'p1'))
        self.W = (1-self.E)*self.z0+self.E*self.z1
        self.mass = (1-self.Bt)*self.z0+self.Bt*self.z1
        self.w0 = (1-self.E)*self.z0-self.a*(self.e-self.estar)
        self.w1 = self.E*self.z1+self.a*(self.e-self.estar)
        self.a0, self.a1 = self.A/self.a, self.B*(1-x*y)/self.b
        self.eta = self.E/(self.s0*(1+x)*self.b)
        self.powers()
        self.costs()
        self.selector()
        self.links()
        self.order()
        self.anchor()
        self.bins()
        self.joint_scalars()

    @memo
    def top(self, j):
        return self.var('top', j) if j else Poly(self.s0)

    @memo
    def tail(self, j):
        """For j = 0 return y times the mass to avoid division by y."""
        return self.S((j,))-self.top(j) if j else Poly(self.s0*self.P)

    def powers(self):
        Cu, J, q, sep, z = self.Csharp, self.Jmax, self.q, self.sep, self.z
        low = -self.tau*Cu
        self.ge('top mean', q)
        self.ge('separation', q-sep)
        self.ge('separation', sep-z)
        for t in (q, sep, z):
            self.ge('top range', t+self.tau*q)
            self.ge('top range', self.Cp-t)
            self.ge('top range', (t-low)*(Cu-t))
        top, tail = self.top, self.tail
        for tag, power, l, u in [('top', top, low, Cu), ('other', lambda i: tail(i+2), -J, Cu)]:
            size = 4 if tag == 'top' else 3
            self.psd(tag, gram(range(size), lambda i, j: power(i+j)))
            self.psd(tag+' interval', gram(range(size-1), lambda i,j:
                     (u+l)*power(i+j+1)-power(i+j+2)-l*u*power(i+j)))
            self.psd(tag+' upper', gram(range(size-1), lambda i,j:
                     u*power(i+j)-power(i+j+1)))
            self.psd(tag+' lower', gram(range(size-1), lambda i,j:
                     power(i+j+1)-l*power(i+j)))
        def total(i):
            return self.y*tail(i) if i else tail(0)
        self.psd('other all', gram(range(4), lambda i, j: total(i+j)))
        self.psd('other interval all', gram(range(3), lambda i,j:
                 (Cu-J)*total(i+j+1)-total(i+j+2)+J*Cu*total(i+j)))
        self.psd('top interval refined', gram(range(3), lambda i,j:
                 (self.Cp+low)*top(i+j+1)-top(i+j+2)-low*self.Cp*top(i+j)))
        self.ge('top variance', self.Vm)
        self.ge('other variance', self.Va)
        self.ge('top quadratic', (self.Cp+sep)*q-self.Cp*sep-top(2)/self.s0)
        self.ge('top quadratic', (Cu+sep)*q-Cu*sep-top(2)/self.s0)
        self.ge('top variance', (Cu-q)*(q-low)-self.Vm/self.s0)
        self.psd('top indicator', [[self.v,self.S((3,)),top(2)],
                                   [self.S((3,)),self.S((4,)),top(3)],
                                   [top(2),top(3),top(2)]])

    def minimum_mass(self):
        return self.x/(2*(1+self.x))

    def operator_square(self):
        return 9*self.x*self.x/16

    def costs(self):
        q, sep, Cu = self.q, self.sep, self.Csharp
        z0, z1, t0, t1, p0, p1 = self.z0, self.z1, self.t0, self.t1, self.p0, self.p1
        x, y, T0, T1, D0, D1 = self.x, self.y, self.T0, self.T1, self.a0, self.a1
        for i in (z0, z1, t0, t1, p0, p1):
            self.ge('probability', i)
            self.ge('probability', 1-i)
        for p, t in [(p0, t0), (p1, t1)]:
            self.ge('at least one', p-t)
            self.ge('at most all', t-x*p)
        self.ge('weakest failure', p1-p0)
        low, high = self.split
        mass, W = self.mass, self.W
        self.ge('positive gap', mass-self.minimum_mass())
        self.ge('exterior range', (mass-low)*(high-mass))
        self.ge('top range', (q-sep)*(Cu-q))
        self.ge('largest loss', y*(self.s0*q-self.s0*self.Cp)+D0*self.w0+(1-y)*D1*self.w1)
        loss = D0*(2*self.w0-T0*t0)+D1*(2*self.w1-T1*t1)
        last = (D0*T0*p0+D1*T1*p1)/self.s0
        signs = [self.w0-T0*t0, self.w1-T1*t1, self.s0*(self.Cp-q)-loss,
                 z0-z1, t1-t0, mass-low, high-mass, z0-low, high/(1-self.Bt)-z0,
                 1-z0-p0, 1-z1-p1, Cu-q, self.Cp-sep-last, W-self.exterior]
        ea, eb = self.er
        vl, vh = self.vr
        for w in signs:
            self.ge('loss', w)
            for s in [self.e-ea, eb-self.e, self.v-vl, vh-self.v, Cu-q, q, mass-low, high-mass]:
                self.ge('loss product', w*s)

    def selector(self):
        x, B = self.x, self.Bt
        def bound(j):
            def chord(d, t, p):
                return ((d**j-x)*p+(1-d**j)*t)/(1-x)
            return ((1-B)*chord(self.Dt,self.t0,self.p0)
                    +B*chord(self.Ft,self.t1,self.p1))
        w = self.var('rmean')
        self.ge('selector', w)
        self.ge('selector', bound(1)-w)
        c = B-(1+x/2)*w
        self.ge('selector', c)
        lo = self.split[0]
        self.psd('selector', [[bound(2), w, c], [w, 1, 0],
                 [c, 0, self.operator_square()*((1-lo)/lo)]])
        if 'r' in self.options:
            t = self.mass
            self.psd('selector local', [[bound(2), w, t*c], [w, 1, 0],
                     [t*c, 0, self.operator_square()*t*(1-t)]])

    def order(self):
        q, z, sep, J, Cu = self.q, self.z, self.sep, self.Jmax, self.Csharp
        p, v, tau = self.s0, self.v, self.tau
        S3, tail = self.S((3,)), self.tail
        for u in (sep,z):
            for d, C in [(-tau*Cu, Cu), (self.graph.zero, Cu), (-tau*self.Cp, self.Cp)]:
                # The last term coefficient is (C-d)^2 - (N/m)d^2.
                w = C*C if not d else (1+tau)*C*C
                self.ge('cubic', 2*d*v+(C-d)**2*p*q+u*(v-p*w)-S3)
            self.ge('separation', (u+tau*q)*(q-u))
            for a in [v-self.vr[0], self.vr[1]-v]:
                for b in [u+tau*Cu, Cu-u]:
                    self.ge('separation', a*b)
        self.ge('ordered tail', z*tail(2)-tail(3))
        self.ge('ordered tail', self.link_upper*tail(2)-tail(3))
        d = -tau*q
        v2 = self.Va
        v3 = tail(3)-3*d*tail(2)+2*d*d*tail(1)
        v4 = tail(4)-4*d*tail(3)+6*d*d*tail(2)-3*d**3*tail(1)
        self.ge('central', v3+J*v2)
        self.ge('central', (z-d)*v2-v3)
        self.ge('central', (z-J-2*d)*v3+(z-d)*(J+d)*v2-v4)
        self.psd('central', [[v2, v3], [v3, v4]])

    def joint_scalars(self):
        q, z, sep, Cu = self.q, self.z, self.sep, self.Csharp
        one, e, v, p = Poly(1), self.e, self.v, self.s0
        T2, z0, z1, t = self.top(2), self.z0, self.z1, self.mass
        lo, hi = self.split
        ea, eb = self.er
        vl, vh = self.vr
        V = self.Va
        upper = (Cu+sep)*q-Cu*sep-T2/p
        self.psd('marked means', outer([one, v, q, T2, q*q, q*v, e, q*e, e*v, self.S((3,)),
                                        self.top(3), self.S((4,)), self.top(4), e*e, v*v, z0, z1]))
        self.psd('joint means', outer([one,e,v,q,T2,q*q,V,z,z0,z1,t,sep,self.top(3),self.S((3,))]))
        for w in [q, Cu-q, q+self.tau*q, z+self.tau*q, sep-z, self.sharp-z,
                  V, upper, T2/p-q*q, t-lo, hi-t, z0, z1, z0-z1, e-ea, eb-e, v-vl, vh-v]:
            self.psd('marked range', outer([one,q,v,z,z0,z1,e], w))
        for w in [vh-V, vh-V-p*(1+self.tau)*q*q, (Cu-q)*(q-sep), hi-t, t-lo, upper]:
            self.ge('marked variance', w*V)
        for w in [Cu-q,q]:
            self.ge('marked variance', w*self.Vm)
        for w in [(e-ea)*(eb-e), (v-vl)*(vh-v), 1-z0, T2, self.Vm, self.W, 1-self.W]:
            self.psd('marked products', outer([one,e,v,q,z0,z1], w))
