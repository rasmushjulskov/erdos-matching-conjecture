"""Per-site versions of the selector chords and the label budgets."""
from sample import Q, mean, gram


class Site:
    def links(self):
        s = self.obs
        ordinary = s.ordinary
        base = [s.avoid(j,s.k,0) for j in (0,1)]
        phi = base[1]
        multipliers = [(1-phi)/base[0],Q(1)]
        def quotient(sharper,i=None):
            ans = Q(0)
            for j,(end,T,V) in enumerate([(base[0],s.t0,s.p0),(base[1],s.t1,s.p1)]):
                o = 1-Q(s.r-1-j,s.P)
                if i is None:
                    t = T/o
                else:
                    accepts,counts,_ = s.layers()[j]
                    t = mean([1-z for z,c,row in zip(accepts,counts,(s.X,s.Y)[j])
                              if c==1 and i not in row])
                if sharper:
                    p = (V-1+o)/o
                    # Linear interpolation of the exact probability at 1 and m,
                    # leaving the zero-count contribution unchanged.
                    at_m = (s.m*t-p)/(s.m-1)
                    increment = (p-at_m)*(s.avoid(j,s.k,1)-end)+at_m*(1-end)
                else:
                    increment = t*(1-end)
                ans += multipliers[j]*increment
            return ans

        def upper(sharp):
            mass = s.E/(s.s*s.b*s.k)
            return s.Cp-mass*(1-s.B*Q(1,s.m*s.r)-s.a*quotient(sharp)/(1-phi))
        self.upper,self.sharp = upper(False),upper(True)
        self.ge('link point',self.sharp-s.z)
        self.ge('link point',self.upper-s.z)

        def omitted(i):
            return sum(c*s.absence(j,i,2) for j,c in enumerate(s.coefs))
        def budget(key,weights):
            self.ge(key,sum(weights)/s.r)
            self.matrix(key,gram([[s.y,s.c[i],s.c[i]**2] for i in ordinary],weights))
        budget('exterior budget',[omitted(i) for i in ordinary])
        for name,flag in [('link cost',False),('link sharp',True)]:
            weights = []
            for i in ordinary:
                gain = (1-phi)*s.exterior_accept(0,i)+phi*s.exterior_accept(1,i)
                weights.append(s.s*(quotient(flag,i)-gain))
            budget(name,weights)
        for tag,test in [('mark budget',lambda c:1),('mark budget cap',lambda c:self.Cu-c),
                         ('mark budget floor',lambda c:c-s.sep)]:
            self.matrix(tag,gram([[1,s.c[i]] for i in s.mark],
                                 [omitted(i)*test(s.c[i]) for i in s.mark]))

        tail = s.c[s.m:]
        for j,(acc,counts,_) in enumerate(s.layers()):
            sets = (s.X,s.Y)[j]
            for a in (0,1):
                ids = [i for i,c in enumerate(counts) if c==a]
                def covariance(h):
                    center = mean([c**h for c in tail])
                    return mean([acc[i]*sum(s.c[u]**h-center for u in sets[i] if u>=s.m)
                                 for i in ids])
                d,g = covariance(1),covariance(2)
                self.ge('ordered link',d)
                self.ge('ordered link',(s.z+mean(tail))*d-g)
                self.ge('ordered link',g+(self.Ju-mean(tail))*d)
            self.ge('ordered mark',mean([(1-v)*(s.q-s.c[row[0]])
                    for row,c,v in zip(sets,counts,acc) if c==1]))

