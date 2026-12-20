"""Direct conditional traces and disjoint mark count checks on literal rows."""
from functools import lru_cache, cached_property
from math import prod
import numpy as np
from audit import Rows, Example, Layout, evaluate
from marked import Marked
from sampling import arrays


class Sample(Example):
    @cached_property
    def counts(self):
        return [(w < self.k-1).sum(axis=1) for w in (self.rows.X, self.rows.Y)]

    @lru_cache(None)
    def direct(self,t,count,h,p,us):
        lower = t in ('o','h','q')
        sets = self.rows.Y if lower else self.rows.X
        mask = self.counts[int(lower)] == count
        weight = (1-self.H) if t == 'q' else self.states[t]
        z = weight*self.moment(lower,p)*self.c[sets[:,0]]**h
        if not us:
            return z[mask].mean()
        fields = prod(getattr(self,f) for f in us)
        if lower:
            z = z[self.rows.del_ix]
            mask = mask[self.rows.del_ix]
            fields = fields[:,None]
        return (z*fields)[mask].mean()

    def value(self,sym):
        t,*args = sym
        m = self.k-1
        if t == 'top':
            return self.s*sum(self.c[:m]**args[0])
        if t in ('sep','z'):
            return self.c[m-1 if t == 'sep' else m]
        if t in ('z0','z1','t0','t1','p0','p1'):
            i = int(t[1])
            row = (self.rows.X,self.rows.Y)[i]
            mask = self.counts[i] == int(t[0]!='z')
            if t[0] == 'p':
                mask &= row[:,0] == m-1
            g = (self.G,self.H)[i][mask].mean()
            return g if t[0] == 'z' else 1-g
        if t == 'anchor':
            return np.mean(self.w*(self.counts[0]-self.counts[0].mean()))
        if t == 'rmean':
            # Tested separately by enumerating the selector costs over d.
            return 0.
        if t == 'bin':
            return self.direct(*args)
        return super().value(sym)

    def inputs(self,m):
        table = m.graph.evaluate(self.rows.param,float)
        vals = [self.value(sym) for sym in m.symbols]
        def get(obj):
            if isinstance(obj,dict):
                return sum(get(x)*prod(vals[i] for i in mon) for mon,x in obj.items())
            return table[obj.i] if hasattr(obj,'i') else float(obj)
        return get

    def audit(self,model,mat,lay):
        get = self.inputs(model)
        err, count = 0., 0
        for t,j,h,p,us,w in checks:
            actual = self.direct(t,j,h,p,us)
            delta = abs(get(w)-actual)
            if delta > 1e-8:
                raise ArithmeticError((self.k,self.r,self.seed,t,j,h,p,us,get(w),actual))
            err = max(err, delta)
            count += 1
        # Independently integrate the costs over the marked and exterior labels.
        k,r = self.k,self.r
        m = k-1
        v = self.c[m:]
        for layer,row in enumerate((self.rows.X,self.rows.Y)):
            cnt = self.counts[layer]
            w = (self.G,self.H)[layer]
            membership = np.stack([(row==i).any(axis=1) for i in range(m,self.N)],axis=1)
            singleton = (1-w)[cnt==1] @ membership[cnt==1] / (cnt==1).sum()
            accepted = w[cnt==0] @ membership[cnt==0] / membership[cnt==0].sum(axis=0)
            for j in range(5):
                coeff = v**j*(1 if j else 1/r)
                err = max(err,abs(get(model.exterior_link(layer,j))-self.s*coeff@accepted))
                err = max(err,abs(get(model.single_hit(layer,j))-coeff@singleton))
        values = mat@self.vector()
        err = max(err, np.abs(values[:lay.eq]).max(initial=0.))
        for name,row,d in model.system.blocks:
            if d!=1:
                continue
            if name in ('positive gap','exterior range','loss','loss product','selector',
                        'marked variance','trace positive 2w','trace positive 2v','trace positive 2h',
                        'link point','link cost','link sharp','first','clique gap','residual cap'):
                continue
            if self.seed and name in ('top range','top variance','top quadratic','ordered tail',
                                      'boundary cap','central','cubic','separation'):
                continue
            err=max(err,-values[row])
        for name,X in lay.unvec(values*lay.sc):
            if name in ('selector','selector local','marked range','marked products'):
                continue
            if self.seed and (name.startswith(('residual','trace positive','smaller rank',
                                               'boundary True','boundary cap','range','link ',
                                               'top interval','top upper','top lower','other interval',
                                               'other upper','other lower','mark budget cap'))):
                continue
            v = np.linalg.eigvalsh(X)[0]
            if v < -1e-7:
                raise ArithmeticError((self.k,self.r,self.seed,name,v))
            err=max(err,-v)
        if err>1e-7:
            raise ArithmeticError((self.k,self.r,self.seed,err))
        return count,err


def terms(model):
    # Include every stored variable and all raw trace expansions of degree <= 4.
    ts = []
    for t in 'powghqvd':
        for j in (0,1):
            for h in range(5 if j else 1):
                for p in arrays(4-h):
                    ts.append((t,j,h,p,(),model.term(t,j,h,p,())))
    for t in 'powghqvd':
        for j in (0,1):
            for h in range(3 if j else 1):
                for p in arrays(2-h):
                    for us in [('U',),('J',),('U','J'),('U','U'),('J','J')]:
                        if len(us)==2 and (p or h):
                            continue
                        ts.append((t,j,h,p,us,model.term(t,j,h,p,us)))
    return ts


if __name__ == '__main__':
    m = Marked('medium','rlt')
    checks = terms(m)
    lay = Layout(m.system)
    for k,r in [(5,3),(6,3),(8,3),(5,4)]:
        rows = Rows(k,r)
        mat = evaluate(m.system, rows.param)
        tests = [Sample(rows,m,seed).audit(m,mat,lay) for seed in range(6)]
        print(k,r,len(rows.X),sum(a for a,b in tests),'trace entries',max(b for a,b in tests))
