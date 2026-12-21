"""Symbolic reassembly of the high-variance inequality from the original rows."""
from compare import parameters, read
from formal import atom, P, Q
from regular import report
from pencil import pencil

def entries(data):
    x,y,b,B,diff = (parameters()[name] for name in ('x','y','b','B','change'))
    e,v = atom('e'),atom('v')
    z = (e-data.endpoints[0])/(1-data.endpoints[0])
    (beta,gamma,gap),(M,W,D,V),slack = pencil(parameters(),z)
    A = 1-B
    u = -diff*(1-e)/b
    out = {}
    def add(key,weights,H):
        blocks = [(i,j,n) for i,(tag,j,n) in enumerate(data.layout) if tag==key]
        assert len(blocks)==1, key
        i,j,n = blocks[0]
        rows = {}
        for a,p in enumerate(H):
            for d,q in enumerate(H):
                for f,alpha in p.items():
                    for g,s in q.items():
                        assert max(f,g)<n or f==g==0
                        h = j+max(f,g)*(max(f,g)+1)//2+min(f,g)
                        rows[h] = rows.get(h,P(0))+alpha*s*weights[a][d]
        out[i] = {k:v for k,v in rows.items() if v}
    def scalar(key,weight):
        add(key, [[weight]], [{0:1}])
    T = [{0:A/b,1:B/b},{0:1,1:-1}]
    add('base lower',M,T)
    add('base square',[row[1:]for row in W[1:]],T)
    Q0=[{1:1},{7:1,0:-u},{7:b/A,8:-1/A,0:-b*u/A}]
    add('state w',W,Q0)
    add('state v',V,[*Q0,{0:1}])
    add('state d',D,[*Q0,{0:1}])
    scalar('residual v',beta)
    scalar('smaller rank v',gamma)
    scalar('boundary True',(1-x-x*y)/(1-x*y))
    assert data.layout[0]==('insertion',0,0)
    out[0]={0:x/(1-x*y)}
    expected=-slack-gap*(v-data.endpoints[2])
    return out,expected

def calc(data,weights):
    return sum((p*data.entries[i] for item in weights.values() for i,p in item.items()),P())

def main():
    for area in ('four','grid','x','y','corner'):
        data=read('high',area,ordered=True)
        weights,expected=entries(data)
        got=calc(data,weights)
        assert expected==got,repr((got-expected).data.keys())
        indexes=set().union(*(set(d)for d in weights.values()))
        cols=set(u for i in indexes for u in data.entries[i].data)
        J=[j for j,col in enumerate(data.cols) if col in cols]
        assert (len(weights),len(indexes),len(J))==(9,40,27)
        assert sorted(got.data)==[(),(('e',),),(('e',),('e',)),(('e',),('e',),('e',)),
                                  (('e',),('v',)),(('v',),)]
        observed = tuple(sorted(indexes)),tuple(J),tuple(data.caps[j] for j in J)
        if area in ('four','grid','corner'):
            print(area,'blocks',','.join(map(str,sorted(weights))))
            print(len(indexes),'rows',','.join(map(str,sorted(indexes))))
            print(len(J),'columns',','.join(map(str,J)))
            print('caps',','.join(str(i) for i in observed[2]))
        if area=='grid':
            first=observed
        if area in ('x','y'):
            assert observed==first
        if area=='corner':
            assert observed[:2]==first[:2]
        # All rows matter, even ones that only appear off the diagonal.
        for item in weights.values():
            for i,p in item.items():
                assert (got - p*data.entries[i])!=expected
                assert (got + p*Q(1,2**199)*atom('e'))!=expected
        print('PASS',area,'identity in 1,e,e^2,e^3,v,ev and 80 tamper tests')
    report()
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    main()
