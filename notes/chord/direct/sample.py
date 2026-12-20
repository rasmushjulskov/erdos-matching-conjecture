"""Literal rows, site probabilities and independent certificate block notation."""
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from literal import Literal, mean, Q


def dot(u,v):
    assert len(u)==len(v)
    return sum((a*b for a,b in zip(u,v)),Q(0))


def powers(z,n):
    return [z**j for j in range(n)]


def gram(vectors, weights):
    """Vectors are observations, each with a weight."""
    assert vectors and len(vectors)==len(weights)
    cols = list(zip(*vectors))
    return [[dot(a,[w*x for w,x in zip(weights,b)]) for a in cols] for b in cols]


def mask(A,indices):
    return [[A[i][j] for j in indices] for i in indices]


def tuples(d):
    return sorted(p for n in range(d+1) for p in combinations_with_replacement(range(1,d+1),n)
                  if sum(p)<=d)


def ratio(k,r,j):
    n = k*r-1
    return Q(comb(n-k+1,r-j),comb(n,r-j))


def weight(k,r):
    a,d = 1-ratio(k,r,1),ratio(k,r,0)
    return d/(a+d)


FEATURES = [('p',(1,)),('p',(2,)),('p',(3,)),('t',()),('h',()),
            ('h',(1,)),('h',(1,1)),('t',(1,)),('t',(2,)),('t',(3,)),
            ('h',(2,)),('t',(1,1))]


class Sample(Literal):
    def __init__(self,k,r,star):
        super().__init__(k,r,star)
        self.joint(FEATURES)
        n,m,t = self.n,k-1,r-1
        self.P = n-m
        self.mark = list(range(m))
        self.ordinary = list(range(m,n))
        self.x,self.y = Q(1,m),Q(1,r)
        self.b,self.B,self.beta = weight(k,r),weight(m,r),weight(m,t)
        self.a,self.A = 1-self.b,1-self.B
        self.u,self.mu = mean(self.U),mean(self.T)
        self.hbar,self.gbar = mean(self.h),mean(self.g)
        self.e = self.gbar-self.hbar
        self.v = self.s*dot(self.c,self.c)
        self.s0 = self.s*m
        self.tau = Q(m,self.P)
        self.q,self.sep,self.z = mean(self.c[:m]),self.c[m-1],self.c[m]
        self.Vm = self.s*sum((c-self.q)**2 for c in self.c[:m])
        self.Va = self.s*sum((c+self.tau*self.q)**2 for c in self.c[m:])
        assert self.Vm+self.Va+self.s0*(1+self.tau)*self.q**2 == self.v
        self.Dz,self.E = ratio(k,r,0),ratio(k,r,1)
        self.est = self.E-self.Dz
        ref = [0 if not cnt else (1-self.B/r if cnt==1 else 1) for cnt in self.countX]
        self.vst = self.s*sum((a/self.b)**2 for a in self.linear(ref))
        self.f = Q(n-1,n-r)
        self.J0 = self.f*(self.mu-(self.A+self.B/r)*self.hbar*n/(n-t))/self.b
        self.C0 = self.f*(1-self.mu)/self.b
        self.T0,self.T1 = self.a/self.b*self.E,mean([int(i==1) for i in self.countY])
        self.u0,self.u1,self.t0,self.t1,self.p0,self.p1 = (
            self.value((name,)) for name in ('z0','z1','t0','t1','p0','p1'))
        self.pi = (1-self.beta)*self.u0+self.beta*self.u1
        self.W = (1-self.E)*self.u0+self.E*self.u1
        self.w0,self.w1 = [
            scale*mean([(1-a)*int(c>=1) for a,c in zip(acc,counts)])
            for acc,counts,scale in self.layers()]
        assert self.w0+self.w1 == self.W
        self.D0,self.D1 = self.A/self.a,self.B/self.b*Q(n-r,n-t)
        self.coefs = (self.A/self.b,self.D1)
        self.Cp = self.c[0]+sum(c*self.absence(j,0) for j,c in enumerate(self.coefs))/self.s
        for i in range(n):
            gap = sum(c*self.absence(j,i) for j,c in enumerate(self.coefs))
            assert gap == self.s*(self.Cp-self.c[i])
        self.selector_mean = self.reassignment()

    def layers(self):
        return [(self.g,self.countX,self.a/self.b),(self.h,self.countY,Q(1))]

    @cache
    def absence(self,j,i,count=None):
        rows = (self.X,self.Y)[j]
        a,c,_ = self.layers()[j]
        return mean([(1-v)*int(i in row and (count is None or min(t,2)==count))
                     for v,t,row in zip(a,c,rows)])

    @cache
    def exterior_accept(self,j,i):
        acc,counts,_ = self.layers()[j]
        return mean([v for v,t,row in zip(acc,counts,(self.X,self.Y)[j])
                     if not t and i in row])

    def reassignment(self):
        """For each tail, integrate the selector given the same threshold for all marks."""
        answer = Q(0)
        for j,(acc,counts,_) in enumerate(self.layers()):
            tails = defaultdict(list)
            for u,record,hits in zip(acc,(self.X,self.Y)[j],counts):
                if hits==1:
                    tails[record[1:]].append(u)
            mass = Q(0)
            for vals in tails.values():
                assert len(vals)==self.m and vals==sorted(vals,reverse=True)
                for d in range(1,self.m+1):
                    prob = (vals[self.m-d-1] if d<self.m else 1)-vals[self.m-d]
                    mass += prob*self.avoid(j,self.m,d)
            answer += (1-self.beta if j==0 else self.beta)*mass/len(tails)
        return min(answer,self.beta/(1+self.x/2))

    def avoid(self,j,roles,d):
        pop = roles*(self.r-1)-1
        size = self.r-1-j
        return Q(comb(pop-(self.m-d),size),comb(pop,size))

    def unknown(self,sym):
        if sym==('rmean',):
            return self.selector_mean
        return self.value(sym)

    @cache
    def site(self,d,group=None):
        return self.s*sum(u**d for i,u in enumerate(self.c)
                          if group is None or (i<self.m)==group)


class Rows:
    def __init__(self,s,region,area):
        self.obs,self.name = s,region
        self.area = area
        self.eq,self.geq,self.psd = [],[],[]
        e,v = s.est,s.vst
        self.er,self.vr = {
            'low': ((e,e+Q(1,10)),(Q(1,16 if area=='corner' else 1000),Q(17,20)*v)),
            'high': ((e,e+Q(1,10)),(Q(11,10)*v,Q(9,4))),
            'middle': ((e+Q(1,10),e+Q(3,10)),(Q(1,1000),Q(9,4))),
            'far': ((e+Q(3,10),Q(61,100)),(Q(1,1000),Q(9,4))),
            'star': ((e,e+Q(1,10)),(Q(17,20)*v,Q(11,10)*v)),
        }.get(region,((e,e+Q(1,10)),(Q(17,20)*v,Q(11,10)*v)))
        self.interval = {'small':(Q(3,100),Q(7,50)),
                         'medium':(Q(7,50),Q(13,50)),
                         'large':(Q(13,50),Q(1))}.get(region)
        lo,hi = self.er
        h0,h1 = s.a*(1-lo),s.a*(1-hi)
        mu = s.A*(h1+hi)+s.B*h1
        self.Cu = s.f*(1-mu-s.B*(1-h0)*s.n/(s.n-s.r+1)/s.r)/s.b
        self.Ju = s.f*(mu-(s.A+s.B/s.r)*h1*s.n/(s.n-s.r+1))/s.b

    def equal(self,name,val):
        assert val==0
        self.eq.append((name,0,[val]))

    def ge(self,name,val):
        self.geq.append((name,1,[val]))

    def matrix(self,name,M):
        n = len(M)
        assert n and all(len(r)==n for r in M)
        assert M==[list(row) for row in zip(*M)]
        if n==1:
            self.ge(name,M[0][0])
        else:
            self.psd.append((name,n,[x for i,row in enumerate(M) for x in row[:i+1]]))

    def outer(self,name,vec,factor=1):
        self.matrix(name,[[a*b*factor for a in vec] for b in vec])

    def sums(self,name,features,entry):
        self.matrix(name,[[entry(a,b) for a in features] for b in features])

    def emitted(self):
        return self.eq+self.geq+self.psd

