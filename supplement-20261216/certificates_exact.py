#!/usr/bin/env python3
"""Independent arithmetic for the two conditional-moment separation families."""
from fractions import Fraction as F
from functools import reduce
from math import prod
from operator import mul

def ratios(n, elems):
    A=set(elems); m=len(A)
    masks=[{x for x in range(n) if (x+s)%n in A} for s in range(n)]
    E3=0; new=F(0); adjacent=0; previous_adj=F(0); pairs=[]
    for s in range(n):
        I=A&masks[s]; a=len(I)
        if not a: continue
        footprints=[I&mask for mask in masks]
        c=[len(u) for u in footprints]
        C=[[c[y]*len(footprints[y]&masks[v]) for v in range(n)] for y in range(n)]
        d3=sum(u**3 for u in c)
        E3+=a**3
        new+=F(d3**3,a**4)
        h=[sum(C[y][v] for y in Aminusx for v in Aminusx)
          for x in range(n) for Aminusx in [{(u-x)%n for u in A}]]
        adjacent+=sum(t*t for t in h)
        previous_adj+=F(sum(h[x] for x in I)**2,m*a)
        pairs.append((a,d3))
    return (F(n**6,m**22)*E3**4,F(n**6,m**15)*new,F(n**6,m**16)*adjacent,
            F(n**6,m**15)*previous_adj,F(m,n),pairs)

def prod_ratios(blocks):
    return [prod(ratios(n,A)[i]**k for n,A,k in blocks) for i in range(5)]

if __name__=='__main__':
    C=(12,[0,1,2,3,4,6,8,10]); B=(4,[0,1,2])
    R=prod_ratios([(*C,5),(*B,1)])
    assert R[0]<1<R[1] and R[-1]==F(8,81)<F(10,77)
    print('nonadjacent separation: old, new, strong-adj, earlier-adj, density',*[float(x) for x in R])
    D=[(16,[1,2,3,5,8,9,14],2),(17,[2,4,7,11,13,14,15,16],4),(18,[0,3,4,5,6,9,11,12,15],3)]
    Q=prod_ratios(D)
    assert max(Q[0],Q[1])<1<Q[2] and Q[-1]==F(98,83521)<F(10,77)
    for n,A,k in D: print('adjacent base',n,ratios(n,A)[:5])
    print('adjacent separation: old, new, strong-adj, earlier-adj, density',*[float(x) for x in Q])
