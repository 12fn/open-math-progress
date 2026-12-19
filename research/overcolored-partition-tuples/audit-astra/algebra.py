#!/usr/bin/env python3
"""Read the published proof table, check the CSV and use a truncated
differential equation in F25 to verify the polynomial claims in (8).
No project programs are invoked or imported."""
import csv
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[1]
GROUPS=(((5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5)),
        ((5,3,2),(4,5,5),(1,3,2),(4,1,9)))


def insist(ok,*why):
    if not ok:
        raise ValueError(why)


def read_table():
    md=(ROOT/'proof.md').read_text()
    table=[]
    for line in md.splitlines():
        if not re.match(r'^\|\d+\|',line):
            continue
        i,tri,*numbers,g=line.strip('|').replace('$','').split('|')
        insist(int(i)==len(table)+1,line)
        r,s,k=map(int,tri[1:-1].split(','))
        c,m,b,j,l,t,d=map(int,numbers)
        G=re.fullmatch(r'(\d+)(?:\+(\d+)Z)?',g)
        alpha,beta=map(int,G.groups('0'))
        group=(len(table)>=5)
        insist((r,s,k)==(GROUPS[0]+GROUPS[1])[len(table)],line)
        off,extra=(20,5) if group else (10,15)
        insist(c==(-1 if group else 1),line)
        insist( (m-25*j,b-25*l)==(-r*k,(s-r)*k) and
                min(m,b,j,l,t,d)>=0,line)
        insist([5*i for i in range(5) if (i**3-c*i)%5]==sorted([off,extra]),line)
        table.append((r,s,k,off,extra,c,m,b,j,l,t,d,alpha,beta))
    with (ROOT/'certificates/rows.csv').open() as fp:
        rows=csv.reader(fp)
        insist(next(rows)=='r s k offset reflected c m b j l t d alpha beta'.split(),'CSV names')
        insist(table==[tuple(map(int,row)) for row in rows] and len(table)==9,'CSV mismatch')
    params=md.split('in row order are')[1].split('$$')[0].split('```')[0]
    pairs=[(int(v),int(w)) for v,w in re.findall(r'\((\d+),(\d+)\)',params)]
    insist(len(pairs)==len(table),'v,w')
    for i,(row,(v,w)) in enumerate(zip(table,pairs),1):
        r,s,k,off,extra,c,m,b,j,l,t,d,alpha,beta=row
        insist((v*8,w*8)==(m+48-5*t,5*d-b),i,'exponent matching')
        insist(2*v+w+5*(beta!=0)<=12,i,'degree')
        yield i,row,v,w


# a+bu has code a+5*b, u^2=2. This is a field because 2 is not a square mod 5.
K=range(25)
add=[[(a%5+b%5)%5+5*((a//5+b//5)%5) for b in K] for a in K]
mul=[[(a%5*(b%5)+2*(a//5)*(b//5))%5+
      5*((a%5*(b//5)+a//5*(b%5))%5) for b in K] for a in K]
inv=[0]+[mul[x].index(1) for x in range(1,25)]


def kp(a,n):
    y=1
    for _ in range(n):
        y=mul[y][a]
    return y


class Jet:
    """Ordinary coefficients of F25[tau]/tau**5."""
    def __init__(self,x):
        self.a=[x,0,0,0,0] if isinstance(x,int) else x
    def __add__(self,y):
        if isinstance(y,int): y=Jet(y)
        return Jet([add[x][z] for x,z in zip(self.a,y.a)])
    def __mul__(self,y):
        if isinstance(y,int): y=Jet(y)
        out=[0]*5
        for i,x in enumerate(self.a):
            for j,z in enumerate(y.a[:5-i]):
                out[i+j]=add[out[i+j]][mul[x][z]]
        return Jet(out)
    def __pow__(self,n):
        if n==0: return Jet(1)
        h=self**(n//2)
        z=h*h
        if n%2: z=z*self
        return z
    def deriv(self,j):
        return mul[[1,1,2,1,4][j]][self.a[j]]  # j! in F5


def jet_at(x):
    # a and u are multiplicative changes from their initial values.
    # The initial a is 1, and z(tau)=x*u(tau)^8 is an independent variable.
    a,u=Jet(1),Jet(1)
    for j in range(1,5):
        z=u**8*x
        da=a**13*2*(z+4)*z*(z*3+1)
        du=a**12*2*u*(z+4)*(z**2+z*4+1)
        a.a[j]=mul[da.a[j-1]][inv[j]]
        u.a[j]=mul[du.a[j-1]][inv[j]]
    return a,u,u**8*x


def recover(values,deg):
    # Solve for coefficients by a Vandermonde system, then test every point.
    M=[[kp(x,k) for k in range(deg+1)]+[values[x]] for x in range(deg+1)]
    for i in range(deg+1):
        insist(M[i][i]!=0,i)
        M[i]=[mul[v][inv[M[i][i]]] for v in M[i]]
        for j in range(deg+1):
            if i!=j:
                f=mul[4][M[j][i]]
                M[j]=[add[v][mul[f][u]] for v,u in zip(M[j],M[i])]
    cs=[r[-1] for r in M]
    insist(max(cs)<5,'outside prime subfield')
    for x in K:
        acc=0
        for v in cs[::-1]:
            acc=add[mul[acc][x]][v]
        insist(acc==values[x],'interpolation',x)
    return ''.join(map(str,cs))


def main():
    solutions=[jet_at(x) for x in K]
    print('Table from proof.md, v,w as printed, CSV, tuples, shifts, degrees, residue sets')
    print('row tuple m b j l v w c p4(low first) g1 g3   evaluated equalities')
    for i,row,v,w in read_table():
        r,s,k,off,extra,c,m,b,j,l,t,d,alpha,beta=row
        f4,g1,g3=[],[],[]
        opposite=0
        for x,(a,u,z) in enumerate(solutions):
            P=add[add[1][mul[4][x]]][mul[x][x]]
            F=a**m*u**b
            G=a**t*u**d*(z*beta+alpha)
            f4.append(F.deriv(4))
            g1.append(G.deriv(1))
            g3.append(G.deriv(3))
            lhs=add[kp(P,6)][mul[4][f4[-1]]]
            rhs=mul[mul[kp(P,v)][kp(x,w)]][kp(G.a[0],5)]
            value=mul[mul[c%5][kp(P,3)]][g1[-1]]
            insist(lhs==rhs and g3[-1]==value,i,x,'(8)')
            opposite+=(g3[-1]!=mul[4][value])
        insist(opposite>0,i,'sign insensitive')
        print(i,(r,s,k),m,b,j,l,v,w,c,recover(f4,12),recover(g1,4),recover(g3,10),
              '25/25 each, wrong sign rejected at',opposite)
    print('PASS 18 polynomial identities')

if __name__=='__main__':
    main()
