"""Independent checks of finite tables, coverage, graph labellings and rejection.
Run with python3 test.py. Add --wide for additional generated examples.
"""
from pathlib import Path
import argparse
import json
from check import check

LAB=Path(__file__).with_name('lab')

def require(b,msg):
    if not b: raise ValueError(msg)

def reject(fn):
    try:fn()
    except ValueError:return
    raise RuntimeError("bad input accepted")

def records(name):
    return [json.loads(l) for l in (LAB/(name+'.jsonl')).read_text().splitlines()]

def perm(v,n):
    require(all(type(x) is int for x in v) and sorted(v)==list(range(n)),'permutation')

def triple(table,w,local):
    require(len(table)==w and all(len(row)==3 for row in table),'template size')
    for k in range(3):
        if local:
            for j in range(3):
                perm([row[j][k] for row in table],w)
        else:
            perm([z[k] for row in table for z in row],3*w)
    for row in table:
        require(all(abs(x+y-2*z)==3 for x,y,z in row),'template differences')
        require(sum(x+y for x,y,z in row)==3*((w if local else 3*w)-1),'template sum')
        require(sum(y-z for x,y,z in row)==0,'template equality')

def four_tables():
    import ranks
    for w,rows in ((4,ranks.four(0,0,0)),(8,ranks.base8()),(16,ranks.base16())):
        arr=list(rows)
        triple(arr,w,True)
        arr[0][0]=arr[1][0]
        reject(lambda:triple(arr,w,True))
    gen=ranks.split(8)
    triple([next(gen) for _ in range(8)],8,False)
    for n in range(3,502,2):
        x=[];y=[];s=[]
        for i,j,k in ranks.runs(n):
            require(k>=0,'run')
            x.extend(range(i,i+k));y.extend(range(j,j+k))
            s.extend(range(j-i-k+1,j-i+k,2))
        perm(x,2*n);perm(y,2*n)
        require(sorted(s)==list(range(-n-1,-1))+list(range(2,n+2)),'displacements')
    for m,start,lo in [(4,1,3),(7,3,7)]:
        sums={0}
        for j in range(start,2*m,2):sums|={t+j for t in sums}
        require(set(range(lo,max(sums)-lo+1))<=sums,'base subset sums')

def verify_group(row):
    h,y,r,L=row
    perm(L,2*h*r)
    for i in range(2*r):
        require(sum(2*x+1-len(L) for x in L[i*h:i*h+h])==y*(-1)**i,'group sum')

def verify_tuning(row):
    n,d,A=row;N=2*n
    require(len(A)==5,'five lists')
    perm(A[0]+[2*N-1-x for x in A[0]],2*N)
    for p in A[1:]:perm(p,N)
    for j in range(N):
        require(2*sum(p[j] for p in A)==6*N-d-5,'five sum')
    available=set(A[0])
    count=0
    while available:
        low=min(available);available.remove(low)
        if low+1 in available:
            count+=1;available.remove(low+1)
    return count

def needs():
    # Generate all link requests from the group sums. No calls to low or even.
    groups=set();tunes={}
    for b in range(9,30,2):
        for m in range(2,4*b,2):
            if 3*m+4<4*b:continue
            require(m>=12,'range')
            for r in (1,2):
                n=r*b;d=abs(m+1-2*b)
                if (n%2 and n<d) or (not n%2 and n<2*d):
                    tunes[n,d]=max(r,tunes.get((n,d),0))
            out=b+m
            requests=[(b,out)]
            used=0
            for j in range(1,m-5):
                # incoming doubled sum out, with total 2 at the column
                first=2-out
                marks=0
                if j%2==0:
                    total=2*((j//2*(b+5)+(m-6)//2)//(m-6))
                    marks=total-used;used=total
                require(marks in (0,2,4,6),'mark count')
                requests.append((b-marks,abs(first+marks)))
                out=-first-2*marks
            require(used==b+5 and out+b+m==2,'last column')
            for h,y in requests:
                require(h>=3 and y%2 and 1<=y<=h*h,'target bound')
                t=(y-1)//2
                if h==3:require(y==1,'triple')
                if h==5:require(y<=17,'five')
                if h>=7:require(t<=56*(h-5),'large r')
                for r in range(2,57):
                    if not t:continue
                    if h==5:
                        # The formula uses only floor(r/t) summands.
                        ok=r<=(r//t)*(t+1)
                    else:ok=r*(h-3)-t>=2*r
                    if not ok:groups.add((h,y,r))
    return groups,tunes

def tables():
    G,T=needs()
    g=records('groups');t=records('tunes')
    require({tuple(row[:3]) for row in g}==G and len(g)==len(G),'group coverage')
    require({tuple(row[:2]) for row in t}==set(T) and len(t)==len(T),'tuning coverage')
    for row in g:verify_group(row)
    for row in t:
        require(verify_tuning(row)>=T[row[0],row[1]],'adjacent exchanges')
    g[0][-1][0],g[0][-1][-1]=g[0][-1][-1],g[0][-1][0]
    reject(lambda:verify_group(g[0]))
    t[0][-1][2].reverse()
    reject(lambda:verify_tuning(t[0]))
    print('Verified',len(g),'group arrays and',len(t),'five-column arrays, with coverage.')

def expected(a,b,m):
    if m<=b or 4*b-3*m>=5 or m>=4*b or (a==2 and m==4*b-1):return 4
    if m%2:
        d=m-b
        while d%2==0:
            if a%2:return 4
            d//=2;a//=2
    return 3

def certificates():
    cases={(a,b,m) for b in [3,5,7] for a in [2,4,6,8]
           for m in range(2,4*b) if expected(a,b,m)==3}
    data=records('grid')
    require({tuple(z[:3]) for z in data}==cases and len(data)==len(cases),'grid')
    for a,b,m,rows in data:check(a,b,m,rows,3)
    extra=records("extra")
    idx={tuple(row[:3]) for row in extra}
    require(len(idx)==len(extra) and idx.isdisjoint(cases),'extra indices')
    top=records("top")
    more=records("more")
    require((len(data),len(extra),len(top),len(more))==(142,106,34,42),'record counts')
    require({tuple(z[:3]) for z in more}=={(a,b,4*b-1) for a in range(4,33,2)
            for b in range(17,24,2) if expected(a,b,4*b-1)==3},'new boundary range')
    b25=records("twentyfive")
    require({tuple(z[:3]) for z in b25}=={(a,25,99) for a in range(4,33,2)},'b=25 boundary')
    more3=records("three")
    require([z[:3] for z in more3]==[[a,3,11] for a in range(48,129,16)],'b=3 extra grid')
    for a,b,m,rows in more3:check(a,b,m,rows,3)
    extra+=top+more+b25
    direct={tuple(z[:3]) for z in extra+data}
    require(len(direct)==len(data)+len(extra),"duplicates")
    for a,b,m,rows in extra:check(a,b,m,rows,3)
    rules={tuple(z[:4]) for z in records("slab")}
    rules.update((b,m,A,e) for b,m,A,L,e,G,R in records("mixed"))
    enlarged={(a,b,m) for a in range(2,33,2) for b in range(3,26,2)
              for m in range(2,4*b) if expected(a,b,m)==3}
    require(direct<=enlarged,'witness range')
    from collections import Counter
    require(Counter("even" if m%2==0 else "top" if m==4*b-1 else "odd"
                    for a,b,m in enlarged)=={"even":3648,"top":123,"odd":2357},"grid counts")
    require(len(direct)==339,"number of direct certificates")
    boundary={(b,A,e) for b,m,A,e in rules if m==4*b-1}
    both={7:[16,20,24],11:[32],13:[16],15:[8],17:[6,8],19:[8],21:[6],23:[8]}
    partial={5:[8],7:[12],9:[12,20],13:[8],15:[4],17:[4],21:[8],23:[4],25:[6,8,12]}
    listed={(b,A,e) for b,orders in both.items() for A in orders for e in (0,1)}
    listed.update((b,A,0) for b,orders in partial.items() for A in orders)
    require(boundary==listed,"upper boundary table")
    for a,b,m in enlarged-direct:
        if m%2==0:continue
        require(any((b,m)==(B,M) and a%A==0 and (a//A)%2!=e
                    for B,M,A,e in rules),'uncovered triple')
    print("Checked coverage of",len(enlarged),"candidate triples for a <= 32 and b <= 25.")
    a,b,m,rows=data[0]
    reject(lambda:check(a,b,m,rows,4))
    reject(lambda:check(a,b,m,rows[:-1],3))
    rows[0][0],rows[1][0]=rows[1][0],rows[0][0]
    reject(lambda:check(a,b,m,rows,3))
    rows[1][0]=rows[0][0]
    reject(lambda:check(a,b,m,rows,3))
    # This valid bijection has equal sums at the two ends of the first edge.
    reject(lambda:check(1,1,2,[[3,1,2,5,4]],2))
    print('Verified',len(data)+len(extra)+len(more3),'direct witnesses and mutation rejection.')

def three_types():
    from regular import repeat
    (record,)=records("regular")
    a,b,m,rows=record
    require((a,b,m)==(4,3,5),'regular graph')
    for h in (1,3,5,11):
        out=rows if h==1 else list(repeat(b,rows,h))
        colors=check(a*h,b,m,out,3)
        require(colors==[h*(x-3)+3 for x in (394,396,406)],'regular colors')
        pattern=[sum(sum(row[1:3]) for row in out[i:i+b]) for i in range(0,a*h*b,b)]
        require(pattern==[h*(x-3)+3 for x in (406,406,396,394) for _ in range(h)],'type pattern')
    print('Verified all three types at (4,3,5) and three odd enlargements.')

def generated(wide):
    from four import four
    from even import three
    count=0
    for a in range(2,81 if wide else 35,2):
        for b in range(3,14 if wide else 10,2):
            for m in range(2,11 if wide else 7):
                check(a,b,m,four(a,b,m),4)
                count+=1
    print('Verified',count,'four-colour examples.',flush=True)
    count=0
    for b in range(9,40,2):
        for a in ((2,4,6,8,10,24) if b<31 else (2,4,6,8,10)):
            if not wide and a not in (2,4,8):continue
            for m in sorted({2*((4*b+1)//6),2*b-2,2*b,4*b-2,4*b-4,2*b+8}):
                check(a,b,m,three(a,b,m),3)
                count+=1
    print('Verified',count,'even-m three-colour examples.')
    if wide:
        count=0
        for a in (2,4,6):
            for b in range(9,32,2):
                for m in range(2,4*b,2):
                    if 3*m+4>=4*b:
                        check(a,b,m,three(a,b,m),3)
                        count+=1
        require(count==972,'additional even examples')
        print('Verified',count,'cases in complete even-m sweep for a=2,4,6 and 9<=b<=31.')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--wide',action='store_true')
    args=p.parse_args()
    import liftcheck,constantcheck
    constantcheck.run()
    four_tables();tables();certificates();three_types()
    liftcheck.certificates(records,verify_group)
    import oddcheck
    import boundcheck
    boundcheck.run(records)
    if args.wide:
        import relaxcheck
        relaxcheck.run()
    oddcheck.run(records,args.wide)
    import mixedcheck
    mixedcheck.run(records,args.wide)
    import variablecheck
    variablecheck.run(records,args.wide)
    indexed={tuple(z[:4]) for z in records("slab")}
    indexed.update((b,m,A,e) for b,m,A,L,e,G,R in records("mixed"))
    for b,m in ((9,11),(15,19),(21,27)):
        labels=sorted(list(range(-(b//2),b//2+1))*(2*m+1))
        require(sum(labels[-b*(m+1):])<b*b*(2*b-m-1)//2,"centred obstruction")
    pairs=0
    for b in range(3,26,2):
        for m in range(b+2,4*b-2,2):
            if 3*m+4>=4*b:
                D=(m-b)&-(m-b)
                for e in (0,1):require((b,m,D,e) in indexed,"odd interior coverage")
                pairs+=1
    require(pairs==219 and len(records("slab"))==432,"pair counts")
    print("Verified coverage for",pairs,"odd interior pairs, b <= 25.")
    liftcheck.run(args.wide);generated(args.wide)
    from label import result,witness
    for a in range(2,33,2):
        for b in range(3,26,2):
            for m in range(2,4*b+2):
                require(result(a,b,m)[0]==expected(a,b,m),'classifier disagreement')
    for a,b,m in [(2,3,7),(6,3,8),(8,5,6),(2,31,40),(8,3,11),(32,3,11),
                  (16,5,13),(8,15,59),(40,9,35),(12,15,19),(40,3,11),(48,3,11),(128,3,11),(144,3,11),(2,25,35),(32,25,99),(8,21,27),(32,23,91)]:
        k,rows=witness(a,b,m,True if result(a,b,m)[0] is None else False)
        check(a,b,m,rows,k)
    for a in range(2,129,2):
        require(result(a,3,11)[0]==expected(a,3,11),'b=3 classification')
    require(result(144,3,11)[0] is None and result(2,27,37)[0] is None,'open examples')
    for a,b,m in [(6,901,3603),(8,901,3603),(4,2901,11603),(2,901,1203)]:
        require(result(a,b,m)==(3,'large'),'large dispatch')
    require(result(4,901,3603)[0] is None,'four-copy gap')
    print('Checked grid classification and sample witness dispatch.')
