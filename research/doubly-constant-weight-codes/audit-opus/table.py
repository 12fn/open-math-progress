import re
t=open('paper.txt').read()
def chk(w,k,a):
    lab=lambda j:j//4 if j<4*a else a+(j-4*a)//2
    s=2*k+2*a; bad=[];seen=set();cr=set()
    for x,y,i,j in w:
        if max(x,y)>=2*k or max(i,j)>=s: bad.append(('range',(x,y,i,j)));continue
        if x//2==y//2 or lab(i)==lab(j): bad.append(('same group',(x,y,i,j)))
        for p in [('V',min(x,y),max(x,y)),('S',min(i,j),max(i,j))]+[('X',u,z) for u in(x,y) for z in(i,j)]:
            if p in seen: bad.append(('repeat',p))
            seen.add(p)
    want={('X',u,z) for u in range(2*k) for z in range(s) if u//2!=lab(z)}
    miss=want-seen
    return len(w),(k+a)*(k-1),len(bad),bad[:4],len(miss)
for lem,k in [(8,5),(9,6),(10,7),(11,8),(12,9)]:
    i=t.index(f'Lemma 8.{lem}:'); m=re.search(rf'Lemma 8\.{lem+1}:|\Z|\n[C-Z]\. ',t[i+10:]); sec=t[i:i+10+m.start()]
    print(sec[:75].replace('\n',' '))
    parts=re.split(r'\n\s*a = (\d+):',sec)
    for a,body in zip(parts[1::2],parts[2::2]):
        w=[tuple(map(int,z)) for z in re.findall(r'\((\d+), (\d+); (\d+), (\d+)\)',body)]
        r=chk(w,k,int(a)); print(' k',k,'a',a,'words/need',r[0],r[1],'violations',r[2],r[3],'missing cross',r[4])
        if k==9 and a=='8':
            for b in range(10): 
                r=chk(w,k,b); 
                if r[2]==0: print('    as printed list is VALID for a =',b,r)
            r7=chk(w,k,7); print('    tested as a=7:',r7)
            w8=w
        if k==9 and a=='7': w7=w
print('a=7 and a=8 lists identical?',set(w7)==set(w8),'max S index in a=8 list',max(max(x[2:]) for x in w8))
