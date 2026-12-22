import json,re,sys
from own_moves import *
D=json.load(open('own_rows.json'))
T=open('../../proof.md').read()
rot=lambda w,s:w[-s%len(w):]+w[:-s%len(w)] if s else w
def word_E(w):
    E={}
    pt=lambda q:(q//4,q%4)
    for a,b in zip(w,w[1:]+w[:1]):
        x,y=pt(a),pt(b^2); assert x not in E and y not in E; E[x]=y;E[y]=x
    return E
lines=T.splitlines()
i=next(j for j,l in enumerate(lines) if l.startswith('    2 17 6'))
W0={'12n_370':list(map(int,lines[i].split())),'12n_488':list(map(int,lines[i+1].split()))}
hdr=next(j for j,l in enumerate(lines) if '12n_370   ' in l and '12n_488' in l)
moves={'12n_370':[],'12n_488':[]}
for l in lines[hdr+1:hdr+8]:
    a,b=l[:28].strip(),l[28:].strip()
    if a: moves['12n_370'].append(a)
    if b: moves['12n_488'].append(b)
fin=re.findall(r'^    (\(.*\))$',T,re.M)
pds=[tuple(map(int,x.split())) for x in re.findall(r'\(([\d ]+)\)',' '.join(fin))]
final={'12n_370':pds[:13],'12n_488':pds[13:26]}
for k in moves:
    pd=[tuple(r) for r in json.loads(D[k]['pd_notation'])]
    E=glue(pd);faces(E,12);ori(pd)
    w=W0[k];cur=word_E(w)
    assert oneform(cur) in allforms(E),'start'
    print(k,'start = KnotInfo PD; faces',len(faces(E,12)),'states A,B',circles(pd,'A'),circles(pd,'B'))
    for mv in moves[k]:
        q=mv.replace('I','').split()
        if mv[0]=='I':
            z=w.copy();i=int(q[0]);z[i:i]=[49,50]
        else:
            *f,a,b,c,s=map(int,q);z=w.copy()
            for i in (a,b,c):
                j=(i+1)%len(z);z[i],z[j]=z[j],z[i]
            z=rot(z,s)
        nxt=word_E(z)
        t=is_move(cur,nxt);print('  ',mv,'->',t);assert t
        w,cur=z,nxt
    g=glue(final[k]);ori(final[k])
    assert oneform(cur) in allforms(g),'final'
    p=final[k];n=len(p)
    print('   endpoint matches proof.md PD; n',n,'faces',len(faces(g,n)),'states',circles(p,'A'),circles(p,'B'),
      'alternating',alternating(p),'dealternators (1-based)',[i+1 for i in range(n) if alternating(p,(i,))])
    q=p[:12]+[p[12]]
    # after the switch: states
    a,b,c,d=p[12]; sw=(b,c,d,a) if (d-b)%(2*n)==1 else (d,a,b,c)
    print('   switched diagram states',circles(p[:12]+[sw],'A')+circles(p[:12]+[sw],'B'),'= n+2',n+2)
    json.dump(p,open(k+'.end.json','w'))
