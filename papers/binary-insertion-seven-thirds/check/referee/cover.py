# Do the graphs really contain every legal word? Needs numpy (through upper_ref) and the file words26.txt from small.cpp.
# every legal small word with its legal edits must give an accepted path of credit >= count
from upper_ref import *
from collections import defaultdict
for mode,thr in (('I',F(397,170)),('S',F(1541,660))):
    sm,lo=load(mode,thr,True); g=Graph(mode,sm,lo); n=0; tight=defaultdict(int); real=defaultdict(int)
    for l in open('words26.txt'):
        q=l.rstrip('\n').split(' '); w=q[0]; ed=[tuple(map(int,x.split(':'))) for x in q[1 if mode=='S' else 2].split(',') if x]
        for order in ((1,-1) if mode=='S' else (1,)):
            ch=dict(ed[::order]) # one bit per gap
            runs=[];i=0
            while i<len(w):
                j=i
                while j<len(w) and w[j]==w[i]: j+=1
                runs.append((i,j)); i=j
            mark=set()
            for gp,a in ch.items():
                hit=[]
                for k,(i,j) in enumerate(runs):
                    if j-i==2 and gp==i+1: need(str(a)!=w[i],w); hit.append(k)
                    if j-i==1 and gp in(i,j) and str(a)==w[i]: hit.append(k)
                need(len(hit)==1,(w,gp,a,hit))
                if mode=='I': need(hit[0] not in mark,w)
                mark.add(hit[0])
            tok=''.join(('3' if k in mark else '1') if j-i==1 else ('4' if k in mark else '2') for k,(i,j) in enumerate(runs))
            v=g.start(); cr=0
            for t in tok: v=g.next(v,t); need(v is not None,(w,tok)); cr+=g.cr[t]
            need(cr>=len(ch),w); n+=1; real[len(w)]=max(real[len(w)],len(ch)); tight[len(w)]=max(tight[len(w)],cr)
    print(mode,'paths accepted',n,'max count by length',dict(real),'max credit',dict(tight))
