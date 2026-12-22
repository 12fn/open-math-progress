"""Try to break negatives: switch each crossing of every prime alternating knot diagram with 9..14 crossings, look for a claimed negative."""
import json,collections,regina as R,snappy
D=json.load(open('own_rows.json'));N={l.split('\t')[0]:l.split('\t') for l in list(open('../../results.tsv'))[1:]}
def key(L):
    j=L.jones();c=tuple((e,str(j[e])) for e in range(j.minExp(),j.maxExp()+1));return min(c,tuple(sorted((-e,x) for e,x in c)))
T=collections.defaultdict(list)
for k in N:T[key(R.Link.fromPD(json.loads(D[k]['pd_notation'])))].append(k)
V={}
def vol(k):
    if k not in V:V[k]=float(snappy.Link(json.loads(D[k]['pd_notation'])).exterior().volume())
    return V[k]
C=collections.Counter();yes=set();no=collections.defaultdict(list)
for n in range(9,15):
    for name,s in snappy.HTLinkExteriors._connection.execute("select name,DT from HT_links_view where name like ?",("K%da%%"%n,)):
        L=R.Link.fromDT(s[3:].split('.')[0]);C[n,'diagrams']+=1
        for i in range(n):
            L.change(L.crossing(i));t=T.get(key(L))
            if t:
                M=snappy.Manifold('DT:['+L.dt().replace(' ',',')+']');
                try:w=float(M.volume())
                except ValueError:w=-1;C[n,'no volume']+=1
                for k in t:
                    if w<0 and N[k][3]=='no':no[k].append((name,i,'no volume',L.dt()))
                    elif abs(w-vol(k))<1e-5:
                        if N[k][3]=='yes':yes.add(k)
                        else:no[k].append((name,i))
            L.change(L.crossing(i))
    print(n,dict(C),'positives met by Jones+volume',len(yes),'NEGATIVES met',dict(no),flush=True)
