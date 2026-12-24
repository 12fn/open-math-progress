# Compares chk with a naive search on 135 small words: number of windows with r different blocks, least power period.
import subprocess,re,random
random.seed(5);N=0;withbad=0;withpow=0
for t in range(150):
    r=random.randint(5,14);a=random.randint(3,6);E=random.randint(3,9);H=random.randint(0,1);F=random.randint(1,6 if H else 16)
    if E*a<8: continue
    out=subprocess.run(['./chk',*map(str,(r,a,E,H,F,t,0,random.choice([0,2,3])))],capture_output=True,text=True).stdout
    bad=int(re.search(r'bad=(\d+)',out)[1]);pp=int(re.search(r'powerperiod=(\d+)',out)[1])
    w=open('last.word').read();n=len(w)
    if n>900: continue
    c=sum(len({w[s+i*b:s+i*b+b] for i in range(r)})==r for b in range(1,n//r+1) for s in range(n-r*b+1))
    q=next((d for d in range(1,n//r+1) if any(w[s:s+d]*r==w[s:s+r*d] for s in range(n-r*d+1))),0)
    # marker claim: starts of 11111 are exactly the second positions of tiles
    assert (c,q)==(bad,pp),(out,c,q);N+=1;withbad+=c>0;withpow+=q>0
print('compared',N,'with antipowers',withbad,'with powers',withpow)
