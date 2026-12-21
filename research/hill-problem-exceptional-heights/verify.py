"""Exhaustive interval subdivision, checks on labels, and the full gap table."""
from isolate import *
from tail import verify as tail_check

scale=10**8
def pm(s):return {-1:'-',0:'0',1:'+'}[s]
def chart(i,k,x,t,o):
    # At an isolated root, determine index types, signs of derivatives
    # in increasing height, and labels for slope events.
    def val(n):return (t[n] if n in t else o[n]).value(x)
    b,c,f=val('b'),val('c'),val('f')
    assert f.sign()>0
    if k=='c':
        h=b*f.inv()
        if i==5: assert h.l>-S//5 and h.h<0
        elif i==8:assert h.l>87*S and h.h<88*S
        else:raise ValueError(i)
        return 'double '+str(h),''
    if c.sign()<0:return 'complex',''
    assert c.sign()==1
    z=c.root()
    label=''
    if k in ('j+','j-'):
        slope=(box(2) if i>=5 else rng(parameter(i,Q(x.l,S)),parameter(i,Q(x.h,S)))*2)
        which=(val('g')+val('m')*slope*(1 if k=='j+' else -1)).sign()
        assert which
        label='Pplus='+('s' if which==-1 else 't')
    if k=='k':
        which=(val('u')-b).sign()
        assert which
        label='Cplus='+('s' if which==-1 else 't')
    out=''
    for s in [-1,1]:
        lam=(b+z*s)*f.inv()
        if lam.h < -S:out+='L'
        elif lam.l > S:out+='G'
        elif -S<lam.l<=lam.h<S:out+='E'
        else:
            assert k in ('+','-')
            assert lam.sign()==(1 if k=='+' else -1)
            out+=k
        der=(val('L')+val('T')*z*s).sign()*s*(1 if i<5 else -1)
        if not der:assert k=='D'
        out+=pm(der)
    if k=='D':assert out.count('0')==1
    if k in ('+','-'):assert out[::2].count(k)==1
    return out,label
def signs(s):
    slope1=s['m']*s['j+'];slope2=s['m']*s['j-'];slope3=-s['n']*s['k']
    vals=[s['c'],s['+'],s['-'],s['m'],-s['m'],s['n'],-s['n'],
          slope1,slope1,slope2,slope2,slope3,slope3,s['D'],prod(s[q] for q in 'DRWH')]
    return ''.join(map(pm,vals))
def check_table(events,gaps):
    names={'D':'D_l,K_s','j+':'S_+','j-':'S_-','k':'S_C','c':r'\Delta',
           '+':'P(1)','-':'P(-1)','H':'K_s','W':'K_s','R':'K_s'}
    with open('README.md') as source:
        lines=[x for x in source if x.startswith('| ') and x[2].isdigit()]
    assert len(lines)==len(gaps)==len(events)+1
    assert sum(1+(k in ('D','j+','j-','k')) for n,k in events)==31
    for i,(line,s) in enumerate(zip(lines,gaps)):
        _,num,height,tests,description,grouped,_=map(str.strip,line.split('|'))
        assert int(num)==i
        if i:
            n,k=events[i-1]
            assert Q(height)==Q(n,scale) and tests=='$'+names[k]+'$'
        assert s[3:7]=='-+-+' and s[7:13:2]==s[8:13:2]
        assert grouped.strip(chr(96))==f'{s[:3]} {s[7:13:2]} {s[-2:]}'
    print('PASS table of isolators, tests and gap signs')
def run(num=31):
    prev=0;gaps=[];expected=[]
    for i in range(num):
        t,o=build(i)
        assert t.keys()==orders.keys()
        low=Q(0 if i==0 else -1);hi=Q(1)
        def at(x):
            a={k:sign(v,x) for k,v in t.items()}
            if i>=5:a['H']*=-1
            assert all(a.values())
            return a
        s=at(low if i<5 else hi)
        if i==0:
            print('gap zero',signs(s))
            gaps.append(signs(s))
        else:assert s==end
        events=[]
        for k,v in t.items():
            for a,b,u in isolate(v,low,hi):events.append((a,b,k,u))
        for a,b,k,u in sorted(events,reverse=i>=5):
            assert u*(1 if i<5 or k=='H' else -1)==s[k]
            lo,hi3=sorted(height3(i,x)*scale**3 for x in (a,b))
            n=int(float(lo)**(1/3))
            assert prev+1<n and n**3<lo<hi3<(n+1)**3
            prev=n
            typ,label=chart(i,k,rng(a,b),t,o)
            s[k]*=-1
            gaps.append(signs(s))
            expected.append((n,k))
            print('%2d %9d %2s %s %-10s %s'%(len(expected),n,k,gaps[-1],label,typ),flush=True)
        end=at(hi if i<5 else low)
        assert end==s
        print('slab',i,'OK',flush=True)
    if num==31:
        assert len(expected)==23
        assert ''.join(map(pm,end.values()))=='+++--+-+---+'
        tail_check()
        check_table(expected,gaps)
        print('PASS all slabs, labels, and tail')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    run(*map(int,sys.argv[1:]))
