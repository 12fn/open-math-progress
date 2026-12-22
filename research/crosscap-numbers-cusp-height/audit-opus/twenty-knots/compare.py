"""Compare author CSVs with my own numbers, row by row, and recount the tables."""
import csv,sys
from collections import Counter
from fractions import Fraction
from database_knotinfo import link_list
DB={r['name']:r for r in link_list()[1:]}
for mode,auth in (('ranges','ranges'),('known','known'),('13a','alternating')):
    mine={r['knot']:r for r in csv.DictReader(open(f'my_{mode}.csv'))}
    a={r['knot']:r for r in csv.DictReader(open(f'../../{auth}.csv'))}
    bad=[];st=Counter()
    mn=Fraction(10**9)
    for k in sorted(set(mine)|set(a)):
        if k not in mine or k not in a: bad.append((k,'missing'));continue
        m,b=mine[k],a[k]
        if not m['lo']: bad.append((k,'no certificate of mine'));continue
        lo,hi=float(m['lo']),float(m['hi']);L,U=int(b['H_lower_micro']),int(b['Hmax_upper_micro'])
        if not (L/1e6<lo+1e-10 and hi<U/1e6+1e-10): bad.append((k,'interval',lo,hi,L,U))
        if int(m['bound'])!=int(b['cusp_bound']): bad.append((k,'bound',m['bound'],b['cusp_bound']))
        if m['pi1_fill_trivial']!='True' or m['longitude_ok']!='True': bad.append((k,'peripheral',m['pi1_fill_trivial'],m['longitude_ok']))
        lb=int(m['bound']);lo_,up=int(b['lower']),int(b['upper'])
        cc=DB[k]['crosscap_number']
        if cc and cc!=(str(up) if lo_==up else f'[{lo_},{up}]'): bad.append((k,'KnotInfo cc',cc))
        g=int(DB[k]['three_genus'])
        if g!=int(b['genus']): bad.append((k,'genus'))
        if lb>up: bad.append((k,'CONTRADICTION crosscap'))
        if lb>2*g: bad.append((k,'CONTRADICTION genus'))
        fl=(int(lb>lo_),int(lo_!=up and lb==up),int(lb==up))
        if fl!=tuple(int(b[x]) for x in('improves','new_exact','sharp')): bad.append((k,'flags',fl))
        st['improves']+=fl[0];st['closed']+=fl[1];st['sharp']+=fl[2]
        st['cell',lo_,up,lb]+=1
        st['orientable sharp',lb==2*g]+=1
        cap=min(up,2*g)
        st['informative: next value of 6 would break', hi>6*(cap-1)*.9]+=1
        d=min(abs(lo/6-round(lo/6)),abs(hi/6-round(hi/6)))*6
        mn=min(mn,(Fraction(d)),key=float); 
        if d<0.01: st['close to multiple of 6 '+k+' %.6f'%lo]+=1
    print(mode,len(mine),len(a),'bad:',len(bad),bad[:10]);
    for x,y in sorted(st.items(),key=str):print('   ',x,y)
