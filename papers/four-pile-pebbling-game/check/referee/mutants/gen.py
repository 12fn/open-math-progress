# Shift every constant and comparison of ../../rules.h by a chosen amount. Writes rules_mut.h, verify_mut.cpp and sites.txt.
import re
s=open('../../rules.h').read(); n=0; site=[]
out=[]
for ln,line in enumerate(s.split('\n'),1):
    if line.strip().startswith('//') or 'switch(q)' in line or 'DFA cases' in line: out.append(line); continue
    def rep(m):
        global n
        t=m.group(0)
        if t.startswith('case'): return t
        n+=1; site.append((n-1,ln,t))
        if t.isdigit(): return 'M(%d,%s)'%(n-1,t)
        return '+M(%d,0)%s'%(n-1,t)
    out.append(re.sub(r'case \d+:|<=|==|<|\b\d+\b',rep,line))
open('rules_mut.h','w').write('\n'.join(out)); open('sites.txt','w').write('\n'.join(map(str,site))); print(n,'sites')
v=open('../../verify.cpp').read()
v=v.replace('#include "rules.h"','int MS=-1,MD=0; int M(int i,int x){return i==MS?x+MD:x;}\n#include "rules_mut.h"')
v=v.replace('assert(product(pred,sorted,\'^\').empty_language());','if(!product(pred,sorted,\'^\').empty_language())throw 1;').replace('assert((diff&&(cut<total)).empty_language());','if(!(diff&&(cut<total)).empty_language())throw 2;')
v=re.sub(r'    for\(int K=odd\?5:4;K<=15;K\+=2\)regress\(K,S,T\);\n','',v)
v=v[:v.index('int main(){')]+'''int main(int n,char**w){int lo=atoi(w[1]),hi=atoi(w[2]);cout.setstate(ios::failbit);
 for(MS=lo;MS<hi;MS++)for(MD=-1;MD<=1;MD+=2){int r=0;for(int o=1;o>=0&&!r;o--)try{check(o);}catch(int e){r=e;} printf("%d %d %d\\n",MS,MD,r);fflush(stdout);} }'''
open('verify_mut.cpp','w').write(v)
