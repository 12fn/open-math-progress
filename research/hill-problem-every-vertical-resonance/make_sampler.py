from pathlib import Path
src=Path('../hill-problem-exceptional-heights/transfer.cpp').read_text()
def sub(a,b):
 global src
 assert src.count(a)==1
 src=src.replace(a,b)
sub('struct Solver{','#include "extra.hpp"\nstruct Solver{')
sub('P Q=f*(P{a}+(m+g)*b);','P D2=P{a}+(m+g)*b,Q=f*D2,G=P{1}+m*g*(b*2);')
sub('low.size<=0 || low*U*4<hn*hn','low.size<=0 || low*U*4<hn*hn || !good(Q,8) || !good(D2,4) || !good(G,4) || U*2<u[0].norm()+variation(u) || U*4<m[0].norm()+variation(m) || U*4<f[0].norm()+variation(f) || U*4<(B(1)-m[0]).norm()+variation(m)')
sub('err+=unit;','err+=unit;\n  add_step(u,f,m,D2,Q,G,p,d,A,err,bound);')
sub('int main(){','''int main(){
 init();int num;cin>>num;assert(num==68);
 for(int i=0;i<num;i++)nodes.push_back({B(readint(),I()),B(readint(),unit)});''')
sub('S.run();','assert(mode==0 && S.p.norm()*10<U*11); integral={}; S.run();')
sub('cout<<endl;', 'for(auto& x:integral)cout<<" "<<x.m.str()<<" "<<x.r.str();\n  cout<<endl;')
Path('sample.cpp').write_text(src)
