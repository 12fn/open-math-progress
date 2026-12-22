// Referee's own implementation of proof.md sections 2,4,5. Only DATA (bases/, frames/, five-seven.txt) is taken from the author.
#include <bits/stdc++.h>
using namespace std; typedef array<int,4> W; typedef vector<W> Code;
static void die(string m){ printf("FAIL %s\n",m.c_str()); exit(1);} 
#define REQ(c,m) do{ if(!(c)) die(string(m)+" line "+to_string(__LINE__)); }while(0)
vector<vector<int>> rd(string p){ ifstream f(p); REQ(f,"open "+p); vector<vector<int>> r; string l; while(getline(f,l)){ istringstream i(l); vector<int> x; int a; while(i>>a)x.push_back(a); if(x.size()) r.push_back(x);} return r; }
long tgt(int v,int s){ return (v==5&&s==7)?6:(long)s*(v-1)/4; }
// verification by a single bitmap on (v+s)^2 unordered pairs
void verify(int v,int s,const Code&c){ REQ((long)c.size()==tgt(v,s),"count "+to_string(v)+","+to_string(s)+" got "+to_string(c.size()));
  size_t n=v+s; vector<uint64_t> b((n*n+63)/64,0);
  for(auto&w:c){ REQ(w[0]>=0&&w[1]>=0&&w[2]>=0&&w[3]>=0&&w[0]<v&&w[1]<v&&w[2]<s&&w[3]<s&&w[0]!=w[1]&&w[2]!=w[3],"range");
    int p[4]={w[0],w[1],v+w[2],v+w[3]}; for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){ size_t k=(size_t)min(p[i],p[j])*n+max(p[i],p[j]); REQ(!(b[k>>6]>>(k&63)&1),"pair twice"); b[k>>6]|=1ull<<(k&63);} } }
map<array<int,2>,Code> memo; int maxv_base=0; set<array<int,2>> used_base;
const Code& build(int,int);
Code base(int v,int s){ if(v==1) return {}; if(v==5&&s==7){ Code c; for(auto&r:rd("../five-seven.txt")) c.push_back({r[0],r[1],r[2],r[3]}); return c;}
  auto r=rd("../bases/"+to_string(v)+"-"+to_string(s)); int g=r[0][0],w=r[0][1],t=r[0][2]; int A=v-w,B=s-t; REQ(g>0&&A%g==0&&B%g==0&&w<v,"hdr"); Code c;
  auto mv=[&](int x,int L,int d){ if(x>=L) return x; int lay=x/g; return lay*g+(x-lay*g+d)%g; };
  for(int d=0;d<g;d++) for(size_t i=1;i<r.size();i++){ REQ(r[i].size()==4,"arity"); c.push_back({mv(r[i][0],A,d),mv(r[i][1],A,d),mv(r[i][2],B,d),mv(r[i][3],B,d)}); }
  if(w>0&&t*(w-1)>=4){ REQ(!(w==5&&t==7),"hole 5,7"); for(auto x:build(w,t)) c.push_back({x[0]+A,x[1]+A,x[2]+B,x[3]+B}); } return c; }
map<array<int,2>,Code> fr;
void frames(){ for(int k=5;k<=10;k++)for(int a=0;a<=k;a++){ Code c; for(auto&r:rd("../frames/"+to_string(k)+"-"+to_string(a))){REQ(r.size()==4,"fr"); c.push_back({r[0],r[1],r[2],r[3]});}
  int s=2*k+2*a; auto L=[&](int j){return j<4*a?j/4:a+(j-4*a)/2;}; vector<vector<int>> cr(2*k,vector<int>(s,0)),vv(2*k,vector<int>(2*k,0)),ss(s,vector<int>(s,0));
  for(auto&w:c){ REQ(w[0]>=0&&w[1]>=0&&max(w[0],w[1])<2*k&&w[2]>=0&&w[3]>=0&&max(w[2],w[3])<s,"fr range"); REQ(w[0]/2!=w[1]/2&&L(w[2])!=L(w[3]),"fr label"); REQ(!vv[w[0]][w[1]]++&&!vv[w[1]][w[0]]++&&!ss[w[2]][w[3]]++&&!ss[w[3]][w[2]]++,"fr int"); for(int i:{0,1})for(int j:{2,3})cr[w[i]][w[j]]++; }
  for(int i=0;i<2*k;i++)for(int j=0;j<s;j++) REQ(cr[i][j]==(i/2!=L(j)),"fr cross"); REQ((int)c.size()==(k+a)*(k-1),"fr n"); fr[{k,a}]=c; } }
// ---- fields: F_2^e by discrete-log-free poly arithmetic with an irreducible found by checking that every nonzero element has an inverse
int gfmul(int a,int b,int q,int f){ int r=0; while(b){ if(b&1) r^=a; b>>=1; a<<=1; if(a&q) a^=f; } return r; }
int irr(int q){ static map<int,int> m; if(m.count(q)) return m[q]; for(int f=q+1;f<2*q;f+=2){ vector<int> ok(q,0); bool z=false; for(int a=1;a<q&&!z;a++) for(int b=a;b<q;b++){ int p=gfmul(a,b,q,f); if(!p){z=true;break;} if(p==1) ok[a]=ok[b]=1; } if(!z){ bool all=true; for(int a=1;a<q;a++) all&=ok[a]; if(all) return m[q]=f; } } die("no field"); return 0; }
struct GDD{ vector<int> sizes; vector<vector<array<int,2>>> bl; };
GDD gdd(int n){ GDD G; if(n>=73&&n<=79){ // F_9 = F_3[i], points nonzero vectors, group = direction
    auto M=[](int x,int y){int a=x/3,b=x%3,c=y/3,d=y%3; return ((a*c+2*b*d)%3)*3+(a*d+b*c)%3;}; auto A=[](int x,int y){return ((x/3+y/3)%3)*3+(x%3+y%3)%3;};
    vector<array<int,2>> dir; for(int m=0;m<9;m++) dir.push_back({3,m}); dir.push_back({0,3}); // 3 is the unit '1' (a=1,b=0)
    for(int i=0;i<10;i++) G.sizes.push_back(i<9?8:n-72);
    for(int a=0;a<9;a++)for(int b=0;b<9;b++) if(a||b){ vector<array<int,2>> B; for(int i=0;i<10;i++) for(int l=1;l<=G.sizes[i];l++){ int x=M(l,dir[i][0]),y=M(l,dir[i][1]); if(A(M(a,x),M(b,y))==3) B.push_back({i,l-1}); } G.bl.push_back(B);} return G; }
  int q; if(n<=72) q=8; else { q=1; while(2*q*5<=n) q*=2; REQ(q>=16&&5*q<=n&&n<10*q,"q"); }
  for(int i=0;i<n/q;i++) G.sizes.push_back(q); if(n%q) G.sizes.push_back(n%q); int f=irr(q); int g=G.sizes.size(); REQ(g<=q+1&&g>=5,"groups");
  for(int x=0;x<q;x++)for(int y=0;y<q;y++){ vector<array<int,2>> B; for(int i=0;i<g;i++){ int e=(i==q)?y:(x^gfmul(i,y,q,f)); if(e<G.sizes[i]) B.push_back({i,e}); } G.bl.push_back(B);} return G; }
void vgdd(int n,const GDD&G){ REQ(accumulate(G.sizes.begin(),G.sizes.end(),0)==n,"size"); int odd=0; vector<int> off; int o=0; for(size_t i=0;i<G.sizes.size();i++){ off.push_back(o); o+=G.sizes[i]; if(G.sizes[i]&1){odd++; REQ(i+1==G.sizes.size(),"odd last");} REQ(G.sizes[i]<n,"dec"); if(i+1<G.sizes.size()) REQ(G.sizes[i]>=8&&G.sizes[i]%2==0,"full"); } REQ(odd<=1,"odd");
  vector<uint8_t> c((size_t)n*n,0); for(auto&B:G.bl){ REQ(B.size()>=5&&B.size()<=10,"block size"); for(size_t i=0;i<B.size();i++)for(size_t j=0;j<i;j++){ int a=off[B[i][0]]+B[i][1],b=off[B[j][0]]+B[j][1]; REQ(!c[(size_t)a*n+b],"pt pair twice"); c[(size_t)a*n+b]=c[(size_t)b*n+a]=1; } }
  for(size_t i=0;i<off.size();i++)for(int a=off[i];a<off[i]+G.sizes[i];a++)for(int b=0;b<n;b++) REQ(c[(size_t)a*n+b]==!(b>=off[i]&&b<off[i]+G.sizes[i]),"pt cover"); }
vector<int> heavy(int h,const vector<int>&m){ int L=m.size()-1; vector<int> r(L+1,0); r[L]=min(h,m[L]); if(m[L]==2&&r[L]==1) r[L]=0; h-=r[L]; for(int i=0;i<L;i++){ r[i]=min(h,m[i]); h-=r[i]; } REQ(h==0,"capacity"); return r; }
Code step(int v,int s){ int n=(v-1)/2,h=(s-v)/2; static map<int,GDD> gm; if(!gm.count(n)){ gm[n]=gdd(n); vgdd(n,gm[n]); } GDD&G=gm[n]; auto H=heavy(h,G.sizes); Code out; int k=G.sizes.size(); vector<vector<array<int,2>>> V(k); vector<vector<vector<int>>> S(k); int pv=0,ps=0;
  for(int i=0;i<k;i++){ vector<int> X,Y; for(int j=0;j<G.sizes[i];j++){ V[i].push_back({pv,pv+1}); X.push_back(pv++);X.push_back(pv++); S[i].push_back({}); for(int z=0;z<(j<H[i]?4:2);z++){S[i][j].push_back(ps);Y.push_back(ps++);} }
    int lv=X.size()+1,ls=Y.size()+1; REQ(!(lv==5&&ls==7)&&lv<=ls&&ls<=2*lv-1,"local"); const Code& L=build(lv,ls); vector<char> u(lv,0); int top=ls-1; for(auto&w:L) if(w[2]==top||w[3]==top) u[w[0]]=u[w[1]]=1; int miss=find(u.begin(),u.end(),0)-u.begin(); REQ(miss<lv,"no missed");
    X.insert(X.begin()+miss,v-1); Y.push_back(s-1); for(auto&w:L) out.push_back({X[w[0]],X[w[1]],Y[w[2]],Y[w[3]]}); }
  REQ(pv==v-1&&ps==s-1,"coords");
  for(auto B:G.bl){ vector<array<int,2>> O; for(auto&p:B) if(S[p[0]][p[1]].size()==4) O.push_back(p); int a=O.size(); for(auto&p:B) if(S[p[0]][p[1]].size()==2) O.push_back(p); vector<int> X,Y; for(auto&p:O){ for(int x:V[p[0]][p[1]])X.push_back(x); for(int y:S[p[0]][p[1]])Y.push_back(y);} for(auto&w:fr.at({(int)B.size(),a})) out.push_back({X[w[0]],X[w[1]],Y[w[2]],Y[w[3]]}); }
  return out; }
const Code& build(int v,int s){ auto it=memo.find({v,s}); if(it!=memo.end()) return it->second; Code c=v<=79?base(v,s):step(v,s); verify(v,s,c); if(v>79&&v>200){ static Code big; if(v<=401) {memo[{v,s}]=c; return memo[{v,s}];} big=c; return big;} return memo[{v,s}]=c; }
int main(int ac,char**av){ int cov=atoi(av[1]),full=atoi(av[2]); frames(); printf("51 frames ok\n"); long nb=0; for(int v=1;v<=79;v+=2)for(int s=v;s<2*v;s+=2){ build(v,s); nb++; } printf("base codes v<=79 all valid: %ld pairs (incl (1,1),(5,7))\n",nb);
  long steps=0; set<pair<int,int>> loc; map<int,int> qs; set<int> lastsz; for(int v=81;v<=cov;v+=2){ int n=(v-1)/2; GDD G=gdd(n); vgdd(n,G); qs[G.sizes[0]]++; lastsz.insert(G.sizes.back());
     for(int s=v;s<2*v;s+=2){ auto H=heavy((s-v)/2,G.sizes); long F4=0; long tot=0; for(size_t i=0;i<H.size();i++){ int m=G.sizes[i]; REQ(H[i]>=0&&H[i]<=m,"h"); int lv=2*m+1,ls=2*m+2*H[i]+1; REQ(lv<v&&lv<=ls&&ls<=2*lv-1&&!(lv==5&&ls==7),"local"); REQ(lv<=79||lv>=81,"x"); loc.insert({lv,ls}); F4+=(long)(ls-1)*(2*n-2*m); tot+=tgt(lv,ls);} REQ(F4%4==0,"F"); REQ(F4/4+tot==tgt(v,s),"count identity"); steps++; } }
  printf("coverage v=81..%d: %ld (v,s) steps ok, GDDs verified pointwise; local problems used %zu\n",cov,steps,loc.size()); for(auto&[q,c]:qs) printf("  full group size %d: %d values of v\n",q,c); printf("  last group sizes seen min %d max %d count %zu\n",*lastsz.begin(),*lastsz.rbegin(),lastsz.size());
  long words=0,cd=0; for(int v=81;v<=full;v+=2)for(int s=v;s<2*v;s+=2){ words+=build(v,s).size(); cd++; } printf("explicit codes v=81..%d every s: %ld codes %ld words, all valid\n",full,cd,words); fflush(stdout);
  words=cd=0; for(int v:{403,511,513,641,643,801,1023,1025,1279,1281,1283,1601,1999,2001}) for(int s:{v,v+2,v+4,(v+(v-1)/2)|1,2*v-3,2*v-1}){ words+=build(v,s).size(); cd++; } printf("explicit large samples to v=2001: %ld codes %ld words valid\n",cd,words);
  if(ac>3){ for(int s=167;s<=333;s+=2){ ofstream o(string(av[3])+"/167-"+to_string(s)+".txt"); for(auto&w:build(167,s)) o<<w[0]<<' '<<w[1]<<' '<<w[2]<<' '<<w[3]<<'\n'; } } }
