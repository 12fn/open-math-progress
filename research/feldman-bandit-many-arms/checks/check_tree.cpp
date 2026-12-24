// Second program, written separately: plain recursion over full histories; the likelihood of a history is recomputed from its start at every node.
// Reads the cases of the other programs from standard input and requires the same two numbers (best value, value of the rule).
// usage: check_tree < CASES          every case must also have rule = best
//        check_tree gaps < CASES     cases in which the rule is not best are allowed and counted
// Exit 0: all agree. 1: a mismatch. 2: malformed input or possible overflow. 3: the rule is not best. 64: usage.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <iostream>
#include <algorithm>
using namespace std; typedef __int128 I; typedef vector<int> VI;
int m,n,r,lo,hi,sgn,stop_,H; VI vals; vector<long long> f,g,phi,wt; VI mask;
int ha[32],hx[32];
I like(int h,int t){ I p=wt[h]; for(int s=0;s<t;s++) p*= (mask[h]>>ha[s]&1)? f[hx[s]]:g[hx[s]]; return p;}
I rec(int t,int u,bool gr,I scale){ // scale = D^(n-t)
  if(t==n){ I s=0; for(int h=0;h<H;h++) s+=like(h,t); return s*phi[u-lo]; }
  long long D=0; for(auto z:f) D+=z;
  vector<I> q(m,0); if(gr) for(int h=0;h<H;h++){ I l=like(h,t); for(int i=0;i<m;i++) if(mask[h]>>i&1) q[i]+=l*sgn; }
  bool any=false; I best=0;
  for(int i=0;i<m;i++){ if(gr){ bool top=true; for(int j=0;j<m;j++) if(q[j]>q[i]) top=false; if(!top) continue; }
    I s=0; for(int x=0;x<r;x++){ ha[t]=i; hx[t]=x; s+=rec(t+1,u+vals[x],gr,scale/D); }
    if(!any||(gr? s<best: s>best)) best=s; any=true; }
  if(stop_){ I s=0; for(int h=0;h<H;h++) s+=like(h,t); s=s*scale*phi[u-lo]; if(s>best) best=s; }
  return best; }
string str(I x){ if(x==0) return "0"; bool neg=x<0; if(neg)x=-x; string s; while(x>0){s+=char('0'+int(x%10));x/=10;} if(neg)s+='-'; reverse(s.begin(),s.end()); return s;}
int main(int c,char**a){ long N=0,gap=0; bool expectgap=c==2&&string(a[1])=="gaps"; if(c>2||(c==2&&!expectgap)){puts("usage: check_tree [gaps]");return 64;} long neg=0,st=0;
  while(cin>>m>>n>>r){ auto rd=[&](auto&v,int k){v.resize(k);for(auto&z:v)cin>>z;}; rd(vals,r);rd(f,r);rd(g,r);cin>>lo>>hi;rd(phi,hi-lo+1);cin>>sgn>>stop_>>H; mask.resize(H);wt.resize(H);for(int h=0;h<H;h++)cin>>mask[h]>>wt[h]; string A,B;cin>>A>>B; if(!cin){puts("malformed input");return 2;}
    long long D=0;for(auto z:f)D+=z; I sc=1; double lg=1; for(int i=0;i<n;i++){sc*=D;lg*=D;} double tot=0; for(auto z:wt)tot+=z; double pm=1; for(auto z:phi) pm=max(pm,(double)llabs(z)); if(!(lg*tot*pm*m<1e37)){puts("overflow risk");return 2;}
    string x=str(rec(0,0,false,sc)),y=str(rec(0,0,true,sc)); if(x!=A||y!=B){printf("MISMATCH line %ld: %s %s vs %s %s\n",N+1,x.c_str(),y.c_str(),A.c_str(),B.c_str());return 1;} N++; gap+= x!=y; neg+= sgn<0; st+=stop_; }
  if(!expectgap&&gap){puts("GAP");return 3;} if(!N||!cin.eof()){puts("malformed input");return 2;} printf("second program agrees on %ld cases (%ld with a bad special arm, %ld with stopping); the rule is not best in %ld\n",N,neg,st,gap); return 0; }
