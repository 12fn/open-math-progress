#include "common.h"
typedef vector<pair<int,int>> ET; // tree edges (parent,child), child=i+1 in order, parent<child
// the recurrence of PROOF section 5 as written. dir[i]: 0 parent->child, 1 child->parent, 2 free
struct Tab{int a[48];Tab(){fill(a,a+48,1000000);}}; // key r*16+i*8+o*4+s*2+g ; r:0 S,1 M,2 R
int dp(int n,const vector<int>&par,const vector<int>&dir){int ans=1000000;for(int b=1;b<=2;b++){vector<Tab>T(n);for(int v=0;v<n;v++)for(int r=0;r<3;r++)T[v].a[r*16]=(r==0);
 for(int w=n-1;w>0;w--){int v=par[w];Tab N;for(int kv=0;kv<48;kv++)if(T[v].a[kv]<1000000)for(int kw=0;kw<48;kw++)if(T[w].a[kw]<1000000){int rv=kv/16,rw=kw/16;if(b==1&&rv==2&&rw==2)continue;
   for(int d=0;d<2;d++)if(dir[w]==2||dir[w]==d)for(int e=0;e<2;e++){int k[2]={kv,kw};int x=d,y=1-d;/*0=v,1=w*/int rx=k[x]/16,ry=k[y]/16;(void)rx;if(e&&(ry!=1||(k[y]>>3&1)))continue;if(e)k[y]|=8;k[x]|=4;if(ry==0)k[x]|=2;if(e)k[x]|=1;
    int q=k[1];if((q>>3&1)!=(q/16==1))continue;if((q&4)&&!(q&3))continue;int c=T[v].a[kv]+T[w].a[kw]+(q&1);N.a[k[0]]=min(N.a[k[0]],c);}}
  T[v]=N;}
 for(int q=0;q<48;q++)if(T[0].a[q]<1000000){if((q>>3&1)!=(q/16==1))continue;if((q&4)&&!(q&3))continue;ans=min(ans,T[0].a[q]+(q&1)+b);}}return ans;}
string ahu(int v,int p,const vector<vector<int>>&A){vector<string>s;for(int u:A[v])if(u!=p)s.push_back(ahu(u,v,A));sort(s.begin(),s.end());string r="(";for(auto&x:s)r+=x;return r+")";}
string code(const vector<int>&par){int n=par.size();vector<vector<int>>A(n);for(int i=1;i<n;i++)A[i].push_back(par[i]),A[par[i]].push_back(i);string b;for(int v=0;v<n;v++){auto s=ahu(v,-1,A);if(b.empty()||s<b)b=s;}return b;}
