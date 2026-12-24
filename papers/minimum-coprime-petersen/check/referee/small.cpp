// Exact pr by plain backtracking (no parity or independence input).
#include <bits/stdc++.h>
using namespace std; int n,s,N; vector<vector<int>> A; vector<int> L,ordv; vector<char> used; long long nodes; long long cap;
bool go(int k){ if(++nodes>cap) return false; if(k==2*n)return true; int x=ordv[k];
 for(int l=1;l<=N;l++)if(!used[l]){bool ok=true;for(int y:A[x])if(L[y]&&__gcd(L[y],l)!=1){ok=false;break;} if(!ok)continue; L[x]=l;used[l]=1;if(go(k+1))return true;L[x]=0;used[l]=0;} return false;}
int main(int argc,char**){ vector<pair<int,int>> T={{3,1},{4,1},{5,1},{6,1},{8,3}}; if(argc>1)T={{7,1},{7,3}}; cap=20000000000LL;
 for(auto [a,b]:T){n=a;s=b;A.assign(2*n,{});auto e=[&](int x,int y){A[x].push_back(y);A[y].push_back(x);};for(int i=0;i<n;i++){e(i,(i+1)%n);e(n+i,n+(i+s)%n);e(i,n+i);}
  // BFS-like order maximising placed neighbours
  ordv.clear();vector<char>in(2*n,0);for(int k=0;k<2*n;k++){int bx=-1,bc=-1;for(int x=0;x<2*n;x++)if(!in[x]){int c=0;for(int y:A[x])c+=in[y];if(c>bc)bc=c,bx=x;}in[bx]=1;ordv.push_back(bx);}
  for(N=2*n;;N++){L.assign(2*n,0);used.assign(N+1,0);nodes=0;bool r=go(0);if(nodes>cap){printf("GP(%d,%d) N=%d capped\n",n,s,N);break;}printf("GP(%d,%d) N=%d %s nodes %lld\n",n,s,N,r?"FEASIBLE":"infeasible",nodes);fflush(stdout);if(r)break;}}
}
