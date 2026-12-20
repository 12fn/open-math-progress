// Brute force: is there a set of m questions (B,W feedback, no final guess) identifying all k^n secrets?
#include <bits/stdc++.h>
using namespace std;
int n,k,N; vector<vector<int>> W; vector<vector<int>> R;
int resp(const vector<int>&q,const vector<int>&s){int b=0,cq[10]={0},cs[10]={0};for(int i=0;i<n;i++){b+=q[i]==s[i];cq[q[i]]++;cs[s[i]]++;}int t=0;for(int c=0;c<k;c++)t+=min(cq[c],cs[c]);return b*16+(t-b);}
bool tryset(vector<int>&Q){ unordered_set<long long> S; for(int s=0;s<N;s++){long long key=0;for(int q:Q) key=key*256+R[q][s]; if(!S.insert(key).second) return false;} return true;}
bool rec(vector<int>&Q,int m,int lo){ if((int)Q.size()==m) return tryset(Q); for(int c=lo;c<N;c++){ if(Q.empty()&&c>0){ /* WLOG first question: any; no reduction */ } Q.push_back(c); if(rec(Q,m,c)) return true; Q.pop_back();} return false;}
int main(int argc,char**argv){ n=atoi(argv[1]);k=atoi(argv[2]);int m=atoi(argv[3]); N=1;for(int i=0;i<n;i++)N*=k;
 for(int x=0;x<N;x++){vector<int> v(n);int t=x;for(int i=0;i<n;i++){v[i]=t%k;t/=k;}W.push_back(v);}
 R.assign(N,vector<int>(N));for(int a=0;a<N;a++)for(int b=0;b<N;b++)R[a][b]=resp(W[a],W[b]);
 vector<int> Q; bool ok=rec(Q,m,0); printf("n=%d k=%d m=%d : %s\n",n,k,m,ok?"EXISTS":"none");}
