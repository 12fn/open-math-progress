// reserved player phase: exact optimum over policies (small n) and exact worst case of the author's rule over ALL leaf score vectors and results.
#include <bits/stdc++.h>
using namespace std; int n; 
// leaf: score s, status 0 pending. center c, rem.
struct S{vector<int>pend,fin;int c;bool operator<(const S&o)const{return tie(c,pend,fin)<tie(o.c,o.pend,o.fin);}};
bool hit(int a,int b,int x,int y){return a<=y&&x<=b;}
void bad(const S&t,int k,int&cb,int&lb){int R=t.pend.size();cb=1;for(int s:t.pend)if(hit(s,s+1,t.c,t.c+R))cb=0;for(int f:t.fin)if(hit(f,f,t.c,t.c+R))cb=0;
 int s=t.pend[k];lb=1;if(hit(s,s+1,t.c,t.c+R))lb=0;for(int i=0;i<R;i++)if(i!=k&&hit(s,s+1,t.pend[i],t.pend[i]+1))lb=0;for(int f:t.fin)if(hit(s,s+1,f,f))lb=0;}
map<S,int>memo;
int opt(const S&t){if(t.pend.empty())return 0;auto it=memo.find(t);if(it!=memo.end())return it->second;int best=99;
 for(size_t k=0;k<t.pend.size();k++){if(k&&t.pend[k]==t.pend[k-1])continue;int cb,lb;bad(t,k,cb,lb);int w=0;for(int cw=0;cw<2;cw++){S u=t;int s=u.pend[k];u.pend.erase(u.pend.begin()+k);u.fin.push_back(s+!cw);sort(u.fin.begin(),u.fin.end());u.c+=cw;w=max(w,opt(u));}best=min(best,cb+lb+w);}
 return memo[t]=best;}
long leafbad=0,viol=0;
int rule(const S&t,const vector<int>&init,int r1,int r2){ // r1,r2 reserved scores (one leaf each) or -1
 int R=t.pend.size();if(!R)return 0;int k=-1;
 for(int i=0;i<R;i++){int s=t.pend[i];if(count(init.begin(),init.end(),s)==1&&!(t.c<=s&&s+1<=t.c+R)){if(k>=0)viol++;k=i;if(!hit(s,s+1,t.c,t.c+R))viol++;}}
 if(k<0){int left1=r1,left2=r2; for(int i=0;i<R;i++){int s=t.pend[i];if(s==left1){left1=-1;continue;}if(s==left2){left2=-1;continue;}k=i;break;}if(k<0)k=0;}
 int cb,lb;bad(t,k,cb,lb);if(lb)leafbad++;int w=0;for(int cw=0;cw<2;cw++){S u=t;int s=u.pend[k];u.pend.erase(u.pend.begin()+k);u.fin.push_back(s+!cw);u.c+=cw;w=max(w,rule(u,init,r1,r2));}return cb+lb+w;}
int wopt=0,wrule=0;long vec_=0;bool doopt;
void gen(vector<int>&s,int sum){int L=n-1,k=s.size();if(k==L){if(sum!=L*(L-1)/2)return;vec_++;S t{s,{},0};
  if(doopt){memo.clear();wopt=max(wopt,opt(t));}
  int m=n/2,r1=-1,r2=-1;if(n%2){if(s[0]>=m-1)r1=m-1;if(s[L-1]<=m)r2=m;}
  wrule=max(wrule,rule(t,s,r1,r2));return;}
 for(int x=k?s.back():0;x<L;x++){int S1=sum+x;if(S1<(k+1)*k/2)continue;if(S1+(L-k-1)*x>L*(L-1)/2)break;s.push_back(x);gen(s,S1);s.pop_back();}}
int main(int c,char**v){n=atoi(v[1]);doopt=c>2;vector<int>s;gen(s,0);printf("n=%d vectors=%ld ",n,vec_);if(doopt)printf("exact optimum=%d ",wopt);printf("rule worst=%d destination=%d leafbad=%ld invariant violations=%ld\n",wrule,n/2-2,leafbad,viol);}
