// Exact maxima M_S(n) and M_I(n) for all n <= N, straight from the definitions. Exponents above A/B are forbidden.
// Usage: small A B N [D FILE]. With D and FILE it also writes all legal words starting with 0 of length <= D, their open
// gaps, and one largest independent set.
#include <bits/stdc++.h>
using namespace std; typedef vector<char> W; typedef long long ll;
int A,B; // cap A/B
bool legal(const W&w){int n=w.size();for(int p=1;p<n;p++){int l=A*p/B+1;if(l>n)break;int need=l-p,run=0;for(int i=0;i+p<n;i++){if(w[i]==w[i+p]){if(++run>=need)return false;}else run=0;}}return true;}
bool okend(const W&w){int n=w.size();for(int p=1;p<n;p++){int l=A*p/B+1;if(l>n)break;int i=0;for(;i<l-p;i++)if(w[n-1-i]!=w[n-1-i-p])break;if(i==l-p)return false;}return true;}
int N,dump; vector<int> MS,MI; vector<ll> cnt; FILE*out;
W ins(const W&w,const vector<pair<int,int>>&m){W r;size_t k=0;for(int i=0;i<=(int)w.size();i++){while(k<m.size()&&m[k].first==i){r.push_back(m[k].second);k++;}if(i<(int)w.size())r.push_back(w[i]);}return r;}
vector<pair<int,int>> best;
void rec(const W&w,const vector<pair<int,int>>&c,size_t i,vector<pair<int,int>>&cur,vector<vector<pair<int,int>>>&subs){
 if(cur.size()>best.size())best=cur;
 // bound by distinct gaps left
 int g=0,last=-1;for(size_t j=i;j<c.size();j++)if(c[j].first!=last){g++;last=c[j].first;}
 if(cur.size()+g<=best.size())return;
 for(size_t j=i;j<c.size();j++){ if(cur.size()&&cur.back().first==c[j].first)continue;
  size_t s=subs.size();bool ok=true;
  for(size_t t=0;t<s&&ok;t++){auto m=subs[t];m.push_back(c[j]);if(!legal(ins(w,m)))ok=false;else subs.push_back(m);}
  if(ok){cur.push_back(c[j]);rec(w,c,j+1,cur,subs);cur.pop_back();}
  subs.resize(s);}
}
void visit(const W&w){int n=w.size();cnt[n]++;vector<pair<int,int>>c;int s=0;
 for(int g=1;g<n;g++){bool any=false;for(int a=0;a<2;a++){if(legal(ins(w,{{g,a}}))){any=true;c.push_back({g,a});}}s+=any;}
 MS[n]=max(MS[n],s);
 best.clear();vector<pair<int,int>>cur;vector<vector<pair<int,int>>>subs={{}};rec(w,c,0,cur,subs);
 MI[n]=max(MI[n],(int)best.size());
 if(out&&n<=dump){for(char x:w)fputc('0'+x,out);fputc(' ',out);for(auto&q:c)fprintf(out,"%d:%d,",q.first,q.second);fputc(' ',out);for(auto&q:best)fprintf(out,"%d:%d,",q.first,q.second);fputc('\n',out);}
 if(n<N)for(int a=0;a<2;a++){W v=w;v.push_back(a);if(okend(v))visit(v);}
}
int main(int c,char**v){A=atoi(v[1]);B=atoi(v[2]);N=atoi(v[3]);dump=c>4?atoi(v[4]):0;out=c>5?fopen(v[5],"w"):0;MS.assign(N+1,0);MI=MS;cnt.assign(N+1,0);
 visit(W{0});for(int n=1;n<=N;n++)printf("n=%d words=%lld MS=%d MI=%d  %.4f %.4f lb %d\n",n,2*cnt[n],MS[n],MI[n],n>1?MS[n]/(n-1.):0,n>1?MI[n]/(n-1.):0,(n-1+9)/10);}
