// For each optimal order-11 system: classify all 4-subsystems (planar / one crossing / non-realizable) and all 5-subsystems up to relabelling and reflection.
#include <bits/stdc++.h>
using namespace std; typedef vector<vector<int>> R;
R sub(const R&x,const vector<int>&s){R y;map<int,int>m;for(size_t i=0;i<s.size();i++)m[s[i]]=i;for(int v:s){vector<int>r;for(int u:x[v])if(m.count(u))r.push_back(m[u]);y.push_back(r);}return y;}
string canon(const R&x){int n=x.size();vector<int>p(n);iota(p.begin(),p.end(),0);string best;do{for(int f=0;f<2;f++){string s;vector<int>q(n);for(int i=0;i<n;i++)q[p[i]]=i;for(int i=0;i<n;i++){vector<int>r;for(int u:x[q[i]])r.push_back(p[u]);if(f)reverse(r.begin(),r.end());rotate(r.begin(),min_element(r.begin(),r.end()),r.end());for(int u:r)s+=char('0'+u);}if(best.empty()||s<best)best=s;}}while(next_permutation(p.begin(),p.end()));return best;}
int main(int c,char**a){
 // key of a labelled small system -> class
 auto key=[](const R&x){long k=0;for(auto r:x){rotate(r.begin(),min_element(r.begin(),r.end()),r.end());for(int u:r)k=k*5+u;}return k;};
 map<long,string> memo4,memo5; map<string,long> c4,c5; 
 ifstream in(a[1]);string l;long N=0,all=0;
 while(getline(in,l)){istringstream is(l);R x;string w;while(is>>w){vector<int>r;for(char ch:w)r.push_back(ch=='A'?10:ch-'0');x.push_back(r);}int n=x.size();N++;
  for(int k=4;k<=5;k++){vector<int>b(n);fill(b.begin(),b.begin()+k,1);do{vector<int>s;for(int i=0;i<n;i++)if(b[i])s.push_back(i);R y=sub(x,s);long q=key(y);auto&m=k==4?memo4:memo5;auto it=m.find(q);if(it==m.end())it=m.emplace(q,canon(y)).first;(k==4?c4:c5)[it->second]++;all++;}while(prev_permutation(b.begin(),b.end()));}}
 cout<<"systems "<<N<<"\n";for(auto&[s,k]:c4)cout<<"4-type "<<s<<" "<<k<<"\n";
 for(auto&[s,k]:c5){R x(5);for(int i=0;i<5;i++)for(int j=0;j<4;j++)x[i].push_back(s[4*i+j]-'0');map<string,int>t;for(int d=0;d<5;d++){vector<int>q;for(int i=0;i<5;i++)if(i!=d)q.push_back(i);t[canon(sub(x,q))]++;}cout<<"5-type "<<s<<" count "<<k<<" 4-types:";for(auto&[u,v]:t)cout<<" "<<u<<"x"<<v;cout<<"\n";}
 // all five-point systems whose 4-subsets use only the 4-types seen
 set<string> five;R x(5);vector<int> o[5];for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=j)o[i].push_back(j);
 function<void(int)>go=[&](int i){if(i==5){for(int d=0;d<5;d++){vector<int>q;for(int j=0;j<5;j++)if(j!=d)q.push_back(j);if(!c4.count(canon(sub(x,q))))return;}five.insert(canon(x));return;}auto r=o[i];do{x[i]=r;go(i+1);}while(next_permutation(r.begin()+1,r.end()));};go(0);
 cout<<"5-point classes with only those 4-types: "<<five.size()<<"\n";for(auto&s:five)cout<<s<<(c5.count(s)?" seen":" NOT seen")<<"\n";}
