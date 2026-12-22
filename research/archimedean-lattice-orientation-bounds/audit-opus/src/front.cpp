// Referee code: A(G)=T(G;1,0) of a layered graph by a generic frontier DP
// (edge by edge deletion/contraction on set partitions, no look-ahead pruning in mode 0).
// usage: front N mode ; stdin: n m, then edges "i j d" (j=-1 means common root)
// mode 0: exact A for N layers.  mode 1: Collatz-Wielandt min/max growth per layer after N layers.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u128;
string str(u128 x){string s;do{s+=char('0'+int(x%10));x/=10;}while(x);reverse(s.begin(),s.end());return s;}
template<class V> struct Run{
 int n;vector<array<int,3>> E;bool prune; vector<int> fr; unordered_map<string,V> S;
 static void canon(string&s){char m[128];memset(m,-1,128);char c=0;for(auto&x:s){if(m[(int)x]<0)m[(int)x]=c++;x=m[(int)x];}}
 int pos(int v){for(size_t k=0;k<fr.size();k++)if(fr[k]==v)return k;
    fr.push_back(v);unordered_map<string,V>T;T.reserve(S.size()*2);
    for(auto&[s,x]:S){string z=s;char mx=-1;for(char c:s)mx=max(mx,c);z+=char(mx+1);T[z]+=x;}S.swap(T);return (int)fr.size()-1;}
 bool root(){for(auto&e:E)if(e[1]<0)return true;return false;}
 void init(){S.clear();fr.clear();S[""]=V(1);if(root())pos(-1);}
 void layer(int t,bool last){
   for(int i=0;i<n;i++){int v=t*n+i;pos(v);vector<int> nb;
    for(auto&e:E){if(e[1]<0){if(e[0]==i)nb.push_back(-1);continue;}
      if(e[2]==0){if(e[0]==i&&e[1]>i)nb.push_back(t*n+e[1]);if(e[1]==i&&e[0]>i)nb.push_back(t*n+e[0]);}
      else if(e[0]==i&&!last)nb.push_back((t+1)*n+e[1]);}
    for(int u:nb){int b=pos(u),a=pos(v);unordered_map<string,V>T;T.reserve(S.size()*2);
      for(auto&[s,x]:S){if(s[a]==s[b])continue;T[s]+=x;string z=s;char ca=s[a],cb=s[b];for(auto&c:z)if(c==ca)c=cb;canon(z);T[z]+=x;}
      S.swap(T);}
    bool fin=last&&i==n-1;int a=pos(v);unordered_map<string,V>T;T.reserve(S.size()*2);
    for(auto&[s,x]:S){if(fin){bool one=true;for(char c:s)one&=(c==0);if(one)T[""]+=x;continue;}
      if(count(s.begin(),s.end(),s[a])==1)continue;string z=s;z.erase(a,1);canon(z);T[z]+=x;}
    S.swap(T);fr.erase(fr.begin()+a);
    if(prune&&!fin){vector<pair<int,int>>pe;
      auto f=[&](int w){for(size_t k=0;k<fr.size();k++)if(fr[k]==w)return(int)k;return -1;};
      for(auto&e:E)for(int tt=t;tt<=t+1;tt++){int A=f(tt*n+e[0]),B=e[1]<0?f(-1):f((tt+e[2])*n+e[1]);if(A>=0&&B>=0)pe.push_back({A,B});}
      for(auto it=S.begin();it!=S.end();){bool k=false;for(auto&[A,B]:pe)if(it->first[A]==it->first[B]){k=true;break;}if(k)it=S.erase(it);else ++it;}}
   }}
};
int main(int c,char**v){int N=atoi(v[1]),mode=atoi(v[2]);int n,m;cin>>n>>m;vector<array<int,3>>E(m);for(auto&e:E)cin>>e[0]>>e[1]>>e[2];
 if(mode==0||mode==2){Run<u128>R{n,E,mode==2};R.init();for(int t=0;t<N;t++)R.layer(t,t==N-1);cout<<str(R.S.count("")?R.S[""]:0)<<"\n";return 0;}
 Run<double>R{n,E,true};R.init();
 // normalise every layer; keep the frontier in a fixed order so states are comparable
 auto norm=[&](int t){ // reorder frontier: all sites of layer t+1 then root
   for(int i=0;i<n;i++)R.pos((t+1)*n+i);
   vector<int> want;for(int i=0;i<n;i++)want.push_back((t+1)*n+i);if(R.root())want.push_back(-1);
   vector<int>p;for(int w:want)p.push_back(R.pos(w));
   unordered_map<string,double>T;for(auto&[s,x]:R.S){string z;for(int q:p)z+=s[q];R.canon(z);T[z]+=x;}R.S.swap(T);R.fr=want;};
 unordered_map<string,double> old;double lo=0,hi=0;size_t sz=0;
 for(int t=0;t<N;t++){R.layer(t,false);norm(t);lo=1e300;hi=0;
   for(auto&[s,x]:R.S){auto it=old.find(s);double r=it==old.end()?1e300:x/it->second;lo=min(lo,r);hi=max(hi,r);}
   double mx=0;for(auto&[s,x]:R.S)mx=max(mx,x);sz=R.S.size();for(auto&[s,x]:R.S)x/=mx;old=R.S;
   if(t>5&&hi-lo<1e-9*hi)break;}
 cout<<setprecision(14)<<sz<<" "<<lo<<" "<<hi<<"\n";
}
