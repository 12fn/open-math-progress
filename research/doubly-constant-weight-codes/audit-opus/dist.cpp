// Referee's own check of ../certs: real Hamming distance over every pair of words,
// plus size, range, weight. Built from the definition only.
#include <bits/stdc++.h>
using namespace std;
int main(){
  int rows[]={23,27,31,35,39,45,47,53,55,57,59,65,67,165,175,191};
  vector<array<int,2>> P; for(int v:rows) for(int s=v;s<=2*v-1;s++) if(s&1) P.push_back({v,s});
  long tot=0; int bad=0; map<int,array<long,3>> per; long long pairs=0; map<int,long long> hist;
  #pragma omp parallel for schedule(dynamic) num_threads(6)
  for(size_t k=0;k<P.size();k++){ auto [v,s]=P[k];
    ifstream f("../certs/double"+to_string(v)+"-"+to_string(s)+".txt"); string line; vector<array<int,4>> W; bool ok=(bool)f;
    while(getline(f,line)){ istringstream is(line); array<int,4>w; string ex; if(!(is>>w[0]>>w[1]>>w[2]>>w[3])||(is>>ex)){ok=false;break;}
      if(min(w[0],w[1])<0||max(w[0],w[1])>=v||min(w[2],w[3])<0||max(w[2],w[3])>=s||w[0]==w[1]||w[2]==w[3]) ok=false;
      W.push_back({w[0],w[1],v+w[2],v+w[3]}); }
    long target=(long)s*(v-1)/4; if((long)W.size()!=target) ok=false;
    int mind=99; long long h[9]={0};
    if(ok){ vector<unsigned char> m(v+s,0);
      for(size_t a=0;a<W.size();a++){ for(int x:W[a]) m[x]=1; 
        for(size_t b=a+1;b<W.size();b++){ int c=m[W[b][0]]+m[W[b][1]]+m[W[b][2]]+m[W[b][3]]; h[8-2*c]++; }
        for(int x:W[a]) m[x]=0; }
      for(int d=0;d<9;d++) if(h[d]){mind=d;break;} if(mind<6) ok=false; }
    #pragma omp critical
    { if(!ok){bad++; printf("BAD %d %d size %zu target %ld mind %d\n",v,s,W.size(),target,mind);} tot+=W.size(); per[v][0]++; per[v][1]+=W.size(); pairs+=(long long)W.size()*(W.size()-1)/2; for(int d=0;d<9;d++) if(h[d]) hist[d]+=h[d]; }
  }
  for(auto&[v,x]:per) printf("v=%d codes=%ld words=%ld\n",v,x[0],x[1]);
  printf("codes %zu words %ld word-pairs %lld bad %d\n",P.size(),tot,pairs,bad); for(auto&[d,c]:hist) printf("distance %d: %lld\n",d,c);
}
