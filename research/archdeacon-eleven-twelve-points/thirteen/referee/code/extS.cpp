// extS parents.txt count seed T out [maxparentscore] [seconds] : every child of score<=T of randomly chosen parents. Lines: score even5 parentscore rows
#include "ext.hpp"
int main(int c,char**v){ onlyMin=getenv("MIN")!=nullptr; long cnt=atol(v[2]); mt19937_64 r(atoll(v[3])); int T=atoi(v[4]); int mp=c>6?atoi(v[6]):999; double lim=c>7?atof(v[7]):1e9; 
 ifstream in(v[1]); in.seekg(0,ios::end); long size=in.tellg(); in.seekg(0); string L; getline(in,L); long w=L.size()+1,N=size/w; vector<Sys>P; set<long>used; while((long)P.size()<min(cnt,N)&&(long)used.size()<N){ long i=cnt>=N?(long)used.size():(long)(r()%N); if(!used.insert(i).second)continue; in.seekg(i*w); getline(in,L); Sys x; parse(L,x); if(score(x)<=mp)P.push_back(x); }
 unordered_map<Key,array<int,3>,KH> all; map<int,long> perpar; long doneP=0; double t0=omp_get_wtime(); 
#pragma omp parallel for schedule(dynamic,1)
 for(size_t i=0;i<P.size();i++){ if(omp_get_wtime()-t0>lim)continue; int b=score(P[i]); vector<pair<Key,array<int,3>>>o; extend(P[i],T-b,[&](const Sys&X,int f){ bool e; int s=score(X,nullptr,&e); if(s!=b+f)abort(); o.push_back({canon(X),{s,(int)e,b}}); });
#pragma omp critical
  { doneP++; perpar[b]++; for(auto&k:o)all.insert(k);} }
 int n=P[0].n+1; map<pair<int,int>,long>h; ofstream o(v[5]); for(auto&k:all){h[{k.second[0],k.second[1]}]++; o<<k.second[0]<<' '<<k.second[1]<<' '<<k.second[2]<<' '<<str(unkey(k.first,n))<<"\n";}
 printf("order %d T %d parents done %ld (",n,T,doneP); for(auto&k:perpar)printf(" %d:%ld",k.first,k.second); printf(" ) children %zu in %.1fs\n",all.size(),omp_get_wtime()-t0); for(auto&k:h)printf("  score %d %s: %ld\n",k.first.first,k.first.second?"even5":"allodd",k.second); }
