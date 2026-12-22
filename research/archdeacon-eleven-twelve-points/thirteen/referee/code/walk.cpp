// walk n seconds cap keepLE keepEvenAt out : annealed random walk by adjacent transpositions from the folded system. No tables used.
// keeps all classes with score<=keepLE and (even-five-set) classes with score==keepEvenAt.
#include "sys.hpp"
static Sys fold(int n){Sys x;x.n=n;for(int v=0;v<n;v++){vector<int>a,b;for(int j=1;j<n;j++){int o=(v+j)%n;((v+o)%n<n/2?a:b).push_back(o);}reverse(b.begin(),b.end());a.insert(a.end(),b.begin(),b.end());for(int j=0;j<n-1;j++)x.r[v][j]=a[j];}return x;}
int main(int c,char**v){int n=atoi(v[1]);double sec=atof(v[2]);int cap=atoi(v[3]),le=atoi(v[4]),ev=atoi(v[5]);unordered_map<Key,array<int,2>,KH>all;double t0=omp_get_wtime();atomic<long>steps{0};int best=999;
#pragma omp parallel
{mt19937_64 r(977+omp_get_thread_num());unordered_map<Key,array<int,2>,KH>h;long st=0;int lb=999; while(omp_get_wtime()-t0<sec){Sys x=fold(n);int s=score(x);double temp=0.4+0.25*(r()%6);int hot=r()%60;
 for(int it=0;it<20000&&omp_get_wtime()-t0<sec;it++,st++){Sys y=x;int m=1+(r()%4==0);for(int q=0;q<m;q++){int w=r()%n,j=r()%(n-1),k=(j+1)%(n-1);swap(y.r[w][j],y.r[w][k]);
   if(r()%2){int a=y.r[w][j],b=y.r[w][k];(void)b;int u=r()%2?a:b;int z=r()%(n-1),zz=(z+1)%(n-1);swap(y.r[u][z],y.r[u][zz]);}}
  int e=score(y);int lim=it<hot?cap+25:max(cap,s);if(e<=lim&&(e<=s||exp((s-e)/temp)*(double)UINT64_MAX>(double)r()||it<hot)){x=y;s=e;lb=min(lb,s);bool z;if(s<=le||s==ev){score(x,nullptr,&z);if(s<=le||z)h[canon(x)]={s,z};}}}}
#pragma omp critical
 {steps+=st;best=min(best,lb);for(auto&k:h)all.insert(k);}}
 map<pair<int,int>,long>g;ofstream o(v[6]);for(auto&k:all){g[{k.second[0],k.second[1]}]++;o<<k.second[0]<<' '<<k.second[1]<<" 0 "<<str(unkey(k.first,n))<<"\n";}printf("n %d steps %ld lowest score met %d classes %zu\n",n,(long)steps,best,all.size());for(auto&k:g)printf("  %d %s %ld\n",k.first.first,k.first.second?"even5":"allodd",k.second);}
