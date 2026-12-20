#include<bits/stdc++.h>
using namespace std;
using P=pair<int,int>;
using U=uint64_t;
P rot(P a){return {-a.second,a.first+a.second};}
P refl(P a){return {a.first+a.second,-a.second};}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 constexpr int R=4;
 vector<P> p;map<P,int> idx;
 for(int r=1;r<=R;r++)for(int d=0;d<6;d++)for(int q=0;q<r;q++){
 P a={r-q,q};for(int i=0;i<d;i++)a=rot(a);
 idx[a]=p.size();p.push_back(a);}
 cerr<<"points "<<p.size()<<endl;
 assert(p.size()<=63);
 U dest[12][64]={};int block[12];
 for(int i=0;i<12;i++){
 P dir={1,0};for(int j=0;j<i/2;j++)dir=rot(dir);block[i]=idx.at(dir);
 for(int j=0;j<int(p.size());j++){
 auto a=p[j];for(int k=i/2;k<6;k++)a=rot(a);--a.first;
 if(i%2)a=refl(a);
 if(idx.count(a))dest[i][j]=1ULL<<idx[a];
 }}
 unordered_map<U,int> index;vector<U> mem{0};vector<array<int,9>> A(1);
 auto add=[&](U a){int k=index.size()+1;auto it=index.emplace(a,k);
 if(it.second)mem.push_back(a);
 return it.first->second;};
 U base=1ULL<<idx.at({-1,0});add(base);
 for(size_t k=1;k<mem.size();k++){
 U a=mem[k];array<int,9> row{};int t=0;
 for(int i=0;i<12;i++){
 if(i==4||i==6||i==7||(a>>block[i]&1))continue;
 U b=base;
 for(U m=a;m;m&=m-1)b|=dest[i][__builtin_ctzll(m)];
 row[t++]=add(b);}
 A.push_back(row);}
 cerr<<A.size()-1<<" states"<<endl;
 int N=A.size();
 // Edges to one-site deletions that keep the back site.
 vector<vector<int>> level(64),sub(N);
 for(int i=1;i<N;i++){
 U a=mem[i];level[__builtin_popcountll(a)].push_back(i);
 for(U m=a^base;m;m&=m-1){
 auto it=index.find(a^(m&-m));if(it!=index.end())sub[i].push_back(it->second);}
 if(i>1&&sub[i].empty())sub[i].push_back(1);}
 index.clear();index.rehash(0);
 vector<double> v(N,1),w=v,u=v,h=v;
 v[0]=w[0]=0;
 vector<int> keep(N,1),act(N),alt(N),active(N-1);
 iota(active.begin(),active.end(),1);
 vector<int> needed(N);
 for(int round=0;round<100;round++){
 // compute DAG only where needed
 fill(needed.begin(),needed.end(),0);
 for(int i:active)for(int c:A[i])needed[c]=1;
 for(int j=63;j>0;j--)for(int i:level[j])if(needed[i])for(int s:sub[i])needed[s]=1;
 vector<int> order;
 for(auto &l:level)for(int i:l)if(needed[i])order.push_back(i);
 vector<array<int,9>> B=A;
 // Between power steps choose the cheapest retained descendant per set.
 for(int q=0;q<45;q++){
 if(q<3||q==7||q==14||q==30||q==44){
 for(int i:order){
 int s=1;
 for(int j:sub[i])if(v[act[j]]<v[s])s=act[j];
 alt[i]=s;act[i]=keep[i]&&v[i]<=v[s]?i:s;}
 for(int i:active)for(int j=0;j<9;j++)B[i][j]=act[A[i][j]];
 }
 double hi=0;
 for(int i:active){
 double s=0;for(int j:B[i])s+=v[j];
 hi=max(hi,s/v[i]);w[i]=max(s,1.e-21);}
 double den=w[1];for(int i:active)w[i]/=den;
 swap(v,w);
 if(q==44)cerr<<active.size()<<" states "<<order.size()<<" dag "<<setprecision(12)<<sqrt(hi)<<" "<<sqrt(den)<<endl;}
 if(active.size()==3447){
 ofstream out(argv[1]);
 for(int i:active){
 out<<i<<" "<<mem[i]<<" "<<setprecision(17)<<v[i];
 for(int s:B[i])out<<" "<<s;
 out<<'\n';}}
 if(active.size()<=3447)break;
 // Estimate importance w.r.t. root
 fill(u.begin(),u.end(),0);u[1]=1;
 for(int q=0;q<44;q++){
 for(int i:active)h[i]=0;
 for(int i:active)for(int s:B[i])h[s]+=u[i]/7.8;
 h[1]+=.001;
 swap(u,h);}
 vector<pair<double,int>> score;
 for(int i:active)if(i>1)score.emplace_back(u[i]*max(0.,v[alt[i]]-v[i]),i);
 sort(score.begin(),score.end());
 int n=score.size()*(active.size()>40000?.32:.12)+1;
 for(int k=0;k<n;k++)keep[score[k].second]=0;
 active.erase(remove_if(active.begin(),active.end(),[&](int i){return !keep[i];}),active.end());
 }
}
