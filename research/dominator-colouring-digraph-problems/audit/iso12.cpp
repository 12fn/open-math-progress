#include "canon.h"
// order 12, isolation number 4: H (order 9, iota 3) + star x;y1,y2 with every possible cross adjacency (BG Lemma 13 reduction)
int main(){ vector<G>H; ifstream f("iso9.out"); string l; while(getline(f,l)){auto p=l.find("adj");if(p==string::npos)continue;stringstream s(l.substr(p+3));G g;string t;while(s>>t)g.push_back(stoi(t,0,16));H.push_back(g);} printf("H %zu\n",H.size());
 vector<array<int,3>>T;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)for(int k=j+1;k<12;k++)T.push_back({i,j,k});
 map<string,G>M; long surv=0,tot=0;
 for(auto&h:H) for(int e=0;e<2;e++) for(int nx=0;nx<512;nx++) for(int a=0;a<512;a++){ vector<int>o(T.size());iota(o.begin(),o.end(),0);
  for(int b=0;b<=a;b++){ if(!(nx|a|b))continue; tot++; int N[12];for(int v=0;v<9;v++)N[v]=h[v]|(nx>>v&1)<<9|(a>>v&1)<<10|(b>>v&1)<<11; N[9]=nx|3<<10;N[10]=a|1<<9|e<<11;N[11]=b|1<<9|e<<10;
   bool iso=false; for(size_t q=0;q<o.size();q++){auto&t=T[o[q]];int C=N[t[0]]|N[t[1]]|N[t[2]]|1<<t[0]|1<<t[1]|1<<t[2];int R=4095&~C;bool ok=true;for(int r=R;r;r&=r-1)if(N[__builtin_ctz(r)]&R){ok=false;break;} if(ok){iso=true;if(q)swap(o[q],o[q/2]);break;}}
   if(!iso){surv++;G g(N,N+12);M.emplace(canon(g),g);}}}
 printf("candidates %ld survivors %ld classes %zu\n",tot,surv,M.size());
 // family G at order 12
 map<string,G>F; auto add=[&](int k,int base,vector<int>pend,vector<int>att){ int n=0;vector<int>hk;for(int i=0;i<k;i++){hk.push_back(n);n+=pend[i]+1;}if(n!=12)return;G g(12,0);auto E=[&](int u,int v){g[u]|=1<<v;g[v]|=1<<u;};int id=0;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if(base>>id++&1)E(hk[i],hk[j]);
  for(int i=0;i<k;i++){int s=hk[i]+1;if(pend[i]==2)E(s,s+1);else for(int j=0;j<5;j++)E(s+j,s+(j+1)%5);for(int j=0;j<pend[i];j++)if(att[i]>>j&1)E(hk[i],s+j);}
  int r=1,o=0;while(r!=o){o=r;for(int v=0;v<12;v++)if(r>>v&1)r|=g[v];}if(r==4095)F.emplace(canon(g),g);};
 int A2[]={1,3},A5[]={1,3,5,7};
 for(int b=0;b<64;b++)for(int t=0;t<16;t++)add(4,b,{2,2,2,2},{A2[t&1],A2[t>>1&1],A2[t>>2&1],A2[t>>3]});
 for(int b=0;b<8;b++)for(int t=0;t<4;t++)for(int u:A5)add(3,b,{2,2,5},{A2[t&1],A2[t>>1],u});
 for(int u:A5)for(int v:A5)add(2,1,{5,5},{u,v});
 int miss=0;for(auto&k:F)if(!M.count(k.first))miss++; printf("family G order 12: %zu, missing from enumeration %d, exceptional %zu\n",F.size(),miss,M.size()-F.size()+miss);
 // exceptional drawing: two pentagon halves C,B,A,A,B with twin C, square of Cs, two optional edges
 set<string>X;for(int d=0;d<4;d++){G g(12,0);auto E=[&](int u,int v){g[u]|=1<<v;g[v]|=1<<u;};for(int s=0;s<12;s+=6){E(s,s+2);E(s,s+3);E(s+1,s+2);E(s+1,s+3);E(s+2,s+4);E(s+3,s+5);E(s+4,s+5);if(d>>(s/6)&1)E(s,s+1);}E(0,6);E(1,7);X.insert(canon(g));}
 int hit=0;for(auto&x:X)if(M.count(x)&&!F.count(x))hit++;printf("figure-2 order-12 graphs %zu, found as exceptional %d\n",X.size(),hit);
 // bound (3): m-chi<=3 via msolve on partitions with at most chi+3 blocks = direct search over k-colourings
 int bad=0;map<int,int>hh;for(auto&kv:M){G&g=kv.second;int chi=0,got=0;for(int k=1;k<=12&&!got;k++){vector<int>b;function<bool(int)>f=[&](int v){if(v==12){if((int)b.size()!=k)return false;if(!chi)chi=k;return msolve(12,g.data(),b);}for(size_t i=0;i<b.size();i++)if(!(b[i]&g[v])){b[i]|=1<<v;if(f(v+1))return true;b[i]&=~(1<<v);}if((int)b.size()<k){b.push_back(1<<v);if(f(v+1))return true;b.pop_back();}return false;};if(f(0))got=k;}hh[got-chi]++;if(got-chi>3)bad++;}
 printf("bound (3) violations %d;",bad);for(auto&x:hh)printf(" m-chi=%d x%d",x.first,x.second);puts("");
}
