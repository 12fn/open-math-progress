// Referee's own enumeration for the claim at 19. Uses ALL ten layer pairs, item = (layer pair, difference), min-options branching.
#include <bits/stdc++.h>
using namespace std; typedef array<int,5> V;
int W[95][94],cap0[95]; int need_[190]; int item(int j,int k,int d){static int id[5][5];static bool in=false;if(!in){int c=0;for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)id[a][b]=c++;in=true;}return id[j][k]*19+d;}
struct O{vector<V> vs; vector<pair<int,int>> it;}; vector<O> op;
vector<int> ch; long total=0,f3=0,placed=0,nodes=0; vector<vector<V>> sols;
typedef bitset<8500> B; B has[190][4]; // has[i][c] = orbits using item i more than c times
bool row(const vector<V>&s,unsigned used,int*cap){ if(used==(1u<<18)-1)return true; int best=99,bi=-1;vector<int> bt;
 for(int i=0;i<18;i++)if(!(used>>i&1)){vector<int>t;for(int a=0;a<19;a++){bool g=true;for(int j=0;j<5;j++)if(!cap[19*j+(s[i][j]+a)%19])g=false;if(g)t.push_back(a);}if((int)t.size()<best){best=t.size();bi=i;bt=t;}}
 for(int a:bt){for(int j=0;j<5;j++)cap[19*j+(s[bi][j]+a)%19]--;bool r=row(s,used|1u<<bi,cap);for(int j=0;j<5;j++)cap[19*j+(s[bi][j]+a)%19]++;if(r)return true;}return false;}
void go(B live){nodes++; int bi=-1;size_t bc=1e9;
 for(int i=0;i<190;i++)if(need_[i]){size_t c=(live&has[i][0]).count();if(c<bc){bc=c;bi=i;}if(!c)return;}
 if(bi<0){vector<V>s;int fx=0;for(int o:ch){for(auto&v:op[o].vs)s.push_back(v);fx+=op[o].vs.size()==1;}if(s.size()!=18){puts("BAD");exit(1);}total++;f3+=fx==3;sort(s.begin(),s.end());sols.push_back(s);int cap[95];copy(cap0,cap0+95,cap);if(row(s,0,cap))placed++;return;}
 B c=live&has[bi][0];
 for(size_t o=c._Find_first();o<c.size();o=c._Find_next(o)){live.reset(o);B n=live;for(auto&p:op[o].it){int&q=need_[p.first];q-=p.second;if(q<3)n&=~has[p.first][q];}ch.push_back(o);go(n);ch.pop_back();for(auto&p:op[o].it)need_[p.first]+=p.second;}}
int main(int c,char**a){ifstream f(a[1]);for(auto&r:W)for(int&x:r)f>>x;set<V> old;
 for(int i=0;i<95;i++){cap0[i]=5;for(int t=0;t<76;t++)cap0[i]-=W[i][t]==0;}
 for(int t=0;t<76;t++)for(int r=0;r<19;r++){V v;int m=0;for(int i=0;i<95;i++)if(W[i][t]==r){v[i/19]=i%19;m|=1<<(i/19);}if(m==31){int z=v[4];for(int&x:v)x=(x-z+19)%19;old.insert(v);}}
 for(int j=0;j<5;j++)for(int k=j+1;k<5;k++)for(int d=0;d<19;d++)for(int x=0;x<19;x++){int n=4;for(int t=0;t<76;t++)n-=W[19*j+x][t]==W[19*k+(x+d)%19][t];int&q=need_[item(j,k,d)];if(x&&q!=n){puts("noninvariant");return 1;}q=n;}
 int s=0;for(int i:need_)s+=i;printf("deficit total %d (want 180), old transversal vectors %zu\n",s,old.size());
 set<V> seen;V v{};for(v[0]=0;v[0]<19;v[0]++)for(v[1]=0;v[1]<19;v[1]++)for(v[2]=0;v[2]<19;v[2]++)for(v[3]=0;v[3]<19;v[3]++){v[4]=0;if(seen.count(v))continue;vector<V> orb;V w=v;do{orb.push_back(w);seen.insert(w);w=V{7*w[0]%19,7*w[3]%19,7*w[1]%19,7*w[2]%19,0};}while(w!=v);
  bool bad=false;map<int,int>m;for(auto&u:orb){bad|=old.count(u);for(int j=0;j<5;j++)for(int k=j+1;k<5;k++)m[item(j,k,(u[k]-u[j]+19)%19)]++;}for(auto&p:m)bad|=p.second>need_[p.first];if(bad)continue;op.push_back({orb,{m.begin(),m.end()}});}
 for(size_t o=0;o<op.size();o++)for(auto&p:op[o].it)for(int c=0;c<p.second;c++)has[p.first][c].set(o);if(op.size()>8500)return 2;B all;for(size_t o=0;o<op.size();o++)all.set(o);printf("%zu candidate orbits\n",op.size());fflush(stdout);go(all);
 set<vector<V>> S(sols.begin(),sols.end());printf("completions %ld (distinct %zu), with three singletons %ld, with a row-zero placement %ld, nodes %ld\n",total,S.size(),f3,placed,nodes);
 set<vector<V>> T;ifstream g(a[2]);string l;while(getline(g,l)){istringstream q(l);vector<V> z(18);for(auto&u:z)for(int&x:u)q>>x;sort(z.begin(),z.end());T.insert(z);}printf("saved list %zu equal %d\n",T.size(),S==T);}
