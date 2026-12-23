// usage: arc t cp k lo hi log
// Single circles from the design with k groups of size t (cp=1: one more point lying in every group) after deleting a set X of points
// such that every block and every group circle keeps at least 17 points. X avoids groups 0 to 5 and all letters used in cuts.
// A circle is logged only after count has accepted it. Line: n t cp k X seed   (X as a list group:label)
#include "td.hpp"
#include <ctime>
int main(int c,char**v){int t=atoi(v[1]),cp=atoi(v[2]),k=atoi(v[3]),lo=atoi(v[4]),hi=atoi(v[5]);const char*lg=v[6];
 Seeds S;S.load(file("rows.txt").c_str());GF F=makeGF(t);TD T(F,S);map<int,Coll>K;for(auto&z:S.B){Coll C;C.g=z.first;C.w.push_back(z.second);K[z.first]=C;}
 int N=k*t+cp;set<int> todo;for(int n=lo;n<=hi;n++)todo.insert(n);mt19937 R(12345);
 for(int seed=1;seed<400&&todo.size();seed++){T.del.clear();VI cc(k,1);Plan L=T.plan(k,0,cc,seed,17,k);if(!L.ok)continue;
  vector<set<int>> core(k);for(auto&C:L.cut){if(C.kind==1)for(int x:C.w)core[C.b].insert(x);else for(int z=0;z<6;z++)core[C.w[z]].insert(T.lab(L.dir[C.w[z]],C.b));}
  struct P{int g,h;};vector<P> A;for(int g=6;g<k;g++)for(int h=0;h<t;h++)if(!core[g].count(h))A.push_back({g,h});
  int lb=k-17,lg_=t+cp-17,need=N-*todo.begin();if(lb<1||lg_<1)return 1;vector<P> best;
  auto grow=[&](vector<P> O){vector<int> cb(t*t,0),cg(k,0);vector<P> X;for(auto&p:O){if(cg[p.g]>=lg_)continue;bool ok=true;vector<int> bl;for(int y=0;y<t;y++){int b;if(L.dir[p.g]==t)b=y+t*p.h;else b=F.sub(p.h,F.mul(L.dir[p.g],y))+t*y;bl.push_back(b);if(cb[b]>=lb){ok=false;break;}}if(!ok)continue;for(int b:bl)cb[b]++;cg[p.g]++;X.push_back(p);}return X;};
  double t0=clock();for(int z=0;z<20000&&(int)best.size()<need&&clock()-t0<5*CLOCKS_PER_SEC;z++){shuffle(A.begin(),A.end(),R);auto X=grow(A);if(X.size()>best.size())best=X;}
  if((int)best.size()<need&&lb==2){ // conics in the coordinates [1:s:h], [0:1:h]
    vector<P> cur;long tried=0;for(long z=0;z<(long)t*t*t*t*t;z++){int q[6];long w=z;for(int i=0;i<5;i++){q[i]=w%t;w/=t;}q[5]=1; // a s^2+b s h+c s+d+e h + h^2
      int hit=0;cur.clear();for(auto&p:A){int s=L.dir[p.g],e;int h2=F.mul(p.h,p.h);if(s==t)e=F.add(F.add(q[0],F.mul(q[1],p.h)),h2);else e=F.add(F.add(F.add(F.mul(q[0],F.mul(s,s)),F.mul(q[1],F.mul(s,p.h))),F.add(F.mul(q[2],s),q[3])),F.add(F.mul(q[4],p.h),h2));if(!e){hit++;cur.push_back(p);}}
      if(hit>(int)best.size()){auto X=grow(cur);if(X.size()<12)continue;vector<P> o=X;shuffle(A.begin(),A.end(),R);for(auto&p:A)o.push_back(p);
        {set<pair<int,int>> sn;vector<P> o2;for(auto&p:o)if(sn.insert({p.g,p.h}).second)o2.push_back(p);X=grow(o2);} if(X.size()>best.size())best=X;if((int)best.size()>=need)break;}}}
  fprintf(stderr,"seed %d best %zu need %d (%.0fs)\n",seed,best.size(),need,(clock()-t0)/CLOCKS_PER_SEC);
  for(int m=best.size();m>=1;m--){int n=N-m;if(!todo.count(n))continue;T.del.assign(k,vector<char>(t,0));vector<int> sz(k,t+cp);for(int i=0;i<m;i++){T.del[best[i].g][best[i].h]=1;sz[best[i].g]--;}T.delC.clear();for(int g=0;g<k;g++)T.delC.push_back(&K.at(sz[g]));
    vector<int> w;int nn;vector<const Coll*> ep;if(!T.build(L,K.at(t+cp),ep,0,w,nn,cp)||nn!=n){fprintf(stderr,"build fail %d\n",n);continue;}
    if(!counted(n,w)){fprintf(stderr,"COUNT FAIL %d\n",n);return 1;}
    FILE*h=fopen(lg,"a");fprintf(h,"%d %d %d %d ",n,t,cp,k);for(int i=0;i<m;i++)fprintf(h,"%s%d:%d",i?",":"",best[i].g,best[i].h);fprintf(h," %d\n",seed);fclose(h);todo.erase(n);}}
 for(int n:todo)fprintf(stderr,"missing %d\n",n);}
