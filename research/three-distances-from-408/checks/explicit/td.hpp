// Builds one circle of order n = a*t + (sum of e extra group sizes) + m (one-point groups) from a truncated transversal design over F_t.
// Nothing here is trusted: every finished circle goes to the separate program count.
// Environment: CHECKS = folder with rows.txt and explicit/, COUNT = the compiled program count, SAVE = folder for the finished circles (optional).
#pragma once
#include "sw.hpp"
#include <cstring>
#include <cstdarg>
inline string env(const char*k,const char*d){const char*v=getenv(k);return v?v:d;}
inline string file(const string&f){return env("CHECKS","..")+"/"+f;}
// passes the word to count; true if it is one circle with every pair once at distances 1, 2, 3
inline bool counted(int n,const vector<int>&w){string buf;buf.reserve(w.size()*5);for(int x:w){buf+=to_string(x);buf+=' ';}buf+='\n';
  string cmd="'"+env("COUNT","./count")+"' "+to_string(n)+" 1 > /dev/null";FILE*p=popen(cmd.c_str(),"w");if(!p)return false;fwrite(buf.data(),1,buf.size(),p);if(pclose(p))return false;
  string dir=env("SAVE","");if(dir.size()){FILE*h=fopen((dir+"/"+to_string(n)+".txt").c_str(),"w");assert(h);fwrite(buf.data(),1,buf.size(),h);fclose(h);}
  return true;}
typedef vector<uint16_t> Word; // letters
struct Coll{int g; vector<Word> w;}; // collection on g letters
struct Seeds{ // developed rows
  map<int,Word> B; map<int,vector<Word>> A; // B: first row of each order, A: all rows and their reverses
  void load(const char*f){FILE*h=fopen(f,"r");assert(h);char*s=0;size_t z=0;while(getline(&s,&z,h)>0){VI r;char*p=s;while(1){char*e;long x=strtol(p,&e,10);if(e==p)break;r.push_back(x);p=e;}if(r.size()<3)continue;int v=r[0],m=v-1;assert((int)r.size()==v);Word w;for(int j=0;j<m;j++){w.push_back(m);for(int i=0;i<m;i++)w.push_back((r[1+i]+j)%m);}if(!B.count(v))B[v]=w;A[v].push_back(w);reverse(w.begin(),w.end());A[v].push_back(w);}free(s);fclose(h);}
};
struct PatFinder{ const Seeds&S; map<pair<int,int>,array<int,3>> memo;
  PatFinder(const Seeds&s):S(s){}
  // key: eq[i] in 0..5 = equals i-th letter of the first window, 6 = new
  array<int,3> find(int v,int key){auto it=memo.find({v,key});if(it!=memo.end())return it->second;
    int eq[6],x=key;for(int i=0;i<6;i++){eq[i]=x%7;x/=7;} array<int,3>r{-1,-1,-1};const auto&al=S.A.at(v);
    for(size_t h=0;h<al.size()&&r[0]<0;h++){const Word&w=al[h];int L=w.size();for(int i=0;i<v&&r[0]<0;i++){int a[6];bool d=true;for(int k=0;k<6;k++){a[k]=w[(i+k)%L];for(int l=0;l<k;l++)if(a[l]==a[k])d=false;}if(!d)continue;
      for(int j=6;j<=L-6;j++){bool ok=true;int b[6];for(int k=0;k<6&&ok;k++){b[k]=w[(i+j+k)%L];for(int l=0;l<k;l++)if(b[l]==b[k])ok=false;if(!ok)break;if(eq[k]<6){if(b[k]!=a[eq[k]])ok=false;}else for(int l=0;l<6;l++)if(b[k]==a[l])ok=false;}
        if(ok){r={i,(i+j)%L,(int)h};break;}}}}
    memo[{v,key}]=r;return r;}
};
// join permutation: directions d[0..5] finite; returns number of cycles, P empty if invalid
struct Join{ VI par; VI P; int cyc;};
inline int cycles(const VI&P){vector<char>z(P.size(),0);int c=0;for(size_t i=0;i<P.size();i++)if(!z[i]){c++;for(int j=i;!z[j];j=P[j])z[j]=1;}return c;}
// h(v)=delta v + phi(v).  odd q: phi = a v on squares and 0, b v on nonsquares. even q: phi = a v + c f(v), f a 0/1 function with f(v+c/a)=f(v)=f(v+c/(a+kap)).
inline bool joinTable(const GF&F,const int*d,int al,int be,int ga,int c1,int c2,const VI&phi,VI&P){int q=F.q;
  int de=F.sub(F.add(al,ga),be); int ku=F.sub(d[2],d[1]),kv=F.sub(d[1],d[0]),i3=F.inv(F.sub(d[5],d[4])),i5=F.inv(F.sub(d[4],d[3])),iy=F.inv(F.sub(d[5],d[3]));
  P.assign(q*q,0);
  for(int y=0;y<q;y++)for(int x=0;x<q;x++){int u=F.mul(ku,F.add(x,F.mul(d[0],y))),v=F.mul(kv,F.add(x,F.mul(d[2],y)));
    int U=F.add(F.add(F.mul(al,u),F.mul(be,v)),c1),V=F.add(F.add(F.mul(ga,u),F.add(F.mul(de,v),phi[v])),c2);
    int h3=F.mul(i3,U),h5=F.mul(i5,V),y2=F.mul(iy,F.sub(h5,h3));P[x+q*y]=F.sub(h3,F.mul(d[3],y2))+q*y2;}
  return true;}
inline bool joinOK(const GF&F,const int*d,const VI&P){int q=F.q;vector<char>s(q*q);
  for(int a=0;a<3;a++)for(int b=0;b<=a;b++){fill(s.begin(),s.end(),0);for(int k=0;k<q*q;k++){int l=F.add(k%q,F.mul(d[a],k/q)),p=P[k],r=F.add(p%q,F.mul(d[3+b],p/q));if(s[l*q+r]++)return false;}}return true;}
inline bool findJoin(const GF&F,const int*d,int want,unsigned seed,Join&J,long tries=2000000){mt19937 R(seed);int q=F.q;auto nz=[&]{return 1+(int)(R()%(q-1));};
  for(long n=0;n<tries;n++){int al=nz(),be=nz(),ga=nz(),c1=R()%q,c2=R()%q;if(al==be||F.add(al,ga)==0)continue;
    int de=F.sub(F.add(al,ga),be),kap=F.sub(de,F.mul(F.mul(ga,be),F.inv(al)));if(!kap)continue;VI phi(q);int a=nz();
    if(q&1){int b=nz();auto sq=[&](int x){return x&&F.lg[x]%2==0;};if(!sq(F.mul(a,b))||!sq(F.mul(F.add(a,kap),F.add(b,kap))))continue;
      for(int v=0;v<q;v++)phi[v]=F.mul(v==0||sq(v)?a:b,v);J.par={al,be,ga,a,b,c1,c2};}
    else {if(F.add(a,kap)==0)continue;int c=nz(),s1=F.dv(c,a),s2=F.dv(c,F.add(a,kap));VI f(q,-1);for(int v=0;v<q;v++)if(f[v]<0){int z=R()&1;f[v]=f[F.add(v,s1)]=f[F.add(v,s2)]=f[F.add(F.add(v,s1),s2)]=z;}
      for(int v=0;v<q;v++)phi[v]=F.add(F.mul(a,v),f[v]?c:0);J.par={al,be,ga,a,c,c1,c2};}
    joinTable(F,d,al,be,ga,c1,c2,phi,J.P);J.cyc=cycles(J.P);if(J.cyc!=want)continue;if(!joinOK(F,d,J.P)){fprintf(stderr,"join invalid\n");exit(1);}return true;}
  return false;}
inline VI dirOrder(const GF&F){ // small elements first, infinity at place 6
  int q=F.q;VI o;vector<char>u(q+1,0);auto ad=[&](int s){if(!u[s]){u[s]=1;o.push_back(s);if(F.p!=2&&o.size()==6){u[q]=1;o.push_back(q);}}};
  if(F.p==2){for(int i:{0,1,2,4,8,15})ad(i);for(int i=0;i<q;i++)ad(i);}
  else {int p=F.p;auto md=[&](int x){return ((x%p)+p)%p;};
    if(F.e==1){for(int h=1;(int)o.size()<q+1;h++)for(int b=1;b<=h;b++)for(int a=0;a<=h;a++)if(max(a,b)==h&&b%p){ad(F.dv(md(a),md(b)));ad(F.dv(md(-a),md(b)));}}
    else {for(int i=0;i<q;i++)ad(i);}}
  if(!u[q])o.push_back(q);
  return o;}
struct Cut{int kind; int b; int circ; array<int,6> w;}; // kind 0: block b, w=group indices ; kind 1: group b, circle circ, w=labels
struct Plan{ int t,a,e; VI dir; VI cc; Join J; vector<Cut> cut; VI im; bool ok; int foreign;};
struct TD{
  long rj[12]={0}; map<int,VI> dsets; void loadDirs(const char*f){FILE*h=fopen(f,"r");if(!h)return;char*s=0;size_t z=0;while(getline(&s,&z,h)>0){VI r;char*p=s;while(1){char*e;long x=strtol(p,&e,10);if(e==p)break;r.push_back(x);p=e;}if(r.size()>2&&r[0]==q){VI d(r.begin()+2,r.end());assert((int)d.size()==r[1]&&(int)set<int>(d.begin(),d.end()).size()==r[1]);dsets[r[1]]=d;}}fclose(h);} int effort=30; int catReps=40,catMax=60,catWant=20; long catLim=200000;
  const GF&F; const Seeds&S; PatFinder PF; int q; bool verbose=false;
  TD(const GF&f,const Seeds&s):F(f),S(s),PF(s),q(f.q){}
  int lab(int s,int k)const{int x=k%q,y=k/q;return s==q?y:F.add(x,F.mul(s,y));}
  int key(const array<int,6>&w){int k=0,m=1;for(int i=0;i<6;i++){k+=m*(w[i]<6?w[i]:6);m*=7;}return k;}
  bool patAll(const array<int,6>&w,int lo,int hi){int k=key(w);for(int v=lo;v<=hi;v++)if(PF.find(v,k)[0]<0)return false;return true;}
  // groups 0..a-1 full, a..a+e-1 partial (at least minp points). cc[i]: circles in the collection on group i. Blocks have between lo and hi letters.
  Plan plan(int a,int e,VI cc,unsigned seed,int lo,int hi,int minp=17){Plan L;L.t=q;L.a=a;L.e=e;L.cc=cc;L.ok=false;int k=a+e;assert(k<=q+1);if(dsets.count(k))L.dir=dsets[k];else L.dir=dirOrder(F);{mt19937 Z(seed*7919+a*101+e);auto&D=L.dir;shuffle(D.begin(),D.begin()+k,Z);int z=0;for(int i=0;i<k&&z<6;i++)if(D[i]!=q)swap(D[i],D[z++]);}
    int tot=0;for(int c:cc)tot+=c;int want=tot%2?2:1; if(q%2==0&&want==1){return L;}
    mt19937 R(seed);
    if(!findJoin(F,&L.dir[0],want,seed,L.J)){if(verbose)fprintf(stderr,"no join\n");return L;}if(verbose)fprintf(stderr,"join found\n");
    // list of requests
    vector<pair<int,int>> units;for(int c=0;c<2;c++)for(int i=0;i<k;i++)if(c<cc[i])units.push_back({i,c});
    // pair partial groups with full ones first
    vector<array<int,4>> req; // g0,c0,g1,c1 ; circle code 2 = second window of circle 0
    VI usedU(units.size(),0);
    vector<set<int>> own(k),forn(k); vector<char> blk(q*q,0);
    int B=q*q; VI cutOf(B,-1);
    vector<vector<int>> gc(k,VI()); // cuts on circle: index k*?
    map<pair<int,int>,VI> circCuts; // (group,circle)-> cuts
    int cyc=want; 
    // position of every block on its P-cycle, so that circles can be counted from the cuts alone
    VI cid(B),cps(B),clen;for(int i=0;i<B;i++)cid[i]=-1;for(int i=0;i<B;i++)if(cid[i]<0){int p=0;for(int j=i;cid[j]<0;j=L.J.P[j]){cid[j]=clen.size();cps[j]=p++;}clen.push_back(p);}
    auto nextcount=[&](const VI&im,int nc)->int{ // counts circles among the P-cycles and the attached group circles
      vector<vector<pair<int,int>>> on(clen.size());for(int u=0;u<nc;u++)if(L.cut[u].kind==0)on[cid[L.cut[u].b]].push_back({cps[L.cut[u].b],u});
      VI suc(nc);int c=0;for(auto&v:on){if(v.empty()){c++;continue;}sort(v.begin(),v.end());for(size_t i=0;i<v.size();i++)suc[v[i].second]=v[(i+1)%v.size()].second;}
      // leaving at cut u: go to im[u], enter its right part, run to the next cut on that circle
      for(int u=0;u<nc;u++)if(L.cut[u].kind==1){const VI&l=circCuts[{L.cut[u].b,L.cut[u].circ}];suc[u]=l.size()==1?u:(l[0]==u?l[1]:l[0]);}
      vector<char>z(nc,0);for(int u=0;u<nc;u++)if(!z[u]){c++;int j=u;while(!z[j]){z[j]=1;j=suc[im[j]];}}return c;};
    VI d2(L.dir.begin(),L.dir.begin()+k);Solver V(F,d2,seed+17);VI ty=V.types();
    // shapes: directions at each cut do not change under scaling and translation, so they are screened once
    struct GS{Shape s;array<array<int,6>,12> w;bool part;};
    map<pair<int,int>,vector<GS>> cat;
    auto getCat=[&](int g0,int g1)->vector<GS>&{auto it=cat.find({g0,g1});if(it!=cat.end())return it->second;vector<GS>&O=cat[{g0,g1}];
      V.okg.assign(k,1);set<vector<int>> seen;
      for(int rep=0;rep<catReps&&(int)O.size()<catMax;rep++){vector<Shape> sh;V.solve(g0,g1,ty[rep%ty.size()],catWant,catLim,sh);if(sh.empty()&&rep>=(int)ty.size()*2)break;
        for(auto&s:sh){vector<int>h{s.i1};for(int i=0;i<12;i++)if(i&&i!=s.i1){h.push_back(s.X[i]);h.push_back(s.Y[i]);}if(!seen.insert(h).second)continue;
          GS G;G.s=s;G.part=false;bool ok=true;for(auto&x:G.w)x.fill(-1);
          for(int cl=0;cl<5&&ok;cl++){int nk=cl==2?6:4;for(int kk=0;kk<nk&&ok;kk++){int m[3],n=0;for(int i=0;i<12;i++)if(CL[cl][i]==kk)m[n++]=i;int dd=-1;
              for(int u=0;u<n;u++){if(m[u]==0)dd=g0;else if(m[u]==s.i1)dd=g1;}
              if(dd<0)dd=V.dix[V.slope(s.X[m[0]],s.Y[m[0]],s.X[m[1]],s.Y[m[1]])];
              if(dd<0||dd>=k){ok=false;break;}for(int u=0;u<n;u++)G.w[m[u]][cl+1]=dd;}}
          for(int i=0;i<12&&ok;i++){if(i==0||i==s.i1){for(int z=1;z<6;z++)if(G.w[i][z]!=(i?g1:g0))ok=false;continue;}
            set<int>w;for(int z=1;z<6;z++){w.insert(G.w[i][z]);if(G.w[i][z]>=a)G.part=true;}if(w.size()<5){ok=false;break;}
            bool f=false;int o0=R()%a;for(int r=0;r<a&&!f;r++){int x=(r+o0)%a;if(w.count(x))continue;G.w[i][0]=x;if(patAll(G.w[i],lo,hi))f=true;}if(!f){ok=false;rj[5]++;}}
          if(ok)O.push_back(G);else rj[3]++;}}
      return O;};
    auto tryPair=[&](int g0,int c0,int g1,int c1,int target,int effort)->bool{
      vector<GS>&O=getCat(g0,g1);if(O.empty())return false;
      for(int rep=0;rep<effort*8;rep++){const GS&G=O[R()%O.size()];if(G.part&&rep<effort*4)continue;const Shape&s=G.s;
          int c=1+R()%(q-1),ox=R()%q,oy=R()%q;array<Cut,12> T;bool ok=true;int bl[12];
          for(int i=0;i<12&&ok;i++){if(i==0||i==s.i1)continue;bl[i]=F.add(F.mul(c,s.X[i]),ox)+q*F.add(F.mul(c,s.Y[i]),oy);if(blk[bl[i]])ok=false;}
          if(!ok){rj[1]++;continue;}
          vector<pair<int,int>> fo;
          for(int i=0;i<12&&ok;i++){Cut C;C.w=G.w[i];if(i==0||i==s.i1){int g=i?g1:g0,cc_=i?c1:c0;C.kind=1;C.b=g;C.circ=cc_==2?0:cc_;set<int>w;
                for(int cl=0;cl<5;cl++){int ref=-1;for(int u=0;u<12;u++)if(u!=i&&u!=0&&u!=s.i1&&CL[cl][u]==CL[cl][i])ref=u;if(ref<0){ok=false;break;}C.w[cl+1]=lab(d2[g],bl[ref]);w.insert(C.w[cl+1]);}
                if(!ok||w.size()<5){ok=false;break;}
                for(int x:w)if(own[g].count(x))ok=false; int x0=-1,o0=R()%q;for(int r=0;r<q;r++){int x=(r+o0)%q;if(!w.count(x)&&!own[g].count(x)){x0=x;break;}} if(x0<0)ok=false;C.w[0]=x0;}
            else {C.kind=0;C.b=bl[i];C.circ=0;for(int z=1;z<6;z++)if(C.w[z]>=a)fo.push_back({C.w[z],lab(d2[C.w[z]],bl[i])});}
            T[i]=C;}
          if(!ok){rj[2]++;continue;}
          {map<int,set<int>> add;for(auto&f:fo)add[f.first].insert(f.second);for(int i:{0,s.i1}){int g=T[i].b;if(g>=a)for(int x:T[i].w)add[g].insert(x);}
           for(auto&x:add){set<int> u=own[x.first];u.insert(forn[x.first].begin(),forn[x.first].end());u.insert(x.second.begin(),x.second.end());
             int room=minp-(own[x.first].empty()&&!(x.first==g0||x.first==g1)?6:0);if((int)u.size()>room)ok=false;}}
          if(!ok){rj[4]++;continue;}
          int nc=L.cut.size();VI im=L.im;for(int i=0;i<12;i++){L.cut.push_back(T[i]);im.push_back(nc+PI12[i]);if(T[i].kind==0)cutOf[T[i].b]=nc+i;else circCuts[{T[i].b,T[i].circ}].push_back(nc+i);}
          int c2=nextcount(im,nc+12);rj[7]++;
          if(c2==target){L.im=im;for(int i=0;i<12;i++)if(T[i].kind==0)blk[T[i].b]=1;else for(int x:T[i].w)own[T[i].b].insert(x);for(auto&f:fo)forn[f.first].insert(f.second);return true;}
          for(int i=0;i<12;i++){if(T[i].kind==0)cutOf[T[i].b]=-1;else circCuts[{T[i].b,T[i].circ}].pop_back();}
          L.cut.resize(nc);
      }
      return false;};
    // always attach the circle with the fewest usable partners first
    int nu=units.size();for(auto&u:units)getCat(u.first,units[0].first==u.first?units[nu-1].first:units[0].first);
    vector<VI> wt(k,VI(k,0));for(int x=0;x<k;x++)for(int y=0;y<k;y++)if(x!=y)wt[x][y]=getCat(x,y).size();
    int left=nu;vector<vector<char>> bad(nu,vector<char>(nu,0));
    while(left>1){int bu=-1,bn=1<<30;for(int u=0;u<nu;u++)if(!usedU[u]){int n=0;for(int w=0;w<nu;w++)if(!usedU[w]&&!bad[u][w]&&(wt[units[u].first][units[w].first]||wt[units[w].first][units[u].first]))n++;n=n*8+(R()&7);if(left%2&&n<8)continue;if(n<bn){bn=n;bu=u;}}
      if(bu<0||bn<8){if(verbose)fprintf(stderr,"stuck t=%d a=%d e=%d left %d of %d group %d usedblock %ld windows %ld pattern %ld partial %ld tried %ld\n",q,a,e,left,nu,bu<0?-1:units[bu].first,rj[1],rj[2],rj[5],rj[4],rj[7]);return L;}
      VI ws;for(int w=0;w<nu;w++)if(!usedU[w]&&!bad[bu][w]&&(wt[units[bu].first][units[w].first]||wt[units[w].first][units[bu].first]))ws.push_back(w);
      int w=ws[R()%ws.size()];int x=bu,y=w;bool d=false;for(int s=0;s<2&&!d;s++){if(wt[units[x].first][units[y].first])d=tryPair(units[x].first,units[x].second,units[y].first,units[y].second,cyc,effort);swap(x,y);}
      if(d){usedU[bu]=usedU[w]=1;left-=2;}else bad[bu][w]=bad[w][bu]=1;}
    if(left==1){int u=-1;for(int i=0;i<nu;i++)if(!usedU[i])u=i;bool done=false;VI gs;for(int g=0;g<a;g++)if(g!=units[u].first)gs.push_back(g);shuffle(gs.begin(),gs.end(),R);
      for(int g:gs)if(!done){if(wt[units[u].first][g])done=tryPair(units[u].first,units[u].second,g,2,1,effort);if(!done&&wt[g][units[u].first])done=tryPair(g,2,units[u].first,units[u].second,1,effort);}
      if(!done){if(verbose)fprintf(stderr,"stuck last t=%d a=%d e=%d\n",q,a,e);return L;}cyc=1;}
    if(nextcount(L.im,L.cut.size())!=1){if(verbose)fprintf(stderr,"final not one\n");return L;}
    L.ok=true;return L;}
  // Word of order n. ext: collections on the partial groups; fullc: collection on t letters; m one-point groups
  vector<vector<char>> del; vector<const Coll*> delC; // deleted points (group,label); circle for every group
  bool build(const Plan&L,const Coll&fullc,const vector<const Coll*>&ext,int m,vector<int>&out,int&n,int cp=0){ // cp=1: one more letter lying in every group
    int a=L.a,e=L.e,k=a+e,B=q*q; vector<VI> name(k+m,VI(q,-1)); n=0;
    vector<vector<const Cut*>> gcuts(k);vector<set<int>> core(k);
    for(auto&C:L.cut)if(C.kind==1){gcuts[C.b].push_back(&C);for(int x:C.w)core[C.b].insert(x);}
    for(auto&C:L.cut)if(C.kind==0)for(int z=1;z<6;z++)core[C.w[z]].insert(lab(L.dir[C.w[z]],C.b));
    for(int g=0;g<k+m;g++){int sz=g<a?q:g<k?ext[g-a]->g-cp:1;if(g>=a&&g<k){int c=0;for(int x:core[g]){name[g][x]=0;c++;}if(c>sz)return false;for(int x=0;x<q&&c<sz;x++)if(name[g][x]<0){name[g][x]=0;c++;}for(int x=0;x<q;x++)if(name[g][x]==0)name[g][x]=n++;}
      else for(int x=0;x<sz;x++)if(del.empty()||g>=k||!del[g][x])name[g][x]=n++;}
    int common=cp?n++:-1;if(cp&&m)return false;
    VI cutOf(B,-1);for(size_t i=0;i<L.cut.size();i++)if(L.cut[i].kind==0)cutOf[L.cut[i].b]=i;
    // group words, relabelled so that the windows carry the prescribed labels
    vector<vector<vector<int>>> gw(k);map<pair<int,int>,vector<pair<int,int>>> pos; // (group,circle)->(start,cut)
    for(int g=0;g<k;g++){const Coll&C=del.size()?*delC[g]:g<a?fullc:*ext[g-a];if((int)C.w.size()!=L.cc[g])return false;
      vector<pair<int,int>> need;for(size_t i=0;i<L.cut.size();i++)if(L.cut[i].kind==1&&L.cut[i].b==g)need.push_back({L.cut[i].circ,(int)i});
      vector<char>ul(C.g,0);VI mp(C.g,-1);vector<char>ln(q,0);map<int,vector<int>> taken;
      for(auto&nd:need){const Word&w=C.w[nd.first];int Lw=w.size(),st=-1;for(int s=0;s<Lw&&st<0;s++){bool ok=true;for(int i=0;i<6&&ok;i++){int x=w[(s+i)%Lw];if(ul[x])ok=false;for(int j=0;j<i;j++)if(w[(s+j)%Lw]==x)ok=false;}for(int p:taken[nd.first]){int d=((s-p)%Lw+Lw)%Lw;if(d<6||d>Lw-6)ok=false;}if(ok)st=s;}
        if(st<0)return false;taken[nd.first].push_back(st);for(int i=0;i<6;i++){int x=w[(st+i)%Lw];ul[x]=1;mp[x]=name[g][L.cut[nd.second].w[i]];ln[L.cut[nd.second].w[i]]=1;}
        pos[{g,nd.first}].push_back({st,nd.second});}
      int nx=0;bool cm=!cp;for(int x=0;x<C.g;x++)if(mp[x]<0){if(!cm){cm=true;mp[x]=common;continue;}while(nx<q&&(ln[nx]||name[g][nx]<0))nx++;assert(nx<q);mp[x]=name[g][nx++];}
      for(auto&w:C.w){vector<int>z(w.size());for(size_t i=0;i<w.size();i++)z[i]=mp[w[i]];gw[g].push_back(z);}}
    // walk
    out.clear();size_t total=(size_t)n*(n-1);out.reserve(total);
    int start=0,node=start;long steps=0;
    const Word*bw=0;auto blockinfo=[&](int b,VI&mp,int&v,int&i0,int&j0){VI pres;for(int g=0;g<k+m;g++)if(name[g][lab(L.dir[g],b)]>=0)pres.push_back(g);v=pres.size();if(!S.A.count(v))return false;
      mp.assign(v,-1);vector<char>us(k+m,0);i0=0;j0=-1;int u=cutOf[b],h=0;
      if(u>=0){auto r=PF.find(v,key(L.cut[u].w));if(r[0]<0)return false;i0=r[0];j0=r[1];h=r[2];}bw=&S.A.at(v)[h];const Word&w=*bw;int Lw=w.size();
      for(int i=0;i<6;i++){mp[w[(i0+i)%Lw]]=i;us[i]=1;}
      if(u>=0)for(int i=0;i<6;i++){int g=L.cut[u].w[i];mp[w[(j0+i)%Lw]]=g;us[g]=1;}
      size_t z=0;for(int x=0;x<v;x++)if(mp[x]<0){while(us[pres[z]])z++;mp[x]=pres[z++];}
      for(int x=0;x<v;x++)mp[x]=name[mp[x]][lab(L.dir[mp[x]],b)];return true;};
    do{ VI mp;int v,i0,j0;
      if(node<B){int b=node;if(!blockinfo(b,mp,v,i0,j0))return false;const Word&w=*bw;int Lw=w.size();
        int u=cutOf[b],end=u>=0?(j0+3)%Lw:(i0+3)%Lw;int p=(i0+3)%Lw;do{out.push_back(mp[w[p]]);p=p+1==Lw?0:p+1;}while(p!=end);
        node=u>=0?B+L.im[u]:L.J.P[b];}
      else {const Cut&C=L.cut[node-B];if(C.kind==0){int b=C.b;if(!blockinfo(b,mp,v,i0,j0))return false;const Word&w=*bw;int Lw=w.size();int p=(j0+3)%Lw,end=(i0+3)%Lw;do{out.push_back(mp[w[p]]);p=p+1==Lw?0:p+1;}while(p!=end);node=L.J.P[b];}
        else {auto&l=pos[{C.b,C.circ}];auto&w=gw[C.b][C.circ];int Lw=w.size();int me=l[0].second==node-B?0:1,ot=l.size()==1?me:1-me;int p=(l[me].first+3)%Lw,end=(l[ot].first+3)%Lw;do{out.push_back(w[p]);p=p+1==Lw?0:p+1;}while(p!=end);node=B+L.im[l[ot].second];}}
      if(out.size()>total)return false;
    }while(node!=start&&++steps<4L*B);
    return out.size()==total;}
};
// direct count of all pairs, used as a first check while searching
inline bool balanced(const vector<int>&s,int n){if(s.size()!=(size_t)n*(n-1))return false;size_t L=s.size();vector<char>M;for(int d=1;d<=3;d++){M.assign((size_t)n*n,0);for(size_t i=0;i<L;i++){int a=s[i],b=s[i+d<L?i+d:i+d-L];if(a==b||M[(size_t)a*n+b]++)return false;}}return true;}
