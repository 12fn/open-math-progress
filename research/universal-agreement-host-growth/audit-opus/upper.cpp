// Upper-bound host (sec 4): each lemma tested at small parameters with exact quantities in place of asymptotic ones.
#include "trees.h"
long nviol=0; map<string,long> done_; 
#define CHECK(name,c,...) do{done_[name]++;if(!(c)){nviol++;printf("VIOLATION %s: ",name);printf(__VA_ARGS__);puts("");}}while(0)
int height(const Tree&t){VI h(t.size(),0);for(int x:post(t))if(t.l[x]>=0)h[x]=1+max(h[t.l[x]],h[t.r[x]]);return h[t.root];}
int matching(const vector<vector<char>>&M){int a=M.size();if(!a)return 0;int b=M[0].size(),z=0;VI mt(b,-1);for(int i=0;i<a;i++){vector<char>vis(b,0);function<bool(int)> f=[&](int u){for(int j=0;j<b;j++)if(M[u][j]&&!vis[j]){vis[j]=1;if(mt[j]<0||f(mt[j])){mt[j]=u;return true;}}return false;};z+=f(i);}return z;}
// host built from row tree + combs + cell trees
struct Host{Tree T,rows;int K,W,N;};
Tree cellTree(int d,int K,int W,int base,Rng&g);
Host mk(int d,int K,int W,Rng&g,bool randrows){ // T_d with full label layout row*W*N+pos*N+c
  Host H;H.K=K;H.W=W;Tree inner;if(d==1)inner.leaf(0);else inner=mk(d-1,K,W,g,randrows).T;H.N=leaves(inner).size();
  H.rows=randrows?randSplit(iota_(K),g,3):balanced(iota_(K));Tree t;VI m(H.rows.size());for(int x:post(H.rows)){if(H.rows.l[x]<0){int i=H.rows.lab[x];VI ids;for(int p=0;p<W;p++){Tree c=inner;for(int&z:c.lab)if(z>=0)z+=(i*W+p)*H.N;ids.push_back(t.add(c));}int c=ids[W-1];for(int p=W-2;p>=0;p--)c=t.join(ids[p],c);m[x]=c;}else m[x]=t.join(m[H.rows.l[x]],m[H.rows.r[x]]);}t.root=m[H.rows.root];H.T=t;return H;}
Tree permcomb(int n,function<double(int)> key){VI v=iota_(n);stable_sort(v.begin(),v.end(),[&](int a,int b){return key(a)<key(b);});return comb(v);}
Tree opponent(const Host&H,int kind,Rng&g,string&nm){int n=H.K*H.W*H.N;switch(kind){
  case 0:nm="uniform";return uniformTree(shuf(n,g),g);case 1:nm="randsplit";return randSplit(shuf(n,g),g,3);case 2:nm="balanced-shuffled";return balanced(shuf(n,g));
  case 3:{nm="transposed";/* balanced over positions, each a balanced tree on rows */VI v;for(int p=0;p<H.W;p++)for(int i=0;i<H.K;i++)for(int c=0;c<H.N;c++)v.push_back((i*H.W+p)*H.N+c);return balanced(v);}
  case 4:{nm="reversed-comb-shuffled-rows";VI pr=shuf(H.K,g);return permcomb(n,[&](int x){int p=x/H.N%H.W,i=x/H.N/H.W;return -(double)p*H.K*H.N+pr[i]*H.N+x%H.N;});}
  case 5:{nm="balanced-positions-within-rows";VI v=iota_(n);return balanced(v);}
  case 6:{nm="bit-reversed";VI v=iota_(n);int b=0;while((1<<b)<n)b++;auto rv=[&](int x){int y=0;for(int i=0;i<b;i++)if(x>>i&1)y|=1<<(b-1-i);return y;};sort(v.begin(),v.end(),[&](int a,int c){return rv(a)<rv(c);});return balanced(v);}
  case 7:{nm="square-block-comb";int s=max(1,(int)sqrt(H.W));return permcomb(n,[&](int x){int p=x/H.N%H.W;return (double)(p/s)*1e6-(p%s)*1e3+x/H.N/H.W;});}
  default:{nm="mixture-local";VI v=iota_(n);for(int i=0;i<n;i++){int j=min(n-1,i+(int)(g()%(1+n/8)));swap(v[i],v[j]);}return randSplit(v,g,3);}}}
long rowsPicked=0,unionMax=0; double tightCount=0;
void test(const Host&H,const Tree&V0,const vector<char>&X,Rng&g,bool doA){ int n=X.size();Tree T=restrict_(H.T,X),V=restrict_(V0,X);if(V.root<0||V.l[V.root]<0)return;
  int nv=V.size();auto row=[&](int x){return x/H.N/H.W;};auto pos=[&](int x){return x/H.N%H.W;};
  VI par(nv,-1);VI ord=post(V);for(int x:ord)if(V.l[x]>=0)par[V.l[x]]=par[V.r[x]]=x;
  vector<vector<vector<char>>> has(H.K,vector<vector<char>>(nv,vector<char>(H.W,0)));vector<VI> cn(H.K,VI(nv,0));
  for(int x:ord){if(V.l[x]<0){int q=V.lab[x];has[row(q)][x][pos(q)]=1;cn[row(q)][x]=1;}else for(int i=0;i<H.K;i++){cn[i][x]=cn[i][V.l[x]]+cn[i][V.r[x]];for(int p=0;p<H.W;p++)has[i][x][p]=has[i][V.l[x]][p]|has[i][V.r[x]][p];}}
  VI E(H.K,0),Y(H.K,0);{vector<VI> pc(H.K,VI(H.W,0));for(int q=0;q<n;q++)if(X[q]){E[row(q)]=max(E[row(q)],++pc[row(q)][pos(q)]);Y[row(q)]++;}}
  auto sib=[&](int x){int p=par[x];return V.l[p]==x?V.r[p]:V.l[p];};
  if(doA)for(int i=0;i<H.K;i++){ if(!Y[i])continue; int best=0;for(int x:ord)if(V.l[x]<0){vector<vector<char>>M;for(int y=x;par[y]>=0;y=par[y])if(cn[i][sib(y)])M.push_back(has[i][sib(y)]);best=max(best,matching(M));}
     vector<char>k(n,0);for(int q=0;q<n;q++)if(X[q]&&row(q)==i)k[q]=1;int A=Amast(restrict_(T,k),restrict_(V,k));CHECK("path matching M => A>=ceil(sqrt M)",A*A>=best,"A=%d M=%d",A,best);}
  for(int D:{2,3,4,6,9,14,22}){ vector<VI> cand(H.K);
    for(int i=0;i<H.K;i++){if(Y[i]<D)continue;for(int x:ord)if(cn[i][x]>=D&&(V.l[x]<0||(cn[i][V.l[x]]<D&&cn[i][V.r[x]]<D))){cand[i].push_back(x);CHECK("candidate < 2D",cn[i][x]<2*D,"");}
      CHECK("row meeting D has a candidate",cand[i].size()>=1,""); // attribute off-path subtrees
      vector<char> on(nv,0);for(int x:cand[i])for(int y=x;y>=0;y=par[y])on[y]=1;vector<char>used(nv,0);double tot=0;long mass=0;for(int x:cand[i])mass+=cn[i][x];
      for(int x:cand[i]){vector<vector<char>>M;long pm=0;for(int y=x;par[y]>=0;y=par[y]){int s=sib(y);if(!on[s]&&!used[s]&&cn[i][s]){used[s]=1;CHECK("off subtree < D",cn[i][s]<D,"");M.push_back(has[i][s]);pm+=cn[i][s];}}int mu=matching(M);CHECK("path mass <= mu(D+E)",pm<=(long)mu*(D+E[i]),"");tot+=(double)mu*(D+E[i]);mass+=pm;}
      CHECK("decomposition covers row",mass==Y[i],"%ld %d",mass,Y[i]);CHECK("row count",Y[i]<=2.0*cand[i].size()*D+tot,"");tightCount=max(tightCount,Y[i]/(2.0*cand[i].size()*D+tot));}
    // greedy selection: largest m with m rows having >= m candidates
    VI rs;for(int i=0;i<H.K;i++)rs.push_back(i);sort(rs.begin(),rs.end(),[&](int a,int b){return cand[a].size()>cand[b].size();});int m=0;while(m<H.K&&(int)cand[rs[m]].size()>=m+1)m++;if(!m)continue;rs.resize(m);
    VI sz(nv,0);for(int x:ord)sz[x]=V.l[x]<0?1:sz[V.l[x]]+sz[V.r[x]];VI in(nv),out(nv);{int c=0;function<void(int)>f=[&](int x){in[x]=c++;if(V.l[x]>=0){f(V.l[x]);f(V.r[x]);}out[x]=c;};f(V.root);}
    auto cand2=cand;vector<pair<int,int>> pick;vector<char>gone(H.K,0);bool ok=true;for(int s=0;s<m;s++){int bi=-1,bx=-1;for(int i:rs)if(!gone[i])for(int x:cand2[i])if(bx<0||sz[x]<sz[bx]){bx=x;bi=i;}if(bx<0){ok=false;break;}gone[bi]=1;pick.push_back({bi,bx});
       for(int i:rs)if(!gone[i]){VI z;for(int x:cand2[i])if(out[x]<=in[bx]||out[bx]<=in[x])z.push_back(x);CHECK("lose <=1 candidate per row",z.size()+1>=cand2[i].size(),"");cand2[i]=z;}}
    CHECK("greedy assigns all rows",ok&&(int)pick.size()==m,"");rowsPicked=max(rowsPicked,(long)m);
    // best cell in each clade; combine
    vector<VI> cellset(H.K);vector<char>rep(H.K,0);Tree Vi;map<int,int> repOf;vector<char>kr(n,0);
    for(auto&pr:pick){int i=pr.first;VI L=leaves(V,pr.second);vector<VI> bp(H.W);for(int q:L)if(row(q)==i)bp[pos(q)].push_back(q);int b=0;for(int p=0;p<H.W;p++)if(bp[p].size()>bp[b].size())b=p;CHECK("best cell >= D/W",(long)bp[b].size()*H.W>=D,"");vector<char>k(n,0);for(int q:bp[b])k[q]=1;cellset[i]=Rset(restrict_(H.T,k),restrict_(V0,k));kr[bp[b][g()%bp[b].size()]]=1;rep[i]=1;}
    Tree a=restrict_(H.rows,rep),bT=restrict_(V,kr);for(int&z:bT.lab)if(z>=0)z=row(z);VI idx=Rset(a,bT);
    {double t=max(1,height(H.rows));CHECK("lemma (4) on index trees",(int)rep.size()>=m&&m<=pow(4*t,(double)idx.size()-1)+1e-9,"m=%d R=%zu",m,idx.size());}
    vector<char>u(n,0);long sum=0;for(int i:idx){sum+=cellset[i].size();for(int q:cellset[i])u[q]=1;}Tree x=restrict_(H.T,u),y=restrict_(V0,u);CHECK("combined set is a rooted agreement",canon(x,x.root)==canon(y,y.root)&&(long)leaves(x).size()==sum,"sum=%ld",sum);unionMax=max(unionMax,sum);}
}
int main(int c,char**v){Rng g(4242);int reps=atoi(v[1]);
  struct P{int d,K,W;};for(P p:vector<P>{{1,4,16},{1,8,16},{1,8,64},{1,16,64},{2,4,4},{2,4,8},{2,8,4},{3,3,3},{3,2,5}})for(int rr=0;rr<2;rr++){Host H=mk(p.d,p.K,p.W,g,rr);int n=H.K*H.W*H.N;
    for(int kind=0;kind<9;kind++)for(int it=0;it<reps;it++){string nm;Tree V=opponent(H,kind,g,nm);vector<char>X(n,1);if(it%3==1)for(auto&z:X)z=g()%2;if(it%3==2){vector<int> dn(H.K*H.W);for(int&q:dn)q=g()%5;for(int q=0;q<n;q++)X[q]=(int)(g()%4)<dn[q/H.N];}
      test(H,V,X,g,n<=600&&it<3);
      if(it==0&&rr==0&&n<=1100){int A=Amast(H.T,V),R=Rmast(H.T,V);printf("d=%d K=%d W=%d n=%d %-30s R=%d A=%d\n",p.d,p.K,p.W,n,nm.c_str(),R,A);}}fflush(stdout);}
  // lemma (4), one-step claim and final bound, incl. hill climbing on V to minimise R
  for(int it=0;it<3000;it++){int m=2+g()%120;Tree Sx=randSplit(shuf(m,g),g,it%4),V=it%2?uniformTree(shuf(m,g),g):randSplit(shuf(m,g),g,3);int t=height(Sx);int R=Rmast(Sx,V);CHECK("lemma (4)",m<=pow(4.0*t,R-1)+1e-9,"");
    vector<char>side(m,0);double best=0;for(int f:post(Sx))if(Sx.l[f]>=0){vector<char>k(m,0);VI A=leaves(Sx,Sx.l[f]),B=leaves(Sx,Sx.r[f]);for(int q:A)k[q]=1;for(int q:B)k[q]=1;Tree w=restrict_(V,k);for(int q:leaves(w,w.l[w.root]))side[q]=0;for(int q:leaves(w,w.r[w.root]))side[q]=1;double M[2][2]={{0,0},{0,0}};for(int q:A)M[0][side[q]]++;for(int q:B)M[1][side[q]]++;for(int a=0;a<2;a++)for(int b=0;b<2;b++)if(M[1-a][1-b]>0)best=max(best,M[a][b]);}CHECK("lemma (4) one-step cell >= m/4t",best>=m/(4.0*t)-1e-9,"");}
  for(int m:{16,32,64,128}){Tree Sx=balanced(iota_(m));Tree V=uniformTree(shuf(m,g),g);int cur=Rmast(Sx,V);for(int s=0;s<20000;s++){Tree Z=mutate_(V,g);int r=Rmast(Sx,Z);if(r<=cur){cur=r;V=Z;}}int t=height(Sx);printf("balanced m=%d hillclimbed min R=%d, bound (4) gives R>=%.2f\n",m,cur,1+log(m)/log(4.0*t));CHECK("lemma (4)",m<=pow(4.0*t,cur-1)+1e-9,"");}
  // hill-climb opponents against small hosts, same order n=64
  for(int h=0;h<4;h++){Host H;Tree T;string nm;if(h==0){T=comb(iota_(64));nm="caterpillar";}if(h==1){T=balanced(iota_(64));nm="balanced";}if(h==2){T=mk(1,4,16,g,0).T;nm="T_1 K=4 W=16";}if(h==3){T=mk(2,2,4,g,0).T;nm="T_2 K=2 W=4";}
    int bst=99;for(int rs=0;rs<4;rs++){Tree V=uniformTree(shuf(64,g),g);int cur=Amast(T,V);for(int s=0;s<6000;s++){Tree Z=mutate_(V,g);int r=Amast(T,Z);if(r<=cur){cur=r;V=Z;}}bst=min(bst,cur);}printf("hill-climbed min A(T,V), n=64, %s: %d\n",nm.c_str(),bst);fflush(stdout);}
  for(auto&d:done_)printf("%-45s %ld checks\n",d.first.c_str(),d.second);printf("max rows picked %ld, max combined agreement %ld, row-count tightness %.3f, violations %ld\n",rowsPicked,unionMax,tightCount,nviol);}
