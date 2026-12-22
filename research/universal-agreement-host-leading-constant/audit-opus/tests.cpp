// Referee tests, written from scratch for the 1/2 proof. Usage: ./tests <seed> <scale>
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; mt19937_64 g;
int rnd(int n){return g()%n;}
struct T{ V l,r,lab; int root=-1; int leaf(int x){l.push_back(-1);r.push_back(-1);lab.push_back(x);return root=l.size()-1;}
 int join(int a,int b){l.push_back(a);r.push_back(b);lab.push_back(-1);return root=l.size()-1;} int n()const{return l.size();}
 int graft(const T&t){int o=n();for(int i=0;i<t.n();i++){l.push_back(t.l[i]<0?-1:t.l[i]+o);r.push_back(t.r[i]<0?-1:t.r[i]+o);lab.push_back(t.lab[i]);}return root=t.root+o;} };
// all builders create children before parents except graft roots, so use explicit postorder
void po(const T&t,int v,V&o){if(t.l[v]>=0){po(t,t.l[v],o);po(t,t.r[v],o);}o.push_back(v);}
V post(const T&t){V o;po(t,t.root,o);return o;}
V labs(const T&t,int v){V o,q;po(t,v,q);for(int x:q)if(t.l[x]<0)o.push_back(t.lab[x]);return o;}
T sel(const T&t,const function<bool(int)>&k){T u;V m(t.n(),-1);for(int x:post(t)){if(t.l[x]<0){if(k(t.lab[x]))m[x]=u.leaf(t.lab[x]);}else{int a=m[t.l[x]],b=m[t.r[x]];m[x]=a<0?b:b<0?a:u.join(a,b);}}u.root=m[t.root];return u;}
// directed-edge views: view 0..: every node "down", plus "up" views for unrooted
struct Vw{V a,b,lab;vector<pair<int,int>>cut;int top;};
Vw views(const T&t){Vw w;V d(t.n(),-1),u(t.n(),-1);auto add=[&](int a,int b,int l){w.a.push_back(a);w.b.push_back(b);w.lab.push_back(l);return (int)w.a.size()-1;};
 V p=post(t);for(int x:p)d[x]=t.l[x]<0?add(-1,-1,t.lab[x]):add(d[t.l[x]],d[t.r[x]],-1);w.top=d[t.root];
 for(int i=p.size()-1;i>=0;i--){int x=p[i];if(t.l[x]<0)continue;int a=t.l[x],b=t.r[x];if(x==t.root){u[a]=d[b];u[b]=d[a];}else{u[a]=add(d[b],u[x],-1);u[b]=add(d[a],u[x],-1);}}
 for(int x:p)if(x!=t.root)w.cut.push_back({d[x],u[x]});return w;}
int RA(const T&s,const T&t,int*A){ if(s.root<0||t.root<0){if(A)*A=0;return 0;}
 Vw S=views(s),U=views(t);int n=S.a.size(),m=U.a.size();vector<V>q(n,V(m));
 for(int i=0;i<n;i++)for(int j=0;j<m;j++){int&z=q[i][j];if(S.a[i]<0&&U.a[j]<0)z=S.lab[i]==U.lab[j];else if(S.a[i]<0)z=max(q[i][U.a[j]],q[i][U.b[j]]);else if(U.a[j]<0)z=max(q[S.a[i]][j],q[S.b[i]][j]);
  else{int a=S.a[i],b=S.b[i],c=U.a[j],d=U.b[j];z=max({q[a][j],q[b][j],q[i][c],q[i][d],q[a][c]+q[b][d],q[a][d]+q[b][c]});}}
 int R=q[S.top][U.top];if(A){int z=R;for(auto&e:S.cut)for(auto&f:U.cut)z=max(z,q[e.first][f.first]+q[e.second][f.second]);*A=z;}return R;}
int Rr(const T&s,const T&t){return RA(s,t,0);} int Aa(const T&s,const T&t){int A;RA(s,t,&A);return A;}
T rt(V L,int mode){T t;function<int(int,int)>f=[&](int a,int b)->int{int n=b-a;if(n==1)return t.leaf(L[a]);int m=mode==3?rnd(3):mode;int k=m==0?1+rnd(n-1):m==1?min(n-1,1+rnd(3)):n/2;int x=f(a,a+k),y=f(a+k,b);return t.join(x,y);};f(0,L.size());return t;}
V perm(int n){V v(n);iota(v.begin(),v.end(),0);shuffle(v.begin(),v.end(),g);return v;}
T combT(const vector<T>&c){T t;int z=t.graft(c.back());for(int i=(int)c.size()-2;i>=0;i--){int x=t.graft(c[i]);z=t.join(x,z);}t.root=z;return t;} // c[0] peeled first
T combL(const V&L){vector<T>c;for(int x:L){T t;t.leaf(x);c.push_back(t);}return combT(c);}
#define CK(c) if(!(c)){printf("FAIL line %d\n",__LINE__);exit(1);}
// brute force agreement by triples / quartets
int lcaDepth(const T&t,int x,int y);
struct Q{vector<vector<int>>d;Q(const T&t,int n):d(n,V(n,0)){function<V(int,int)>f=[&](int v,int h)->V{if(t.l[v]<0)return V{t.lab[v]};V a=f(t.l[v],h+1),b=f(t.r[v],h+1);for(int x:a)for(int y:b)d[x][y]=d[y][x]=h;a.insert(a.end(),b.begin(),b.end());return a;};f(t.root,0);}
 int tri(int x,int y,int z){return d[x][y]>d[x][z]?0:d[x][z]>d[x][y]?1:2;} 
 int qu(int x,int y,int z,int w){int a=d[x][y]+d[z][w],b=d[x][z]+d[y][w],c=d[x][w]+d[y][z];return a>b&&a>c?0:b>c&&b>a?1:2;}};
void t1(int N){for(int it=0;it<N;it++){int n=2+rnd(8);T s=rt(perm(n),rnd(4)),t=rt(perm(n),rnd(4));Q a(s,n),b(t,n);int R=0,A=0;for(int M=1;M<1<<n;M++){V L;for(int i=0;i<n;i++)if(M>>i&1)L.push_back(i);int k=L.size();bool r=1,u=1;for(int i=0;i<k&&r;i++)for(int j=0;j<i;j++)for(int h=0;h<j;h++)if(a.tri(L[i],L[j],L[h])!=b.tri(L[i],L[j],L[h]))r=0;for(int i=0;i<k&&u;i++)for(int j=0;j<i;j++)for(int h=0;h<j;h++)for(int e=0;e<h;e++)if(a.qu(L[i],L[j],L[h],L[e])!=b.qu(L[i],L[j],L[h],L[e]))u=0;if(r)R=max(R,k);if(u)A=max(A,k);}
  int A2,R2=RA(s,t,&A2);CK(R==R2&&A==A2);}printf("agreement program = brute force on %d pairs\n",N);}
// smaller first leaf list
void sf(const T&t,int v,V&sz,V&o){if(t.l[v]<0){o.push_back(t.lab[v]);return;}int a=t.l[v],b=t.r[v];if(sz[a]>sz[b])swap(a,b);sf(t,a,sz,o);sf(t,b,sz,o);}
V order_(const T&t){V sz(t.n(),0),o;for(int x:post(t))sz[x]=t.l[x]<0?1:sz[t.l[x]]+sz[t.r[x]];sf(t,t.root,sz,o);return o;}
int cl2(int x){int c=0;while((1<<c)<x)c++;return c;}
int trans(const T&h,const V&grp,const T&idx){T u=h;for(int i=0;i<u.n();i++)if(u.l[i]<0)u.lab[i]=grp[u.lab[i]];return Rr(u,idx);} // idx labels distinct
int maxOver[40];
void step(const T&h,int n,int m,bool rev,int&f,int&k){V o=order_(h),grp(n);for(int i=0;i<n;i++)grp[o[i]]=i/m;k=(n+m-1)/m;V c;for(int i=0;i<k;i++)c.push_back(rev?k-1-i:i);f=trans(h,grp,combL(c));}
// t2: every tree shape up to 13 leaves, every m
vector<vector<T>> shapes(int N){vector<vector<T>>s(N+1);T t;t.leaf(0);s[1].push_back(t);for(int n=2;n<=N;n++)for(int a=1;2*a<=n;a++)for(size_t i=0;i<s[a].size();i++)for(size_t j=(2*a==n?i:0);j<s[n-a].size();j++){T u;int x=u.graft(s[a][i]);int y=u.graft(s[n-a][j]);u.join(x,y);int c=0;for(int z=0;z<u.n();z++)if(u.l[z]<0)u.lab[z]=c++;s[n].push_back(u);}return s;}
void t2(int N){auto s=shapes(N);long c=0;int slack=99,worst[32]={},noRev=0;for(int n=1;n<=N;n++)for(auto&h:s[n])for(int m=1;m<=n;m++){int f,k;step(h,n,m,1,f,k);int B=max(2,k);CK(f<=2+cl2(B));slack=min(slack,2+cl2(B)-f);worst[cl2(B)]=max(worst[cl2(B)],f);c++;step(h,n,m,0,f,k);noRev=max(noRev,f-2-cl2(B));}
 printf("section 2.1: all shapes to %d leaves, all m: %ld cases, least slack %d; max transversal by ceil log B:",N,c,slack);for(int i=1;i<=4;i++)printf(" %d:%d",i,worst[i]);printf("; control without reversal exceeds bound by %d\n",noRev);}
void t2b(int N){int slack=99;for(int it=0;it<N;it++){int n=20+rnd(500);T h=rt(perm(n),rnd(4));int m=1+rnd(it%2?6:n);int f,k;step(h,n,m,1,f,k);int B=max(2,k);CK(f<=2+cl2(B));slack=min(slack,2+cl2(B)-f);}printf("section 2.1: %d random hosts 20..519 leaves, least slack %d\n",N,slack);}
// recursion of 2.2 with arbitrary capacities B[0..]; returns opponent; checks (1) at each step
T opp(const T&h0,const vector<int>&B,int i,bool chk,int&Rb,int&Ab){V L=labs(h0,h0.root);int n=L.size();if(i==0){CK(n==1);Rb=Ab=1;T t;t.leaf(L[0]);return t;}
 long m=1;for(int j=0;j<i-1;j++)m*=B[j];V o=order_(h0);int k=(n+m-1)/m;CK(k<=B[i-1]);int mx=*max_element(L.begin(),L.end())+1;V grp(mx,-1);vector<T>c(k);int r=0,u=0;for(int j=0;j<n;j++)grp[o[j]]=j/m;
 int rm=0,am=0;for(int q=0;q<k;q++){T sub=sel(h0,[&](int x){return grp[x]==q;});int a,b;c[k-1-q]=opp(sub,B,i-1,chk,a,b);rm=max(rm,a);am=max(am,b);if(chk){int A,R=RA(sub,c[k-1-q],&A);r=max(r,R);u=max(u,A);}}
 T t=combT(c);Rb=(2+cl2(max(2,B[i-1])))*rm;Ab=am+(B[i-1]-1)*rm;
 if(chk){V ci;for(int j=0;j<k;j++)ci.push_back(k-1-j);int f=trans(h0,grp,combL(ci));int A,R=RA(h0,t,&A);CK(R<=f*r);CK(A<=u+(k-1)*r);CK(R<=Rb&&A<=Ab);}
 return t;}
void t3(int N){double br=0,ba=0;for(int it=0;it<N;it++){int d=1+rnd(4);V B;long n=1;for(int j=0;j<d;j++){B.push_back(2+rnd(d==1?60:d==2?14:d==3?6:4));n*=B[j];}int s=max(1L,n-(rnd(3)?0:rnd(n)));T h=rt(perm(s),rnd(4));int R,A;T t=opp(h,B,d,1,R,A);int a,r=RA(h,t,&a);br=max(br,1.*r/R);ba=max(ba,1.*a/A);}printf("section 2.2: %d full recursions, (1) and both bounds hold; largest used share R %.2f A %.2f\n",N,br,ba);}
// (1) with arbitrary index tree & groups
void t4(int N){int tight=0;for(int it=0;it<N;it++){int n=2+rnd(30),k=1+rnd(min(n,8));V grp(n);for(int i=0;i<n;i++)grp[i]=i<k?i:rnd(k);T h=rt(perm(n),rnd(4));vector<T>c;int r=0,u=0;for(int q=0;q<k;q++){V L;for(int i=0;i<n;i++)if(grp[i]==q)L.push_back(i);shuffle(L.begin(),L.end(),g);T s=sel(h,[&](int x){return grp[x]==q;});T w;w=rnd(2)?rt(L,rnd(4)):s;if(rnd(2)){/* reroot-like reversal */w=combL(L);}c.push_back(w);int A,R=RA(s,w,&A);r=max(r,R);u=max(u,A);}
  T idx=rt(perm(k),rnd(4));T t;V m(idx.n());for(int x:post(idx))m[x]=idx.l[x]<0?t.graft(c[idx.lab[x]]):t.join(m[idx.l[x]],m[idx.r[x]]);t.root=m[idx.root];int f=trans(h,grp,idx);int A,R=RA(h,t,&A);CK(R<=f*r&&A<=u+(k-1)*r);tight+=k>1&&u>r&&A==u+(k-1)*r;}printf("(1): %d random grafted opponents hold; equality with u>r and k>1 in %d\n",N,tight);}
int height(const T&t,int v){return t.l[v]<0?0:1+max(height(t,t.l[v]),height(t,t.r[v]));}
void t5(int N){for(int it=0;it<N;it++){int n=1+rnd(60);T h=rt(perm(n),it%2?2:0),t=rt(perm(n),rnd(4));int H=max(1,height(h,h.root));int R=Rr(h,t);CK(n<=pow(4.*H,R-1)+1e-6);}printf("(2): %d pairs\n",N);}
// (4) exhaustive on a x b incidence relations
void t6(int a,int b){long bad=0;int eq=0;for(int M=0;M<1<<(a*b);M++){int I[8][8],D[8][8],p=0,q=0;for(int x=0;x<a;x++)for(int y=0;y<b;y++)if(M>>(x*b+y)&1){int i=1,d=1;for(int X=0;X<x;X++)for(int Y=0;Y<b;Y++)if(M>>(X*b+Y)&1){if(Y<y)i=max(i,I[X][Y]+1);if(Y>y)d=max(d,D[X][Y]+1);}I[x][y]=i;D[x][y]=d;p=max(p,i);q=max(q,d);}
  int c=0;for(int x=0;x<a;x++)c+=__builtin_popcount(M>>(x*b)&((1<<b)-1))>p;if(c>p*q)bad++;if(c&&c==p*q)eq++;}CK(!bad);printf("(4): all %d relations %dx%d, equality in %d\n",1<<(a*b),a,b,eq);}
// section 3: partition, weighted chains, counting; section 5 removal
void t7(int N){long pos=0;double tight=0;for(int it=0;it<N;it++){int w=2+rnd(12),cs=1+rnd(7),n=w*cs;vector<T>cell;for(int i=0;i<w;i++){V L=perm(cs);for(int&x:L)x+=i*cs;cell.push_back(rt(L,rnd(4)));}T h=combT(cell);T Vv;int md=rnd(4);if(md==0){vector<T>c;for(int i=w-1;i>=0;i--){c.push_back(rnd(4)?cell[i]:rt(labs(cell[i],cell[i].root),0));}if(rnd(2))for(int s=0;s<2;s++)swap(c[rnd(w)],c[rnd(w)]);Vv=combT(c);}else Vv=rt(perm(n),md);
  // drop random labels: X
  vector<char>keep(n);int kc=0;for(int i=0;i<n;i++)kc+=keep[i]=rnd(5)>0;if(!kc)continue;Vv=sel(Vv,[&](int x){return keep[x];});T hx=sel(h,[&](int x){return keep[x];});int A,R=RA(hx,Vv,&A);
  int C=1+rnd(min(4,kc));V L=labs(Vv,Vv.root);shuffle(L.begin(),L.end(),g);set<int>mk(L.begin(),L.begin()+C);
  // paths, parts
  V par(Vv.n(),-1),hm(Vv.n(),0);for(int x:post(Vv)){if(Vv.l[x]<0)hm[x]=mk.count(Vv.lab[x]);else{par[Vv.l[x]]=par[Vv.r[x]]=x;hm[x]=hm[Vv.l[x]]+hm[Vv.r[x]];}}
  vector<V>paths;V part(n,-1);int np=0;vector<pair<int,int>>pp;/*path,rank*/set<int>used;int pi=0;int cover=0;
  for(int x=0;x<Vv.n();x++)if(Vv.l[x]<0&&mk.count(Vv.lab[x])){V up;for(int y=x;y>=0;y=par[y])up.push_back(y);reverse(up.begin(),up.end());int rk=0;for(size_t i=0;i+1<up.size();i++){int s=Vv.l[up[i]]==up[i+1]?Vv.r[up[i]]:Vv.l[up[i]];rk++;if(!hm[s]&&!used.count(s)){used.insert(s);pp.push_back({pi,rk});for(int z:labs(Vv,s)){part[z]=np;cover++;}np++;}}pp.push_back({pi,rk+1});part[Vv.lab[x]]=np++;cover++;pi++;}
  CK(cover==kc);
  // inner rooted agreements
  vector<V>r(w,V(np,0));for(int i=0;i<w;i++){set<int>ps;for(int x=i*cs;x<i*cs+cs;x++)if(keep[x])ps.insert(part[x]);for(int q:ps){auto f=[&](int x){return x/cs==i&&keep[x]&&part[x]==q;};r[i][q]=Rr(sel(h,f),sel(Vv,f));}}
  // weighted chains per path
  for(int path=0;path<C;path++){for(int dir=0;dir<2;dir++){vector<V>b(w,V(np,0));int best=0;for(int i=0;i<w;i++)for(int q=0;q<np;q++)if(pp[q].first==path&&r[i][q]){int z=0;for(int I=0;I<i;I++)for(int Q=0;Q<np;Q++)if(b[I][Q]&&(dir?pp[Q].second>pp[q].second:pp[Q].second<pp[q].second))z=max(z,b[I][Q]);b[i][q]=z+r[i][q];best=max(best,b[i][q]);}
    if(dir){CK(best<=A);tight=max(tight,1.*best/A*(best>R));}else CK(best<=R);}}
  for(int z=1;z<=3;z++){double p=1.*R/z,q=1.*A/z;int c=0;for(int i=0;i<w;i++){int deg=0;for(int Q=0;Q<np;Q++)deg+=r[i][Q]>=z;c+=deg>C*p;}CK(c<=C*p*q);pos+=c;}}
 printf("section 3: %d comparisons: partition covers, increasing sums <= R, decreasing sums <= A, count holds (%ld high positions seen; max decreasing/A with sum>R %.2f)\n",N,pos,tight);}
void t8(int N){for(int it=0;it<N;it++){int n=40+rnd(100);T t=rt(perm(n),rnd(4));V p=post(t);int C=2+rnd(5);vector<vector<set<int>>>of(C);bool ok=1;for(int c=0;c<C&&ok;c++){int tr=0;while((int)of[c].size()<C&&tr++<500){int v=p[rnd(p.size())];V L=labs(t,v);set<int>s(L.begin(),L.end());bool d=1;for(auto&q:of[c])for(int x:s)if(q.count(x))d=0;if(d)of[c].push_back(s);}ok=(int)of[c].size()>=C;}if(!ok)continue;vector<char>dn(C);for(int s=0;s<C;s++){int bc=-1;set<int>b;for(int c=0;c<C;c++)if(!dn[c])for(auto&q:of[c])if(bc<0||q.size()<b.size())bc=c,b=q;CK(bc>=0);dn[bc]=1;for(int c=0;c<C;c++)if(!dn[c]){auto&o=of[c];size_t z=o.size();o.erase(remove_if(o.begin(),o.end(),[&](const set<int>&q){for(int x:b)if(q.count(x))return true;return false;}),o.end());CK(z-o.size()<=1);}}}printf("selection: %d families\n",N);}
int main(int c,char**v){g.seed(atoi(v[1]));int s=atoi(v[2]);t1(300*s);t2(13);t2b(2000*s);t3(300*s);t4(5000*s);t5(3000*s);t6(4,4);t6(5,4);t6(4,5);t6(3,7);t7(8000*s);t8(1000*s);puts("ALL PASS");}
