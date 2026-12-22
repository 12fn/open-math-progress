// Lower-bound opponent (sec 3) for arbitrary hosts, checking every intermediate inequality with exact MASTs.
#include "trees.h"
int L,Tt; bool norev=false; long nclades=0,viol=0; int maxr=0; map<int,int> worst; int maxJr=0,maxJa=0; double tight1=0; int maxGroups=0;
struct Out{Tree U;int R,A;};
#define CHECK(c,...) do{if(!(c)){viol++;printf("VIOLATION %s ",#c);printf(__VA_ARGS__);puts("");}}while(0)
VI cnt;
Tree balGraft(vector<Tree>&b){Tree t;function<int(int,int)> f=[&](int x,int y)->int{if(y-x==1)return t.add(b[x]);int m=(x+y+1)/2;int a=f(x,m),c=f(m,y);return t.join(a,c);};f(0,b.size());return t;}
// quotient opponent: exactly one leaf per block, same index tree as balGraft (repeated labels on ONE side only)
Tree balQ(int k){vector<Tree> b;for(int i=0;i<k;i++){Tree t;t.leaf(i);b.push_back(t);}return balGraft(b);}
Tree relabel(Tree t,const VI&m){for(int&x:t.lab)if(x>=0)x=m[x];return t;}
Out opp(const Tree&T,int v){ int N=cnt[v]; if(N==1){Tree t;t.leaf(T.lab[v]);return{t,1,1};}
  int B=1<<Tt,m=max(1,N/B); auto big=[&](int x){return cnt[x]>m;};
  vector<VI> own; // per group: block root vertices, top to bottom
  VI order; int terminals=0;
  function<void(int)> path=[&](int s){ // list groups below, bottom-most side child first, then own
    VI blocks,side;int x=s;while(true){int a=T.l[x],b=T.r[x];if(cnt[a]<cnt[b])swap(a,b); if(!big(a)){blocks.push_back(b);blocks.push_back(a);terminals++;break;} if(big(b))side.push_back(b);else blocks.push_back(b);x=a;}
    for(int i=(int)side.size()-1;i>=0;i--){assert(2*cnt[side[i]]<=cnt[s]);path(side[norev?side.size()-1-i:i]);}
    own.push_back(blocks);}; // a group may be empty only if no block; terminal always gives two
  path(v); int g=own.size();CHECK(g<=B,"groups %d",g);CHECK(g==terminals,"");maxGroups=max(maxGroups,g);
  Tree host=sub(T,v);int n=T.size();VI grp(n,-1),blk(n,-1);vector<Tree> gt;int GR=0,GA=0;
  for(int i=0;i<g;i++){ vector<Tree> b;int R0=0,A0=0;vector<char> in(n,0);int id=0;for(int w:own[i]){CHECK(cnt[w]<=m,"block");Out o=opp(T,w);R0=max(R0,o.R);A0=max(A0,o.A);b.push_back(o.U);for(int x:leaves(T,w)){grp[x]=i;blk[x]=id;in[x]=1;}id++;}
    Tree U=balGraft(b); Tree H=restrict_(host,in); // quotient trees by block label (multi-label)
    Tree Hq=relabel(H,blk),Uq=balQ(b.size());int rt=Rmast(Hq,Uq),at=Amast(Hq,Uq);maxJr=max(maxJr,rt);maxJa=max(maxJa,at);CHECK(at<=2*L+2&&rt<=2*L+2,"J at=%d L=%d",at,L);
    int R=Rmast(H,U),A=Amast(H,U);CHECK(R<=rt*R0,"");CHECK(A<=A0+(at-1)*R0,"grp A=%d A0=%d at=%d R0=%d",A,A0,at,R0);GR=max(GR,R);GA=max(GA,A);gt.push_back(U);}
  Tree U;int c=U.add(gt[g-1]);for(int i=g-2;i>=0;i--){int x=U.add(gt[i]);c=U.join(x,c);}
  Tree Hq=relabel(host,grp),Uq=comb(iota_(g));int rt=Rmast(Hq,Uq),at=Amast(Hq,Uq);maxr=max(maxr,rt);CHECK(rt<=2*Tt-1||rt<=1,"rooted transversal %d t=%d",rt,Tt);CHECK(at<=B,"");
  int R=Rmast(host,U),A=Amast(host,U);CHECK(R<=rt*GR,"");CHECK(A<=GA+(at-1)*GR,"top A=%d GA=%d at=%d GR=%d",A,GA,at,GR);tight1=max(tight1,double(A)/(GA+(at-1)*GR));nclades++;return{U,R,A};}
Tree hostTd(int d,int K,int W,int&next){Tree t;if(!d){t.leaf(next++);return t;}function<int(int)> f=[&](int k)->int{if(k==1){VI ids;for(int i=0;i<W;i++)ids.push_back(t.add(hostTd(d-1,K,W,next)));int c=ids[W-1];for(int i=W-2;i>=0;i--)c=t.join(ids[i],c);return c;}int a=f(k/2),b=f(k-k/2);return t.join(a,b);};f(K);return t;}
int main(int c,char**v){Rng g(7);norev=c>2;int maxx=0,big=0;for(int it=0;it<atoi(v[1]);it++){int n=8+g()%60;Tree T=g()%2?randSplit(iota_(n),g,3):uniformTree(iota_(n),g);cnt.assign(T.size(),0);for(int x:post(T))cnt[x]=T.l[x]<0?1:cnt[T.l[x]]+cnt[T.r[x]];L=0;while((1<<L)<n)L++;for(int t=1;t<=5;t++){Tt=t;maxr=0;Out o=opp(T,T.root);maxx=max(maxx,maxr-(2*t-1));}}
printf("random hosts: clade steps %ld violations %ld max(rooted_transv-(2t-1))=%d\n",nclades,viol,maxx);return 0;}
int oldmain(int c,char**v){int nmax=atoi(v[1]);Rng g(20261222);
  // self-test of the MAST programs against brute force over all subsets
  for(int it=0;it<400;it++){int n=2+g()%8;Tree S=it%2?uniformTree(shuf(n,g),g):randSplit(shuf(n,g),g,3),T=uniformTree(shuf(n,g),g);int r=0,a=0;for(int s=1;s<1<<n;s++){vector<char>k(n);int z=0;for(int i=0;i<n;i++)if(s>>i&1)k[i]=1,z++;Tree x=restrict_(S,k),y=restrict_(T,k);if(z>r&&canon(x,x.root)==canon(y,y.root))r=z;if(z>a&&ucanon(x)==ucanon(y))a=z;}
    if(r!=Rmast(S,T)||a!=Amast(S,T)||(int)Rset(S,T).size()!=r){puts("SELFTEST FAIL");return 1;}}
  puts("MAST self-test vs brute force: 400 pairs, n<=9, OK");
  for(int n:{16,40,100,256,700,1500}){if(n>nmax)break;for(int kind=0;kind<9;kind++){Tree T;string nm;switch(kind){case 0:T=uniformTree(iota_(n),g);nm="uniform";break;case 1:T=randSplit(iota_(n),g,0);nm="randsplit";break;case 2:T=randSplit(iota_(n),g,1);nm="near-comb";break;case 3:T=balanced(iota_(n));nm="balanced";break;case 4:T=comb(iota_(n));nm="comb";break;case 5:T=randSplit(iota_(n),g,3);nm="mixture";break;case 6:{int q=0;T=hostTd(n<100?1:2,2+(n>200)*2,n<100?n/2:(int)sqrt(n)/(2+(n>200)*2),q);nm="T_d";break;}
    case 7:{int q=0;int s=max(2,(int)sqrt(n));vector<Tree> b;for(int i=0;i<s;i++){VI z;for(int j=0;j<s;j++)z.push_back(q++);b.push_back(balanced(z));}Tree t;int c=t.add(b[0]);for(int i=1;i<s;i++){int x=t.add(b[i]);c=t.join(x,c);}T=t;nm="comb-of-bal";break;}
    default:{int q=0;function<int(Tree&,int)> f=[&](Tree&t,int m)->int{if(m<=2){int a=t.leaf(q++);if(m<2)return a;int b=t.leaf(q++);return t.join(a,b);}int h=m/2;int cc=f(t,max(1,h/8));int rem=m-max(1,h/8);while(rem>0){int s=max(1,rem/3);int x=f(t,s);cc=t.join(x,cc);rem-=s;}return cc;};Tree t;f(t,n);T=t;nm="recursive-comb";}}
    int nn=leaves(T).size();cnt.assign(T.size(),0);for(int x:post(T))cnt[x]=T.l[x]<0?1:cnt[T.l[x]]+cnt[T.r[x]];L=0;while((1<<L)<nn)L++;
    for(int t=1;t<=5;t++){if((1<<t)>=2*nn)break;Tt=t;maxr=maxJr=maxJa=maxGroups=0;tight1=0;Out o=opp(T,T.root);int j=(L+t-1)/t;double P=(2*t+1)*(2*L+2),Q=(1<<t)*(2*L+2),s=0;for(int i=0;i<j;i++)s+=pow(P,i);CHECK(o.R<=pow(P,j)&&o.A<=1+Q*s,"(3)");
      VI ls=leaves(o.U);sort(ls.begin(),ls.end());CHECK((int)ls.size()==nn&&ls==iota_(nn),"labels");
      printf("n=%d %-14s t=%d R=%d A=%d maxgroups=%d rooted_transv=%d(<=2t-1=%d) blocktransv R%d A%d (J=%d) tight(1)=%.2f\n",nn,nm.c_str(),t,o.R,o.A,maxGroups,maxr,2*t-1,maxJr,maxJa,2*L+2,tight1);}fflush(stdout);}}
  printf("clade steps checked %ld, violations %ld\n",nclades,viol);}
