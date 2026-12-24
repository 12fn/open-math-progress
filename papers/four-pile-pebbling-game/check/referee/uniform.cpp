// Second program for the uniform induction step, all k >= 4 at once. Shares no code with ../verify.cpp.
#include "dfa.h"
#include "table.h"
vector<D> pool; unordered_map<string,int> pidx; map<array<int,3>,int> opc; size_t biggest=0; int MUT=0;
typedef array<int,4> Q; typedef array<N,4> R;
N K=N::var(4); Tab<N,B>* tab;
B base; // k>=4, 0<=a..d<=k  (tracks are a,b,c,d,k of the ORIGINAL position)
// membership in S of an unsorted position: sort quotients, then disjunction over all orders of equal-quotient piles
B Sany(Q q,R r){ static map<pair<Q,vector<long>>,int> memo; vector<long>kk;for(auto&x:r){for(int c:x.u)kk.push_back(c);kk.push_back(x.c);} auto mk=make_pair(q,kk);auto it=memo.find(mk);if(it!=memo.end())return{it->second};
  array<int,4>p{0,1,2,3}; B res=B::constant(false);
  do{ bool ok=true;for(int i=0;i<3;i++)if(q[p[i]]<q[p[i+1]])ok=false; if(!ok)continue;
    int s[4];for(int i=0;i<4;i++)s[i]=q[p[i]]; B ord=base;for(int i=0;i<3;i++)if(s[i]==s[i+1])ord=ord&le(r[p[i+1]],r[p[i]]);
    if(ord.empty())continue; res=res|(ord&tab->S(s,r[p[0]],r[p[1]],r[p[2]],r[p[3]])); }while(next_permutation(p.begin(),p.end()));
  memo[mk]=res.id;return res;}
struct Mv{B cond;Q q;R r;};
vector<Mv> moves(Q q,R r){vector<Mv>o;for(int i=0;i<4;i++)if(q[i]>0)for(int j=0;j<4;j++)if(j!=i){
   B pos=base&lt(N(0),r[j]), zero=base&eq(r[j],N(0)); Q a=q;a[i]--;
   if(!zero.empty()){R s=r;s[j]=K;o.push_back({zero,a,s});}
   if(!pos.empty()){Q b=a;b[j]++;R s=r;s[j]=r[j]-N(1);o.push_back({pos,b,s});}} return o;}
int main(int c,char**v){ if(c>1)MUT=atoi(v[1]); tab=new Tab<N,B>{K}; R r;for(int i=0;i<4;i++)r[i]=N::var(i);
  base=le(N(4),K);for(int i=0;i<4;i++)base=base&le(r[i],K);
  // self-test of library against integer arithmetic (incl. atoms with odd constants, negative coefficients)
  mt19937 g(7); long tests=0; for(int it=0;it<3000;it++){N f;for(int j=0;j<NV;j++)f.u[j]=(int)(g()%7)-3;f.c=(int)(g()%25)-12; N e=f;e.u[1]+=1; B A=leq0(f),E=ev(f),X=eq(f,e+N(2)),Y=(A&!E)|X;
    for(int t=0;t<200;t++){long x[NV],w=f.c,y=e.c+2;int bits=1+g()%12;for(int j=0;j<NV;j++){x[j]=g()&((1L<<bits)-1);w+=f.u[j]*x[j];y+=e.u[j]*x[j];}
      bool ok=run(A.id,x)==(w<=0)&&run(E.id,x)==(w%2==0)&&run(X.id,x)==(w==y)&&run(Y.id,x)==((w<=0&&w%2!=0)||w==y);tests++;if(!ok){puts("LIBRARY SELF-TEST FAILED");return 2;}}}
  printf("library self-test ok (%ld)\n",tests);
  int bad=0,pat=0,trivialS=0; bool verbose=c<=2;
  // machine for T (losses on other parity) at a one-move successor, then F(T)
  for(int A=7;A>=0;A--)for(int b=min(A,7-A);b>=0;b--)for(int C=min(b,7-A-b);C>=0;C--)for(int d=min(C,7-A-b-C);d>=0;d--){pat++;
    Q q{A,b,C,d}; B dom=base; for(int i=0;i<3;i++)if(q[i]==q[i+1])dom=dom&le(r[i+1],r[i]); int qq[4]={A,b,C,d}; dom=dom&tab->par(qq,r[0],r[1],r[2],r[3]);
    B claim=dom&tab->S(qq,r[0],r[1],r[2],r[3]);
    B F=dom; int nm=0,n2=0;
    for(auto&m:moves(q,r)){nm++; B reach=B::constant(false); // successor has an option in S
       for(auto&w:moves(m.q,m.r)){n2++;reach=reach|(m.cond&w.cond&Sany(w.q,w.r));}
       F=F&(!m.cond|reach);}
    B miss=F&!claim, extra=claim&!F; bool e=!miss.empty()||!extra.empty(); bad+=e; trivialS+=claim.empty();
    // upper region: losses in S with total > 7k+5
    int s=A+b+C+d; N m=r[0]+r[1]+r[2]+r[3]+N(s); for(int i=0;i<s;i++)m=m+K; N lim(5);for(int i=0;i<7;i++)lim=lim+K;
    B hi=claim&lt(lim,m)&!tab->paired(qq,r[0],r[1],r[2],r[3]); B fam=B::constant(false);
    if(A==4&&s==4)fam=!ev(K)&eq(r[1],r[0]+N(2))&eq(r[2],r[1])&eq(r[3],r[1]);
    if(A==3&&b==1&&C==1&&d==0)fam=!ev(K)&eq(r[0],K-N(1))&eq(r[1],K)&eq(r[2],K)&eq(r[3],N(0));
    fam=fam&dom&lt(lim,m); bool he=hi.id!=fam.id; if(he&&MUT==0)bad++;
    N t77=lim+N(2); B at=claim&ev(K)&eq(m,t77); // even k: any loss at 7k+7 ?
    N t86=lim+N(1)+K; B at86=claim&!ev(K)&eq(m,t86); B p86=dom&!ev(K)&eq(m,t86)&tab->paired(qq,r[0],r[1],r[2],r[3]);
    if(!at.empty()&&MUT==0){bad++;puts("loss at 7k+7");} if(at86.id!=p86.id&&MUT==0){bad++;puts("8k+6 not paired");}
    if(verbose){printf("%d%d%d%d first=%d second=%d dom=%s claimstates=%zu miss=%d extra=%d above7k+5=%s",A,b,C,d,nm,n2,dom.empty()?"EMPTY":"ok",claim.empty()?0:pool[claim.id].t.size(),!miss.empty(),!extra.empty(),he?"BAD":hi.empty()?"none":"family");
      if(e){long x[5];B y=miss.empty()?extra:miss;witness(y.id,x);printf(" witness r=(%ld,%ld,%ld,%ld) k=%ld",x[0],x[1],x[2],x[3],x[4]);}puts("");fflush(stdout);}
  }
  printf("MUT=%d patterns=%d emptyS=%d BAD=%d machines=%zu biggest=%zu\n",MUT,pat,trivialS,bad,pool.size(),biggest);return bad!=0;}
