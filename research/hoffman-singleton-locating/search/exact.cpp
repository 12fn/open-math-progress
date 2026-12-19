#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=uint64_t;
const U FULL=(1UL<<50)-1;
const int NT=110;
inline int pop(U a){ return __builtin_popcountll(a); }
inline int bit(U a){ return __builtin_ctzll(a); }
#define FORSET(i,m) for(U i=(m);i;i&=i-1)
struct Cand{U x,z;}; // independent set, missing
vector<Cand> pool[NT];
int indexT[51][51],cntT,n[NT],m[NT];
U adj[50],look[5][1024];
inline U neighbors(U x){
 U y=0;for(int i=0;i<5;i++)y|=look[i][(x>>(10*i))&1023];return y;
}
void edge(int i,int j){adj[i]|=1UL<<j;adj[j]|=1UL<<i;}
void enumset(U x,U z,U left,int k){
 if(x){
   int t=indexT[k][pop(z)];
   if(!t){t=indexT[k][pop(z)]=++cntT;assert(t<NT);n[t]=k;m[t]=pop(z);}
   pool[t].push_back({x,z});
 }
 while(left){int v=bit(left);left&=left-1;U mask=~(adj[v]|(1UL<<v));
    enumset(x|(1UL<<v),z&mask,left&mask,k+1);}
}
struct Perm{unsigned char p[50];U operator()(U x)const{
   U ans=0;FORSET(i,x)ans|=1UL<<p[bit(i)];return ans;
}};
vector<Perm> group;
struct Node{map<int,Node> ch;int maxsum=-1;};
Node root;
int cap[NT][6],a[6]; U rankT[NT];
long profiles;
void setup(int depth,int lo,int left,int balance){
 if(depth==6){
   if(left||balance<0)return;
   for(int j:{4,3,5,2}){
     int b[6],r=0;
     for(int i=0;i<6;i++){int t=a[i];r+=cap[t][j];b[i]=m[t]+cap[t][j]-cap[t][j-1];}
     sort(b,b+6);if(accumulate(b,b+j,0)<r)return;
   }
   profiles++;
   int q[6];copy(a,a+6,q);sort(q,q+6,[](int x,int y){return rankT[x]<rankT[y];});
   Node *cur=&root;
   for(int i=0;i<4;i++){
     cur=&cur->ch[q[i]];
     int s=0;for(int j=i+1;j<6;j++)s+=m[q[j]];
     cur->maxsum=max(s,cur->maxsum);
   }
   return;
 }
 for(int j=lo;j<=cntT;j++){
   if(n[j]>left || n[j]+15*(5-depth)<left)continue;
   a[depth]=j;setup(depth+1,j,left-n[j],balance+m[j]-cap[j][5]);
 }
}
struct First{int type;Cand c;vector<Perm> stab;};
vector<First> firsts;
void init(){
  for(int i=0;i<25;i++){
    edge(i,i/5*5+(i+1)%5);edge(i+25,25+i/5*5+(i+2)%5);
    for(int j=0;j<5;j++)edge(i,25+j*5+(i%5+25-j*(i/5))%5);
  }
  for(int i=0;i<5;i++)for(int j=1;j<1024;j++)look[i][j]=look[i][j&(j-1)]|adj[i*10+bit(j)];
  enumset(0,FULL,FULL,0);
  for(int t=1;t<=cntT;t++){
    rankT[t]=(U(pool[t].size())<<(15-n[t]+12)) + n[t]*64+m[t];
    for(int j=0;j<=5;j++){
        int r=1<<(5-j),s=n[t];cap[t][j]=max({0,s-r,2*s-(2+j)*r,3*s-(3+2*j+j*(j-1)/2)*r});
    }
  }
  setup(0,1,50,0);
  FILE* f=fopen("search/aut.bin","rb");assert(f);
  Perm h;while(fread(&h,1,50,f)==50)group.push_back(h);fclose(f);
  for(auto& [t,r]:root.ch){
    unordered_set<U> known;
    for(auto c:pool[t]){
      if(known.count(c.x))continue;
      vector<Perm> st;
      for(auto& g:group){U y=g(c.x);known.insert(y);if(y==c.x)st.push_back(g);}
      firsts.push_back({t,c,move(st)});
    }
    assert(known.size()==pool[t].size());
  }
  cerr<<"profiles "<<profiles<<" firsts "<<firsts.size()<<"\n";
}
struct List{
  vector<Cand> arr;
  vector<U> avoid[50];
  void build(){
    int w=(arr.size()+63)/64;
    for(auto& v:avoid)v.assign(w,~U(0));
    if(w&&arr.size()%64)for(auto& v:avoid)v.back()=(1UL<<(arr.size()%64))-1;
    for(int j=0;j<(int)arr.size();j++)FORSET(i,arr[j].x)avoid[bit(i)][j/64]^=1UL<<(j%64);
  }
  template<class F> inline void each(U x,F f)const{
    const U *v[16];int k=0;
    FORSET(i,x)v[k++]=avoid[bit(i)].data();
    for(int w=0;w<(int)avoid[0].size();w++){
      U z=v[0][w];for(int j=1;j<k;j++)z&=v[j][w];
      FORSET(i,z)f(arr[w*64+bit(i)]);
    }
  }
};
struct Stat{
   U pairs=0,triples=0,tpass=0,quads=0,qpass=0,leaves=0;
};
struct Task{
 int id,bt;U reps;
};
struct Solver{
 Stat stat;
 Cand A,B,C,D;
 int at,bt,ct,dt;
 const First *rep;
 vector<List> L1,L2;
 U X,rem,ab,abc;
 bool init2[NT];
 // Test the three-column prefix. R is the residual vertex set.
 inline int partial(U R){
   U live=neighbors(R);
   U Y=(R&live)&~(A.z|B.z|C.z);
   if(pop(Y)>9)return 999;
   int cost=3*pop((~live)&FULL)-pop(R&~live);
   auto cell=[&](U S,int mult)->int{
      int k=pop(S&live);
      if(k>mult||pop(S&~live)>1)return 999;
      return k<=1?0:k-1+max(0,k-4);
   };
   auto own=[&](U P,U Q,U S){
      return cell(P&~(Q|S),7)+cell(P&Q&~S,7)+cell(P&S&~Q,7)+cell(P&Q&S,7);
   };
   cost+=own(A.x,B.z,C.z)+own(B.x,A.z,C.z)+own(C.x,A.z,B.z);
   if(cost>=999)return cost;
   U pat[8]={R};
   int l=1;
   for(U mask:{A.z,B.z,C.z}){
     for(int j=0;j<l;j++){pat[j+l]=pat[j]&mask;pat[j]&=~mask;}
     l*=2;
   }
   for(auto S:pat){
     int k=pop(S&live);if(k>9||pop(S&~live)>3)return 999;
     cost+=max(0,k-3);
   }
   return cost;
 }
 void third(Cand c,const Node &r){
   if(ct==bt&&c.x<B.x)return;
   stat.triples++;
   C=c;abc=ab|C.x;
   int need=partial(FULL^abc);
   if(need>r.maxsum)return;
   stat.tpass++;
   for(auto& [t,d]:r.ch){
     if(need>m[t]+d.maxsum)continue;
     if(!init2[t]){
        auto &l=L2[t]; l.arr.clear();
        L1[t].each(B.x,[&](Cand y){if(t!=bt||y.x>B.x)l.arr.push_back(y);});
        l.build();init2[t]=true;
     }
     dt=t;
     L2[t].each(c.x,[&](Cand e){
        if(t==ct&&e.x<c.x)return;
        fourth(e,d);
     });
   }
 }
 void fourth(Cand e,const Node&d){
   stat.quads++;
   U allmiss=A.z|B.z|C.z|e.z;
   if(pop(allmiss)<30)return;
   U R=FULL^(abc|e.x);
   U live=neighbors(R);
   if(pop(R&live&~allmiss)>2)return;
   if(pop(A.x&live&~allmiss)>3||pop(B.x&live&~allmiss)>3||
      pop(C.x&live&~allmiss)>3||pop(e.x&live&~allmiss)>3)return;
   // A zero residual degree permits only the empty residual set.
   // Positive residual degree permits three sets inside and the
   // other colour only outside (for a fixed own colour).
   U Z[4]={A.z,B.z,C.z,e.z};
   for(U f:{R,A.x,B.x,C.x,e.x}){
      int p=f==R?2:3,q=f==R?2:1;
      while(f){
        U x=f&-f,s=f;
        for(U z:Z)s&=x&z?z:~z;
        if(pop(s&live)>p||pop(s&~live)>q)return;
        f^=s;
      }
   }
   stat.qpass++;D=e;
   finish(R);
 }
 void finish(U R);
 void second(Cand b,const Node&r){
    for(auto& perm:rep->stab)if(perm(b.x)<b.x)return;
    stat.pairs++;
    Stat pre=stat;
    memset(init2,0,sizeof init2);
    B=b;ab=A.x|B.x;
    for(auto& [t,c]:r.ch){
       ct=t;L1[t].each(b.x,[&](Cand z){third(z,c);});
    }
    if(cert)fprintf(cert,"%d %d %lu %lu %lu %lu %lu %lu\n",n[bt],m[bt],B.x,stat.triples-pre.triples,stat.tpass-pre.tpass,stat.quads-pre.quads,stat.qpass-pre.qpass,stat.leaves-pre.leaves);
 }
 FILE *cert=nullptr;
 void run(int id,int selected,int stride){
    if(stride==1){char path[100];sprintf(path,"certificate/%02d.txt",id);cert=fopen(path,"w");assert(cert);}
    rep=&firsts[id];A=rep->c;at=rep->type;
    if(cert)fprintf(cert,"%d %d %lu %lu\n",n[at],m[at],A.x,rep->stab.size());
    L1.resize(NT);L2.resize(NT);
    bool ready[NT]={};
    for(auto& [t,b]:root.ch.at(at).ch){
       if(selected&&t!=selected)continue;
       for(auto& [tf,c]:b.ch){
          auto make=[&](int k){if(!ready[k]){
             ready[k]=true;
             for(auto w:pool[k])if(!(w.x&A.x))L1[k].arr.push_back(w);
             L1[k].build();
          }};
          make(tf);
          for(auto& [tt,d]:c.ch)make(tt);
       }
       bt=t;int counter=0;
       for(auto w:pool[t])if(!(w.x&A.x)&&counter++%stride==0)second(w,b);
    }
 }
};
void Solver::finish(U R){
 // Split residual components into two independent classes.
 U un=R,side[2]={},cc[50];int k=0;
 while(un){
    U L=un&-un,T=0;
    while(true){
       U w=neighbors(L)&R;
       if(w&L)return;
       T=w;
       U y=(neighbors(T)&R)|L;
       if(y&T)return;
       if(y==L)break;
       L=y;
    }
    side[0]|=L;side[1]|=T;cc[k++]=L|T;un&=~(L|T);
 }
 for(U mask=0;mask<(1UL<<(k-1));mask++){
    if(mask){U y=cc[bit(mask)];side[0]^=y;side[1]^=y;}
    if(!side[1])continue;
    stat.leaves++;
    U F[6]={A.x,B.x,C.x,D.x,side[0],side[1]};
    U N[6]={FULL^(A.x|A.z),FULL^(B.x|B.z),FULL^(C.x|C.z),
         FULL^(D.x|D.z),neighbors(side[0]),neighbors(side[1])};
    bool ok=true;
    for(int j=0;j<6&&ok;j++){
       FORSET(i,F[j]){
         if(!(i&(i-1)))break;
         U x=i&-i,y=i^x;
         for(U l:N)y&=(l&x)?l:~l;
         if(y){ok=false;break;}
       }
    }
    if(ok){
       for(int i=0;i<50;i++)for(int j=0;j<6;j++)if(F[j]>>i&1)printf("%d",j);
       puts("");fflush(stdout);exit(0);
    }
 }
}
int main(int argc,char**argv){
 init();
 if(argc<2){
    for(int i=0;i<firsts.size();i++){auto& f=firsts[i];
      printf("%d %d/%d %lu %lu\n",i,n[f.type],m[f.type],f.c.x,f.stab.size());}
    return 0;
 }
 int start=atoi(argv[1]),stop=atoi(argv[2]),stride=atoi(argv[3]);
 if(stop<0)stop=firsts.size();
 double st=omp_get_wtime();
 #pragma omp parallel for schedule(dynamic)
 for(int i=start;i<stop;i++){
   double b=omp_get_wtime();Solver s;
   s.run(i,0,stride);
   if(s.cert)fclose(s.cert);
   Stat &v=s.stat;
   printf("%d %d/%d %lu %lu %lu %lu %lu %lu %.3f %.3f\n",i,n[firsts[i].type],m[firsts[i].type],v.pairs,v.triples,v.tpass,v.quads,v.qpass,v.leaves,omp_get_wtime()-b,omp_get_wtime()-st);fflush(stdout);
 }
}
