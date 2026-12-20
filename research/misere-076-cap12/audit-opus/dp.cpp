// Independent audit DP for misere octal 0.76 (written from the octal code, not from the sweep's code).
// Octal 0.d1 d2: d1=7 -> removing 1 token may leave 0,1,2 heaps; d2=6 -> removing 2 may leave 1 or 2 heaps.
// Usage: dp CAP W   computes misere P/N for all positions with heaps<=CAP and weight<=W.
// Then: compares against the claimed rule L (cap 12 only), and runs quotient row counts.
#include <bits/stdc++.h>
using namespace std;
int CAP, W;
vector<vector<long long>> ways;           // ways[k][t]: vectors over sizes 1..k with weight<=t
vector<uint8_t> P;
typedef array<int,13> B;
long long rk(const B& x){ long long r=0; int room=W; for(int k=CAP;k>=1;--k){int after=room-k*x[k]; r+=ways[k][room]-(after>=0?ways[k][after]:0); room=after;} return r; }
int weight(const B&x){int s=0;for(int k=1;k<=CAP;k++)s+=k*x[k];return s;}
// options: replace heap n by u+v (u<=v), n=u+v+1 (any), or n=u+v+2 with u+v>0
bool computeP(B x){
  bool any=false;
  for(int n=1;n<=CAP;n++){ if(!x[n])continue; x[n]--;
    for(int t=1;t<=2;t++){ int rem=n-t; if(rem<0)continue; if(t==2&&rem==0)continue;
      for(int u=0;2*u<=rem;u++){ int v=rem-u; if(u)x[u]++; if(v)x[v]++; any=true;
        bool op=P[rk(x)]; if(u)x[u]--; if(v)x[v]--; if(op){ return false; } } }
    x[n]++; }
  return any; // no move: player to move wins in misere -> N
}
// claimed rule from proof.md table
bool L(const B&x){
  if(CAP!=12) return false;
  long a=x[1]+x[4]+x[6]+x[9], b=x[3]+x[4]+x[8]+x[9], c=x[5], e=x[7], h=x[10], i=x[11], j=x[12];
  long d=e-j; int t1=(a+i)&1,t2=(b+c+h)&1,t3=(b+e+j)&1; int T=t1*4+t2*2+t3;
  if(b==0&&c==0&&h==0&&i==0&&(d>=0||(e==0&&j==1))) return T==4||T==5;
  if(b==0&&c==0&&h==0&&i==0) return T==0;
  if(b==0&&c==0&&h==0&&i>0) return (T==0&&(d<=-2||(e==0&&j==0&&i>=2)))||(T==5&&d>0&&e>=2);
  if(b==0&&h==0&&e==0&&j==0&&c>0&&i==1) return T==2;
  return T==0;
}
vector<B> all; long long nbad=0;
void gen(B&x,int k,int room){ if(k==0){ long long r=rk(x); if(r!=(long long)P.size()){fprintf(stderr,"rank err\n");exit(1);} bool p=computeP(x); P.push_back(p); if(CAP==12&&p!=L(x)){ if(nbad<10){printf("MISMATCH");for(int k=1;k<=12;k++)printf(" %d",x[k]);printf(" P=%d\n",p);} nbad++;} return;}
  for(int n=0;k*n<=room;n++){x[k]=n; gen(x,k-1,room-k*n);} x[k]=0; }
void enumAll(B&x,int k,int room,int maxw,vector<B>&out){ if(k==0){out.push_back(x);return;} for(int n=0;k*n<=room;n++){x[k]=n;enumAll(x,k-1,room-k*n,maxw,out);} x[k]=0;}
int main(int argc,char**argv){ CAP=atoi(argv[1]); W=atoi(argv[2]);
  ways.assign(CAP+1,vector<long long>(W+1,0)); for(int t=0;t<=W;t++)ways[0][t]=1;
  for(int k=1;k<=CAP;k++)for(int t=0;t<=W;t++) ways[k][t]=ways[k-1][t]+(t>=k?ways[k][t-k]:0);
  P.reserve(ways[CAP][W]); B x{}; gen(x,CAP,W);
  fprintf(stderr,"computed %zu positions\n",P.size());
  long long np=0; for(auto v:P) np+=v; printf("cap %d W %d positions %zu P-count %lld\n",CAP,W,P.size(),np);
  if(CAP==12){ // compare with L on every position
    printf("rule mismatches over all %zu positions: %lld\n",P.size(),nbad);
    // staircase family
    for(int m=1;m<=8;m++)for(int k=1;k<=8;k++){ B z{}; z[1]=1;z[7]=m;z[12]=k; if(weight(z)>W)continue; bool p=P[rk(z)]; if(p!=(k<=m)) printf("STAIRCASE FAIL m=%d k=%d P=%d\n",m,k,p); else printf("stair m=%d k=%d P=%d ok\n",m,k,p);}
  }
  // quotient row count: rows = positions of weight<=RW, tests = positions of weight<=W-RW
  int RW=argc>3?atoi(argv[3]):W/2;
  vector<B> rows,tests; B y{}; enumAll(y,CAP,RW,RW,rows); enumAll(y,CAP,W-RW,W-RW,tests);
  // to keep cost bounded, subsample tests if huge
  mt19937 g(12345); if(tests.size()>4000){ shuffle(tests.begin()+1,tests.end(),g); // keep many small tests too
    vector<B> small; for(auto&t:tests) if(weight(t)<=20) small.push_back(t); tests.resize(3000); tests.insert(tests.end(),small.begin(),small.end()); }
  map<vector<uint8_t>,B> sig;
  for(auto&r:rows){ vector<uint8_t> s(tests.size()); for(size_t q=0;q<tests.size();q++){ B z; for(int k=0;k<=12;k++) z[k]=r[k]+tests[q][k]; s[q]=P[rk(z)]; } if(!sig.count(s)) sig[s]=r; }
  printf("distinct rows: rows weight<=%d (%zu), tests weight<=%d (%zu used): %zu\n",RW,rows.size(),W-RW,tests.size(),sig.size());
  if(argc>4){ for(auto&kv:sig){ printf("rep:"); for(int k=1;k<=CAP;k++) printf(" %d",kv.second[k]); printf("\n"); } }
}
