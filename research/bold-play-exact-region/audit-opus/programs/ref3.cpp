// independent referee tester. usage: ref mode ...
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef long double L;
struct G{ L a,r,w,b;};
static L Bv(const G&g,L x){ // orbit evaluation
  L acc=0,m=1; for(int i=0;i<400&&m>1e-19L;i++){ if(x>=1) return acc+m; if(x<=0) return acc;
    L y=x/g.b; if(y>=1){acc+=m*g.w;m*=1-g.w;x=(y-1)/g.r;} else {m*=g.w;x=y;} } return acc;}
static L wcrit(L a,L r){ L d=(1-r)/(r*r),p=1/(1+r),lo=.5L,hi=p; L b=(1+a)/(1+r);
  for(int i=0;i<90;i++){L w=(lo+hi)/2;G g{a,r,w,b}; if((1-w)*(1-w)*Bv(g,d)>=w*(2*w-1)) lo=w; else hi=w;} return lo;}
// jump points of B: minimal fortunes for each terminating word, cheapest first
static vector<L> jumps(const G&g,size_t N){ set<L> done; priority_queue<pair<L,L>> q; vector<L> out; q.push({1,1});
  // explore by mass = prob weight of the continuing branch (largest first)
  set<L> seen; while(!q.empty()&&out.size()<N){auto [m,x]=q.top();q.pop(); if(!seen.insert(x).second)continue; out.push_back(x);
    q.push({m*g.w,g.b*x}); L h=g.b+g.r*g.b*x; if(h<1) q.push({m*(1-g.w),h});} out.push_back(0); sort(out.begin(),out.end()); return out;}
struct Res{L ex,x,y;};
static D Bd(D b,D r,D w,D x){D acc=0,m=1;for(int i=0;i<300&&m>1e-15;i++){if(x>=1)return acc+m;if(x<=0)return acc;D y=x/b;if(y>=1){acc+=m*w;m*=1-w;x=(y-1)/r;}else{m*=w;x=y;}}return acc;}
static Res step(const G&g,size_t N){ D b=g.b,r=g.r,w=g.w,q=1-w; typedef array<D,3> A; priority_queue<A> pq; vector<pair<D,D>> o; pq.push({1,1,1}); o.push_back({0,0});
  while(!pq.empty()&&o.size()<N){auto t=pq.top();pq.pop(); D m=t[0],x=t[1],v=t[2]; if(x<1)o.push_back({x,v}); pq.push({m*w,b*x,w*v}); D h=b+r*b*x; if(h<1-1e-12&&x<1) pq.push({m*q,h,w+q*v});}
  sort(o.begin(),o.end()); Res R{-1,0,0}; for(auto&X:o) for(auto&Y:o){ if(Y.first>X.first)break; D f=b*(X.first+r*Y.first); D al=b*(1+r); if(f>=al-1e-9)break; if(f<1-1e-12)continue; if(X.first==0)continue; if(Y.first==0)continue; D e=w*X.second+q*Y.second-(w+q*Bd(b,r,w,(f+1e-12-b)/(r*b))); if(e>R.ex)R={e,X.first,Y.first};} return R;}
// frontier value iteration, probabilities rounded (down/up) to 1/M.
static vector<L> frontier(const G&g,int M,int n,bool up){D ww=g.w,bb=g.b,rr=g.r; // c[k]=min fortune with prob >=k/M
  vector<D> c(M+1); // up: start from upper bound V<=f/(1+a) => cost (1+a)k/M ; k=M cost 1
  for(int k=0;k<=M;k++) c[k]= up? min((D)((1+g.a)*k/M),(D)1.0):(k?1.0:0.0);
  for(int it=0;it<n;it++){ vector<D> d(M+1,1.0); d[0]=0;
    for(int i=0;i<=M;i++){ if(!up && i<M && c[i]==c[i+1]) continue; // keep highest prob at a cost
      for(int j=0;j<=i;j++){ if(!up&&j<M&&c[j]==c[j+1]) continue; D f=bb*(c[i]+rr*c[j]); if(f>=1) break;
        D v=ww*i+(1-ww)*j; int k= up? min(M,(int)ceil(v-1e-9)):(int)floor(v+1e-9); if(f<d[k]) d[k]=f; }}
    for(int k=M-1;k>=0;k--) d[k]=min(d[k],d[k+1]);
    D ch=0; for(int k=0;k<=M;k++) ch=max(ch,fabs(c[k]-d[k])); 
    if(up) for(int k=0;k<=M;k++) d[k]=max(d[k],c[k]); // sup-solution decreasing
    c=d; if(ch==0) break; }
  return vector<L>(c.begin(),c.end());}
int main(int ac,char**av){ string m=av[1]; mt19937_64 R(getenv("SEED")?atoi(getenv("SEED")):12345); uniform_real_distribution<D> U(0,1); cout<<setprecision(10);
 if(m=="step"){ int T=atoi(av[2]); size_t N=atoi(av[3]); int nopt=0,nfail=0,bad=0,miss=0; L mxopt=-1,mnfail=9; 
  for(int t=0;t<T;t++){ L r,a,w; int kind=t%6; 
   if(kind<3){ r=.62+.37*U(R); L as=r+r*r-1; a=as*U(R); L wc=wcrit(a,r),p=1/(1+r); L e=powl(10,-1-6*U(R)); 
     w= kind==0? wc-e*(wc-.5L): kind==1? wc: wc+e*(p-wc);} 
   else { r= kind==3? .62+.37*U(R): .03+.96*U(R); L as=r+r*r-1,p=1/(1+r); a= kind==3? as+ (r-as)*powl(10,-1-6*U(R)) : max((L)1e-4,as)+(r-max((L)1e-4,as))*U(R); if(a>=r)continue; w= kind==5? .5L+(p-.5L)*U(R):p; }
   G g{a,r,w,(1+a)/(1+r)}; if(w<=.5L) continue; L d=(1-r)/(r*r); bool ok= kind==1|| g.b>=r || (1-w)*(1-w)*Bv(g,d)>=w*(2*w-1);
   Res q=step(g,N); if(ok){nopt++; if(q.ex>mxopt)mxopt=q.ex; if(q.ex>1e-11L){bad++; cout<<"VIOL "<<kind<<" "<<r<<" "<<a<<" "<<w<<" "<<q.ex<<" "<<q.x<<" "<<q.y<<"\n";}}
   else {nfail++; if(q.ex<=1e-11L){miss++; } else mnfail=min(mnfail,q.ex);} }
  cout<<"opt "<<nopt<<" maxexcess "<<mxopt<<" bad "<<bad<<" | fail "<<nfail<<" notfound "<<miss<<" min found "<<mnfail<<"\n"; }
 if(m=="ds"){ int T=atoi(av[2]);size_t N=atoi(av[3]); L mx=-1; for(int t=0;t<T;t++){ L r=.02+.97*U(R),p=1/(1+r); L w= t%3==0?p*(1-1e-4L):.5L+(p-.5L)*U(R); G g{0,r,w,p}; Res q=step(g,N); mx=max(mx,q.ex);} cout<<"DS zero-inflation max excess "<<mx<<"\n"; }
 if(m=="vi"){ int T=atoi(av[2]),M=atoi(av[3]); 
  for(int t=0;t<T;t++){ L r,a,w; int kind=t%4; if(kind<2){ r=.65+.33*U(R); L as=r+r*r-1; a=max((L).03,as*(L)(.1+.85*U(R))); L wc=wcrit(a,r),p=1/(1+r); w= kind==0? max((L).5001,wc-.002L): min(p,wc+(p-wc)*(L)(.1+.9*U(R)));}
   else if(kind==2){ r=.65+.33*U(R); L as=r+r*r-1; a=as+.002L*(r-as); w=1/(1+r);} else { r=.05+.5*U(R); a=r*(.05+.9*U(R)); w=1/(1+r);} 
   G g{a,r,w,(1+a)/(1+r)}; L d=(1-r)/(r*r); L De= g.b<r? max((L)0,w*(2*w-1)-(1-w)*(1-w)*Bv(g,d)):0;
   int n=min(400,(int)(log(1e6)/log1p((double)a))+1); auto lo=frontier(g,M,n,false), up=frontier(g,M,n,true); L gl=-1,gu=-1;
   for(int k=1;k<M;k++){ if(lo[k]<1&&lo[k]>0) gl=max(gl,(L)k/M-Bv(g,lo[k]+1e-13L)); }
   for(int k=1;k<=M;k++) if(up[k]<1) gu=max(gu,(L)k/M-Bv(g,up[k]-1e-13L>0?up[k]+1e-13L:0));
   int mm=0;L t0=(1-g.b)/(r*g.b),bp=1; while(bp>=t0){bp*=g.b;mm++;}
   L LB=powl(w,2*mm+1)*(1-w)*De, UB=De>0?(1+a)*w*(1-w)*De/(a*g.b*g.b*(2*w-1)):0;
   printf("%d r=%.4Lf a=%.4Lf w=%.5Lf b-r=%.4Lf Delta=%.3Le | G in [%.5Lf,%.5Lf]  Thm6 [%.2Le,%.2Le] %s\n",kind,r,a,w,g.b-r,De,gl,gu,LB,UB,(gu<LB||gl>UB+0?"CONFLICT":"ok")); }}
 if(m=="wc"){ L r=atof(av[2]),as=r+r*r-1; L prev=9; int inc=0; L tot=0; for(int i=1;i<20000;i++){ L w=wcrit(as*i/20000,r); if(prev<9&&w>=prev) inc++; if(prev<9)tot+=prev-w; prev=w;} cout<<"r "<<r<<" nonstrict steps "<<inc<<" total drop "<<tot<<" near0 "<<wcrit(as*1e-6L,r)<<" p "<<1/(1+r)<<" near a* "<<prev<<" w* "<<wcrit(as,r)<<"\n"; }
}
