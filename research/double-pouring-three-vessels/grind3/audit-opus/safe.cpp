// Independent M-safety checker (audit-opus). Written from scratch.
// A triple is M-safe if no state reachable in 0..M pours has two equal entries
// (pour: entries u<=v -> 2u, v-u). Exact for SAFE verdicts (sound over-approximation);
// a reported HIT may be spurious (over-approximation) and is then re-examined exactly.
//
// Phase A: vessel 0 (content x=a*2^j) has only ever doubled. Track label 1 (y); vessel 2 is s-y,
// s=n-x. With T=2^k (k = pair pours between vessels 1,2), y = T*b - m*s - a*W for an integer
// m in [0,T) and integer W>=0. Moves: x->y: W += (m+1)2^j, j++; x->z: W += m 2^j, j++;
// pair: W *= 2, m = 2m or 2m+1, k++. For each (j,k,m) we keep the hull [lo,hi] of possible W
// (superset of the true set). Linear constraints are intersected exactly.
// Phase B: once vessel 1 or 2 pours INTO vessel 0 (vessel 0 is larger), the three contents are
// affine in W over an interval; we run a generic interval-splitting DFS.
#include <bits/stdc++.h>
using namespace std;
typedef __int128 L;
static string s128(L v){ if(v==0) return "0"; bool neg=v<0; if(neg) v=-v; string s; while(v){s+=char('0'+(int)(v%10)); v/=10;} if(neg) s+='-'; reverse(s.begin(),s.end()); return s; }
static L fdiv(L a, L b){ L q=a/b; if((a%b!=0)&&((a<0)!=(b<0))) q--; return q; } // floor
static L cdiv(L a, L b){ return -fdiv(-a,b); }
L n; int M; L A_, B_; long long hits=0; long long spurious=0; long long nodesB=0; bool verbose=false;
struct Hit { int depth; string what; };
vector<Hit> hitlist;
// affine family: v_i(W) = P[i] + D[i]*W, W in [lo,hi]
struct Fam { L P[3], D[3]; L lo, hi; };
typedef tuple<int,int,L> Key;
vector<map<Key,pair<L,L>>> hull; // hull[d][key]
set<tuple<int,int,int,L,L>> failed; // memo of non-realizable (j,k,m,W) [depth implied]
bool exact(int j,int k,L m,L W){ // is (j,k,m,W) reached by a valid path? exact backward search
  if(j==0&&k==0) return m==0&&W==0;
  int d=j+k; auto it=hull[d].find({j,k,m}); if(it==hull[d].end()) return false;
  if(W<it->second.first||W>it->second.second) return false;
  auto mk=make_tuple(j,k,0,m,W); if(failed.count(mk)) return false;
  L a=A_, b=B_;
  auto valid=[&](int jj,int kk,L mm,L WW,int mv)->bool{ L x=a<<jj, s=n-x; L T=(L)1<<kk; L y=T*b-mm*s-a*WW; if(!(y>0&&y<s)) return false;
    if(mv==0) return x<y; if(mv==1) return x<s-y; if(mv==2) return 2*y<s; return 2*y>s; };
  if(j>0){ L J=(L)1<<(j-1);
    L Wp=W-(m+1)*J; if(Wp>=0 && valid(j-1,k,m,Wp,0) && exact(j-1,k,m,Wp)) return true;
    Wp=W-m*J; if(Wp>=0 && valid(j-1,k,m,Wp,1) && exact(j-1,k,m,Wp)) return true; }
  if(k>0 && W%2==0){ L mp=m>>1; int mv=(m&1)?3:2; if(valid(j,k-1,mp,W/2,mv) && exact(j,k-1,mp,W/2)) return true; }
  failed.insert(mk); return false; }
int ctxj,ctxk; L ctxm; bool inB=false;
void report(int depth, const string& w, L W=-1, int j=-1,int k=-1, L m=0){
  // phase-A hit: (j,k,m,W) given. phase-B hit: use exit context.
  if(inB){ j=ctxj;k=ctxk;m=ctxm; }
  if(W>=0 && j>=0){ if(!exact(j,k,m,W)){ spurious++; return; } }
  hits++; printf("HIT n=%s M=%d first confirmed tie at depth %d: %s\n", s128(n).c_str(), M, depth, w.c_str()); exit(1); }
// generic DFS on families; check ties at current state, then branch if depth<M
void dfsB(const Fam& f, int depth){
  nodesB++;
  if(f.lo>f.hi) return;
  // tie check for each pair
  for(int i=0;i<3;i++) for(int j=i+1;j<3;j++){
    L c0=f.P[i]-f.P[j], c1=f.D[i]-f.D[j]; // diff = c0 + c1 W
    if(c1==0){ if(c0==0) { report(depth,"B identical-pair",-1); return; } }
    else if(c0 % c1 == 0){ L w=-c0/c1; if(w>=f.lo && w<=f.hi){ report(depth,"B tie W="+s128(w),w); } }
  }
  if(depth==M) return;
  for(int i=0;i<3;i++) for(int j=i+1;j<3;j++){
    int o=3-i-j;
    L c0=f.P[i]-f.P[j], c1=f.D[i]-f.D[j];
    // region where v_i < v_j : c0 + c1 W < 0 ; region v_i > v_j : >0
    // compute W-interval for <0
    auto sub=[&](bool ilessj){
      L lo=f.lo, hi=f.hi;
      // want sign*(c0+c1W) > 0 with sign = ilessj? -1 : +1
      L A0 = ilessj? -c0 : c0, A1 = ilessj? -c1 : c1; // need A0 + A1 W >= 1
      if(A1==0){ if(A0<1) return; }
      else if(A1>0){ lo=max(lo, cdiv(1-A0,A1)); }
      else { hi=min(hi, fdiv(1-A0,A1)); }
      if(lo>hi) return;
      int sm = ilessj? i : j, lg = ilessj? j : i;
      Fam g; g.lo=lo; g.hi=hi;
      g.P[sm]=2*f.P[sm]; g.D[sm]=2*f.D[sm];
      g.P[lg]=f.P[lg]-f.P[sm]; g.D[lg]=f.D[lg]-f.D[sm];
      g.P[o]=f.P[o]; g.D[o]=f.D[o];
      dfsB(g, depth+1);
    };
    sub(true); sub(false);
  }
}
int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"usage: safe a b c M [-v]\n");return 2;}
  L a=stoll(argv[1]), b=stoll(argv[2]), c=stoll(argv[3]); M=atoi(argv[4]); verbose=argc>5;
  if(a<=0||b<=0||c<=0){puts("BAD nonpositive");return 2;}
  if(M>60 || a+b+c > ((L)1<<63)){puts("BAD range (overflow guard)");return 2;}
  n=a+b+c; A_=a; B_=b; hull.assign(M+2,{});
  // phase A keyed by (j,k,m) at depth d=j+k
  map<tuple<int,int,L>, pair<L,L>> cur, nxt;
  cur[{0,0,(L)0}]={0,0};
  for(int d=0; d<=M; d++){
    nxt.clear();
    // record (validity-restricted) hulls at this depth for exact refinement
    for(auto& [key,iv]:cur){ auto [j,k,m]=key; L x=a<<j, s=n-x; if(s<=0) continue; L T=(L)1<<k; L V=T*b-m*s;
      L lo=max(iv.first, cdiv(V-s+1,a)), hi=min(iv.second, fdiv(V-1,a)); if(lo<=hi) hull[d][key]={lo,hi}; }
    auto add=[&](int j,int k,L m,L lo,L hi){ if(lo>hi) return; auto key=make_tuple(j,k,m); auto it=nxt.find(key);
      if(it==nxt.end()) nxt[key]={lo,hi}; else { it->second.first=min(it->second.first,lo); it->second.second=max(it->second.second,hi);} };
    for(auto& [key,iv] : cur){
      auto [j,k,m]=key; L lo=iv.first, hi=iv.second;
      L x=a<<j; L s=n-x; if(s<=0) continue; L T=(L)1<<k;
      L V=T*b - m*s; // y = V - a W
      // restrict to 0<y<s (true states satisfy it; a zero would need a prior tie)
      lo=max(lo, cdiv(V-s+1, a)); hi=min(hi, fdiv(V-1,a));
      if(lo>hi) continue;
      // ties: y==x, z==x (y==s-x), y==z (2y==s)
      if((V-x)%a==0){ L w=(V-x)/a; if(w>=lo&&w<=hi) report(d,"A y=x j="+to_string(j)+" k="+to_string(k)+" m="+s128(m)+" W="+s128(w),w,j,k,m); }
      if((V-(s-x))%a==0){ L w=(V-s+x)/a; if(w>=lo&&w<=hi) report(d,"A z=x j="+to_string(j)+" k="+to_string(k)+" m="+s128(m)+" W="+s128(w),w,j,k,m); }
      if(s%2==0 && (V-s/2)%a==0){ L w=(V-s/2)/a; if(w>=lo&&w<=hi) report(d,"A y=z j="+to_string(j)+" k="+to_string(k)+" m="+s128(m)+" W="+s128(w),w,j,k,m); }
      if(d==M) continue;
      L J=(L)1<<j;
      // x->y : x<y  <=> V - aW > x <=> W <= floor((V-x-1)/a)
      { L l2=lo, h2=min(hi, fdiv(V-x-1,a)); if(l2<=h2) add(j+1,k,m,l2+(m+1)*J,h2+(m+1)*J); }
      // x->z : x<z <=> y < s-x <=> V-aW <= s-x-1 <=> W >= ceil((V-s+x+1)/a)
      { L l2=max(lo, cdiv(V-s+x+1,a)), h2=hi; if(l2<=h2) add(j+1,k,m,l2+m*J,h2+m*J); }
      // pair: y<z <=> 2(V-aW) < s <=> W >= ceil((2V-s+1)/(2a)) -> m'=2m ; y>z <=> W <= floor((2V-s-1)/(2a)) -> m'=2m+1
      { L l2=max(lo, cdiv(2*V-s+1,2*a)), h2=hi; if(l2<=h2) add(j,k+1,2*m,2*l2,2*h2); }
      { L l2=lo, h2=min(hi, fdiv(2*V-s-1,2*a)); if(l2<=h2) add(j,k+1,2*m+1,2*l2,2*h2); }
      // reversal y->x: y < x <=> W >= ceil((V-x+1)/a): (x-y, 2y, z)
      { L l2=max(lo, cdiv(V-x+1,a)), h2=hi; if(l2<=h2){ Fam f; f.lo=l2; f.hi=h2;
          // y = V - aW, z = s - V + aW, x const
          f.P[0]=x-V; f.D[0]=a; f.P[1]=2*V; f.D[1]=-2*a; f.P[2]=s-V; f.D[2]=a; ctxj=j;ctxk=k;ctxm=m;inB=true; dfsB(f,d+1); inB=false;} }
      // reversal z->x: z < x <=> s-V+aW < x <=> W <= floor((x-s+V-1)/a): (x-z, y, 2z)
      { L l2=lo, h2=min(hi, fdiv(x-s+V-1,a)); if(l2<=h2){ Fam f; f.lo=l2; f.hi=h2;
          f.P[0]=x-s+V; f.D[0]=-a; f.P[1]=V; f.D[1]=-a; f.P[2]=2*(s-V); f.D[2]=2*a; ctxj=j;ctxk=k;ctxm=m;inB=true; dfsB(f,d+1); inB=false;} }
    }
    swap(cur,nxt);
  }
  if(hits==0){ printf("SAFE n=%s M=%d nodesB=%lld spurious_refuted=%lld\n", s128(n).c_str(), M, nodesB, spurious); return 0; }
  printf("HIT n=%s M=%d hits=%lld nodesB=%lld spurious_refuted=%lld\n", s128(n).c_str(), M, hits, nodesB, spurious);
  for(auto&h:hitlist) printf("  depth %d %s\n",h.depth,h.what.c_str());
  return 1;
}
