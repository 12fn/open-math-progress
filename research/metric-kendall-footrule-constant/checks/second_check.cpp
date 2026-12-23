// Second program for the scalar inequality of proof.md, section 6, in whole-number arithmetic only.
// It was written after reading interval_check.cpp and shares no code with it. No floating point is used in any decision.
//
// Claim checked: 1 + max_q S(b,x,y,z;q) + max_r T(b,x,y,z;r) <= target, for 0<=b,x,y<=1 and 0<=z<=y, where x=1/X=alpha, y=1/(1+|Y|), z=1/Z.
//   S = (1+p x-p q)^+ (1+n q/(f+l G g)) + n/(f+l G x) top(x,1-p q),   n=1-l b z, f=1-l, g=q/|Y| in [x,1], q<=|Y|,
//       G=(1+b^2(y-z)+(1-y)t^2)/2, t=max(b,1-1/x+|Y|/q)
//   T = (1+p b z-p r)^+ (1+m r/(f+l H h)) + m/(f+l H z) top(b z,1-p r), m=1-l x, H=1-x/2, h=max(z, r x/(1-b x)), r<=1/x-1+(1-b)y
//   top(u,e)=max over 0<=w<=u of w(e+p u-p w), and 0 when e+p u<=0
// with p=83/200 and l=23/40. Every number is a whole multiple of 1/O. dn() rounds down, up() rounds up, and each factor is taken at
// its worst end over the box, so the value found is an upper bound on the whole box.
//
// usage: second_check TN TD [slabs k]   target TN/TD; with "slabs k" only the part k/slabs<=b<=(k+1)/slabs
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
typedef uint64_t N;typedef __int128 I;
static const N O=N(1)<<26;                                   // all values below stay under 32*O, so every product is below 2^63
static inline N dn(N a,N b){return a/b;}
static inline N up(N a,N b){return (a+b-1)/b;}
static inline N mul(N a,N b){return a*b>>26;}                // down
static inline N mulU(N a,N b){return (a*b+O-1)>>26;}         // up
static inline N sub(N a,N b){return a>b?a-b:0;}
// top(u,1-pq): value u(1-pq) if the free maximum lies beyond u, else D^2/(4p) with D=1+pu-pq (this second value is always an upper bound)
static inline N top(N u,N q,N D200){                         // D200 = 200 D in units 1/O, positive
  if(166*u<=D200)return mulU(u,up(200*O-83*q,200));          // here 1-pq >= pu >= 0
  N D=up(D200,200);return up(mulU(D,D)*50,83);}
struct Box{N lo[4],hi[4];};                                  // b,x,y,z
struct Side{                                                 // data of one side, fixed on the box
  bool first;N b0,x0,y0,y1,u,num,G0,ylim,low,end;
  // upper bound on the piece [q0,q1]; 0 if the piece holds no admissible point or the first factor is not positive
  N val(N q0,N q1)const{
    N c=200*O+83*u;if(83*q0>=c)return 0;N D=c-83*q0,G=G0,s=low;
    if(first){
      if(y0>0&&q0*y0>(O-y0)*O)return 0;                      // q<=|Y|<=1/y0-1
      N t=b0;
      if(x0>0&&y1>0){                                        // t >= 1-1/x0+(1/y1-1)/q1, rounded down
        N A=O+(q1?std::min(31*O,dn(dn((O-y1)*O,y1)>31*O?31*O*O:dn((O-y1)*O,y1)*O,q1)):0),B=up(O*O,x0>O/31?x0:O/31);
        if(x0>O/31&&A>B)t=std::max(t,std::min(O,A-B));}
      G+=mul(O-y1,mul(t,t))/2;
      if(y0<O)s=std::max(s,std::min(O,dn(q0*y0,O-y0)));
    }else{
      if(q0>end)return 0;
      N d=O-mul(b0,x0);if(d)s=std::max(s,std::min(O,dn(q0*x0,d)));}
    N m=up(num*O,17*O+23*mul(G,s)),k=up(num*O,17*O+23*mul(G,low));      // num=40 n, denominators 40(f+l G s)
    // Two upper bounds. First, every factor at its worst end.
    N P0=mulU(k,top(u,q0,D)),P1=83*q1<c?mulU(k,top(u,q1,c-83*q1)):0,first_=mulU(up(D,200),O+mulU(q1,m))+P0;
    // Second, (1+pu-pq)(1+mq) is concave in q and top is convex in q, so top is at most its chord. The sum is then concave, hence at most
    // its value at the midpoint plus |slope at the midpoint| times half the length. Numerator over 800 O^2, exact in 128-bit whole numbers.
    I a=q0+q1,d=q1-q0,F=I(2)*c-83*a,E=I(2)*O*O+I(m)*a,C=I(400)*O*O;
    I g=(I(m)*F-83*E)*d+(I(P1)-I(P0))*C,z=F*E+(I(P0)+I(P1))*C+(g<0?-g:g);
    return std::min(first_,z<=0?N(0):N(z/(I(800)*O*O))+1);}
  // max over all q>=0: 8 exceeds 1/p+1, so [0,8] is enough. The largest piece is halved again and again.
  N most(int halvings,N stop)const{
    N l[260],h[260],v[260];int c=1;l[0]=0;h[0]=8*O;v[0]=val(0,8*O);
    for(;;){int j=0;for(int i=1;i<c;i++)if(v[i]>v[j])j=i;
      if(v[j]<=stop||c>halvings||h[j]-l[j]<2)return v[j];
      N m=(l[j]+h[j])/2,H=h[j];h[j]=m;v[j]=val(l[j],m);l[c]=m;h[c]=H;v[c]=val(m,H);c++;}}
};
static N bound(Box&B,int k){                                 // 0 if the box holds no admissible point
  N*l=B.lo,*h=B.hi;h[3]=std::min(h[3],h[2]);l[2]=std::max(l[2],l[3]);if(l[2]>h[2]||l[3]>h[3])return 0;
  Side S,T;S.first=true;T.first=false;
  S.b0=T.b0=l[0];S.x0=T.x0=l[1];S.y0=T.y0=l[2];S.y1=T.y1=h[2];
  S.u=h[1];S.num=40*O-23*mul(l[0],l[3]);S.low=l[1];S.end=8*O;
  S.G0=(O+mul(mul(l[0],l[0]),h[2]-h[3]))/2;
  T.u=mulU(h[0],h[3]);T.num=40*O-23*l[1];T.low=l[3];T.G0=O-up(h[1],2);
  T.end=l[1]>O/31?up(O*O,l[1])-O+mulU(O-l[0],h[2]):31*O;
  N a=S.most(k,0),b=T.most(k,0);return O+a+b;}
int main(int c,char**v){
  if(c<3)return 2;
  N TG=dn(O*N(atoi(v[1])),N(atoi(v[2])));
  Box R;for(int i=0;i<4;i++){R.lo[i]=0;R.hi[i]=O;}
  if(c>4){N s=atoi(v[3]),k=atoi(v[4]);R.lo[0]=O/s*k;R.hi[0]=k+1==s?O:O/s*(k+1);}
  std::vector<Box> st{R};long n=0,leaf=0,none=0;N big=0;
  while(!st.empty()){Box B=st.back();st.pop_back();
    if(++n>400000000L){printf("NOT COVERED: gave up after %ld boxes\n",n);return 1;}
    N u=bound(B,12);if(u>TG)u=bound(B,40);if(u>TG&&u<TG+O/50)u=bound(B,250);
    if(!u){none++;continue;}
    if(u<=TG){leaf++;big=std::max(big,u);continue;}
    int k=-1;N best=~N(0);N w=0;for(int i=0;i<4;i++)w=std::max(w,B.hi[i]-B.lo[i]);
    if(w<=O>>13){printf("NOT COVERED: a box of side 1/8192 at b %.4f x %.4f y %.4f z %.4f still has bound %.5f\n",B.lo[0]/(double)O,B.lo[1]/(double)O,B.lo[2]/(double)O,B.lo[3]/(double)O,u/(double)O);return 1;}
    for(int i=0;i<4;i++){if(B.hi[i]-B.lo[i]<w/16||B.hi[i]-B.lo[i]<2)continue;N m=(B.lo[i]+B.hi[i])/2;Box P=B,Q=B;P.hi[i]=m;Q.lo[i]=m;
      N a=std::max(TG,bound(P,12)),b=std::max(TG,bound(Q,12)),s=3*std::max(a,b)+std::min(a,b);if(s<best){best=s;k=i;}}
    N m=(B.lo[k]+B.hi[k])/2;Box P=B,Q=B;P.hi[k]=m;Q.lo[k]=m;st.push_back(P);st.push_back(Q);}
  printf("COVERED (whole numbers) target %s/%s boxes %ld leaves %ld empty %ld largest leaf bound %.9f\n",v[1],v[2],n,leaf,none,big/(double)O);}
