// Regular hinged design with n pins, computed exactly modulo a 60-bit prime p with p = 1 mod 27720.
// Written by the second AI referee (Anthropic Claude); only the main function was shortened for this page.
// Build and run: g++ -O2 -o regular_pins regular_pins.cpp && ./regular_pins 5 9
// For each n in the given range (at most 12) and one primitive n-th root of unity it prints
//   ord0, ordinf   orders of the return polynomial at both ends (n+1 each is expected)
//   length         closed loops counted with multiplicity
//   distinct_z1    distinct first coordinates
//   distinct_s     distinct values of s, a proved lower bound by section 4 of symmetry.md
// Closed loops of the n edge equations F_i(z_i,z_{i+1})=0 on circles, mod a 60-bit prime.
// For each z1 the endpoint form is propagated edge by edge; R(z1) vanishes exactly at closed loops.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef unsigned __int128 U; typedef vector<u> V;
u p;u add(u a,u b){a+=b;return a>=p?a-p:a;}u sub(u a,u b){return a>=b?a-b:a+p-b;}u mul(u a,u b){return (U)a*b%p;}
u pw(u a,u e){u r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}u inv(u a){return pw(a,p-2);}
bool prime(u n){if(n%2==0)return 0;u d=n-1;int s=0;while(d%2==0)d/=2,s++;p=n;for(u a:{2,3,5,7,11,13,17,19,23,29,31,37}){u x=pw(a,d);if(x==1||x==n-1)continue;bool ok=0;for(int i=1;i<s;i++){x=mul(x,x);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
mt19937_64 rg(20261222);u rnd(){return rg()%(p-2)+1;}
int deg(const V&f){int d=f.size()-1;while(d>=0&&!f[d])d--;return d;}
V interp(const V&x,const V&y){int n=x.size();V c=y;for(int k=1;k<n;k++)for(int i=n-1;i>=k;i--)c[i]=mul(sub(c[i],c[i-1]),inv(sub(x[i],x[i-k])));
 V r(n,0);for(int i=n-1;i>=0;i--){for(int j=n-1;j>0;j--)r[j]=sub(r[j-1],mul(r[j],x[i]));r[0]=sub(c[i],mul(r[0],x[i]));}return r;}
V gcd(V a,V b){while(deg(b)>=0){int db=deg(b);u iv=inv(b[db]);for(int i=deg(a);i>=db;i--){u q=mul(a[i],iv);if(q)for(int j=0;j<=db;j++)a[i-db+j]=sub(a[i-db+j],mul(q,b[j]));}swap(a,b);}a.resize(deg(a)+1);return a;}
V der(const V&f){V g(max<int>(1,f.size()-1),0);for(size_t i=1;i<f.size();i++)g[i-1]=mul(i%p,f[i]);return g;}
int n;V a,b,r,t;
// F_i as quadratic in first variable with second fixed (dir 0) or in second with first fixed (dir 1)
void quad(int i,int dir,u v,u q[3]){int j=(i+1)%n;u A=sub(a[i],a[j]),B=sub(b[i],b[j]);
 if(dir){// first=v: (A+v-w)((B v + r_i) w - r_j v) - t v w
  u c=add(A,v),e=add(mul(B,v),r[i]),f=mul(r[j],v);q[0]=sub(0,mul(c,f));q[1]=sub(add(mul(c,e),f),mul(t[i],v));q[2]=sub(0,e);}
 else{// second=v: (A-v+z)((B v - r_j) z + r_i v) - t v z
  u c=sub(A,v),e=sub(mul(B,v),r[j]),f=mul(r[i],v);q[0]=mul(c,f);q[1]=sub(add(mul(c,e),f),mul(t[i],v));q[2]=e;}}
u resq(const V&h,u q[3]){// Res(h of nominal degree d, q) up to sign
 int d=h.size()-1;u iq=inv(q[2]),m1=mul(q[1],iq),m0=mul(q[0],iq);u x=0,y=0;// x+y rho
 for(int i=d;i>=0;i--){u nx=sub(h[i],mul(y,m0)),ny=sub(x,mul(y,m1));x=nx;y=ny;}
 u N=add(sub(mul(x,x),mul(mul(x,y),m1)),mul(mul(y,y),m0));return mul(N,pw(q[2],d));}
V loopform(){int M=(1<<(n+1))+1;V xs(M),ys(M);for(int k=0;k<M;k++){u z=xs[k]=rnd();u q[3];quad(0,1,z,q);V h={q[0],q[1],q[2]};
  for(int i=1;i<n-1;i++){int d=2*(h.size()-1);V X(d+1),Y(d+1);for(int e=0;e<=d;e++){X[e]=rnd();quad(i,0,X[e],q);Y[e]=resq(h,q);}h=interp(X,Y);}
  quad(n-1,0,z,q);ys[k]=resq(h,q);}return interp(xs,ys);}
struct Out{int o0,oi,modes,dz,ds;};
Out run(){V R=loopform();Out o;int D=1<<(n+1),d=deg(R);if(d<0){o={-1,-1,-1,-1,-1};return o;}o.oi=D-d;o.o0=0;while(!R[o.o0])o.o0++;V h(R.begin()+o.o0,R.begin()+d+1);
 // torus z1 next to boundary sites: a1+z=a_nb or b1+r/z=b_nb
 for(int nb:{1,n-1})for(int s=0;s<2;s++){u v;if(!s)v=sub(a[nb],a[0]);else{u w=sub(b[nb],b[0]);if(!w)continue;v=mul(r[0],inv(w));}if(!v)continue;
  while(1){u e=0;for(int i=h.size()-1;i>=0;i--)e=add(mul(e,v),h[i]);if(e||h.size()<2)break;V g(h.size()-1);u c=0;for(int i=h.size()-1;i>0;i--){c=add(h[i],mul(c,v));g[i-1]=c;}h=g;}}
 o.modes=h.size()-1;o.dz=o.modes?o.modes-deg(gcd(h,der(h))):0;
 int N=o.modes;V X(N+1),Y(N+1);u A=sub(a[0],a[1]),B=sub(b[0],b[1]);
 if(N&&B&&A){for(int k=0;k<=N;k++){X[k]=rnd();u q[3]={mul(A,r[0]),sub(add(mul(A,B),r[0]),X[k]),B};Y[k]=resq(h,q);}V E=interp(X,Y);o.ds=deg(E)-deg(gcd(E,der(E)));}else o.ds=-1;return o;}
void gen(){a.resize(n);b=r=t=a;for(int i=0;i<n;i++)a[i]=rnd(),b[i]=rnd(),r[i]=rnd(),t[i]=rnd();}
void pr(const char*s,Out o){printf("%s n=%d ord0=%d ordinf=%d length=%d distinct_z1=%d distinct_s=%d\n",s,n,o.o0,o.oi,o.modes,o.dz,o.ds);fflush(stdout);}
int main(int c,char**v){int lo=c>1?atoi(v[1]):5,hi=c>2?atoi(v[2]):9;u q=(1ull<<60)/27720*27720+1;while(!prime(q))q-=27720;p=q;printf("p=%llu\n",p);
 for(n=lo;n<=hi;n++){gen();u w;do{w=pw(rnd(),(p-1)/n);bool ok=1;for(int e=1;e<n;e++)if(pw(w,e)==1)ok=0;if(ok)break;}while(1);
   for(int i=0;i<n;i++){a[i]=pw(w,i);b[i]=inv(a[i]);r[i]=r[0];t[i]=t[0];}pr("regular",run());}
}
