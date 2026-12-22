// Nonrigorous tree builder. Ordinary double arithmetic.
#include <bits/stdc++.h>
using namespace std;
struct I{double l,h; I(double a=0):l(a),h(a){} I(double a,double b):l(a),h(b){} double w(){return h-l;}};
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
I operator*(I a,I b){auto v=minmax({a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h});return {v.first,v.second};}
I operator/(I a,I b){return a*I(1/b.h,1/b.l);}
I sq(I a){return a*a;}
I angle(I a,I b,I c){
 I co=(sq(b)+sq(c)-sq(a))/(2*b*c);
 return {acos(clamp(co.h,-1.,1.)),acos(clamp(co.l,-1.,1.))};
}
double p,m,n,K,z,B,C;
const double delta=M_PI/sqrt(12);
using Box=array<I,4>;
int type;
double last;
double cost(int h,I t,I gap){
 double u=max(0.,t.h),v=max(0.,-t.l);
 if(h==0)return max(min(.22*u,.047),max(min(.185*v,.058),.05*v));
 if(h==2)return max(min(p*u,.019),z*v);
 return max({min(p*u,.019),min(.042*u,.031),min(m*v,.026),min(n*v+B*gap.h,C),min(.062*v,.042),.025*v});
}
double rate(int h,I t,double bonus){
 if(h==0)return max(.22*t.h,-.185*t.l);
 if(h==2)return max(p*t.h,-z*t.l);
 return max({p*t.h,-m*t.l,max(0.,-n*t.l)+bonus});
}
char test(Box X){
 I r=X[3],R[3],a[3],L[3],S[3],Q[3];
 for(int i=0;i<3;i++)R[i]=i<type?r:I(1);
 bool edge=false;
 double H[3];
 for(int i=0;i<3;i++){
  int h=type-(i<type);
  H[i]=h==0?.5:h==1?.45:.42;
  L[i]=R[(i+1)%3]+R[(i+2)%3];a[i]=L[i]+X[i];
  S[i]=sq(a[i]);Q[i]=sq(R[i]);
  edge|=X[i].h>=H[i];
  if(X[i].l>2*r.h+1e-7)return 'x';
 }
 I F=(a[0]+a[1]+a[2])*(a[0]+a[1]-a[2])*(a[1]+a[2]-a[0])*(a[2]+a[0]-a[1]);
 if(F.h<=0)return '?';
 I T(sqrt(max(0.,F.l)),sqrt(F.h));
 if(!edge){
  for(int i=0;i<3;i++){a[i].l=L[i].l;S[i]=sq(a[i]);}
  double top=sqrt(((a[0]+a[1]+a[2])*(a[0]+a[1]-a[2])*(a[1]+a[2]-a[0])*(a[2]+a[0]-a[1])).h);
  bool good=1;
  for(int i=0;i<3;i++){
   int j=(i+1)%3,k=(i+2)%3;
   I v=(S[i]+S[j]-S[k])/a[i],w=(S[i]+S[k]-S[j])/a[i];
   I de=(delta*a[i]*(S[j]+S[k]-S[i])-2*a[i]*Q[i]+v*Q[j]+w*Q[k])*.5;
   double du=0;
   for(int l=0;l<type;l++)du+=rate(type-1,l==i?2*a[i]:l==j?0-v:0-w,type==2&&i==2?B*top:0);
   if(de.l<du+1e-6)good=0;
  }
  if(good)return 'd';
  for(int i=0;i<3;i++){a[i]=L[i]+X[i];S[i]=sq(a[i]);}
 }
 double tiny=T.l;T.l=max(T.l,1e-13);
 I s(max({X[0].l,X[1].l,X[2].l})/2,r.h);
 double U=0;
 for(int i=0;i<3;i++)if(X[i].h>=H[i]){
  int j=(i+1)%3,k=(i+2)%3,h=type-(i<type);
  I A=S[j]+S[k]-S[i]+Q[j]+Q[k]-2*Q[i];
  I M=(R[j]-R[k])*(S[j]-S[k])/S[i];
  if((j<type)==(k<type))M=0;
  I N=L[i]-2*R[i];
  if(type==0||type==3){A=S[j]+S[k]-S[i];N=0;}
  auto dist=[&](I t){return (A+2*t*N+(2*t+L[i])*M)*a[i]/(2*T);};
  I D=dist(s);
  double ma=sqrt(max(0.,(pow(2*r.h+L[i].h,2)-S[i].l)*.25));
  if(D.l>ma+1e-6||D.h< -ma-1e-6)return 'x';
  D.h=min(D.h,ma);
  double q=h==0?.13:h==1?.19:.16;
  U+=q*(X[i].l>H[i]+1e-8?D.h:max(0.,D.h));
 }
 if(tiny<.01)return '?';
 I E=delta*(T/4-I(sqrt(((R[0]+R[1]+R[2])*R[0]*R[1]*R[2]).l),sqrt(((R[0]+R[1]+R[2])*R[0]*R[1]*R[2]).h)));
 if(type==1||type==2){
  int i=type==1?0:2,j=(i+1)%3,k=(i+2)%3;
  E=E+(type==1?.5:-.5)*(1-sq(r))*(angle(a[i],a[j],a[k])-angle(L[i],L[j],L[k]));
 }
 for(int i=0;i<type;i++){
  int j=(i+1)%3,k=(i+2)%3;
  U+=cost(type-1,angle(a[i],a[j],a[k])-angle(L[i],L[j],L[k]),X[2]);
 }
 last=E.l-U;
 return last>2e-7?'v':'?';
}
string tree;
void rec(Box X,int depth){
 char c=test(X);
 if(c!='?'){tree+=c;return;}
 int i=0;
 for(int j=1;j<4;j++)if(X[j].w()*(j==3?3:1)>X[i].w())i=j;
 if(depth>80||tree.size()>30000000){
  cerr<<"failed "<<type<<" "<<tree.size()<<" "<<last<<"\n";
  for(I x:X)cerr<<setprecision(10)<<x.l<<" "<<x.h<<"\n";exit(1);
 }
 tree+='0'+i;
 double mid=(X[i].l+X[i].h)/2; Box Y=X;Y[i].h=X[i].l=mid;
 rec(Y,depth+1);rec(X,depth+1);
}
int main(int argc,char**argv){
 double a,b;
 while(cin>>a>>b>>p>>m>>n>>K>>z>>B>>C){
 cout<<a<<" "<<b<<" "<<p<<" "<<m<<" "<<n<<" "<<K<<" "<<z<<" "<<B<<" "<<C<<"\n";
 for(auto x:{&a,&b,&p,&m,&n,&K,&z,&B,&C})*x/=10000;
 for(type=0;type<=3;type++){
 if(argc>1&&type!=atoi(argv[1]))continue;
 tree.clear(); rec({I(0,1),I(0,1),I(0,1),I(a,b)},0);
 cerr<<a<<" "<<type<<" "<<tree.size()<<"\n";
 cout<<tree<<"\n";
 }
 }
}
