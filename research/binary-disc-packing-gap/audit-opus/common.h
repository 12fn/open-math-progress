// AUDIT: floating model coded from the text of proof.md. The support centre is obtained by solving the
// tangency quadratic directly, not from the proof's formula (3).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <random>
#include <vector>
#include <map>
#include <set>
#include <array>
#include <algorithm>
using namespace std;
const double PI=acos(-1.),DD=PI/sqrt(12.);
const int TB[11][9]={{4532,4570,1141,1092,1030,7107,270,542,303},{4570,4610,1070,1142,1068,7007,270,561,299},{4610,4650,1003,1198,1110,6905,270,582,295},{4650,4690,943,1260,1156,6806,270,605,291},{4690,4730,888,1331,1206,6710,350,576,287},{4730,4770,839,1411,1263,6616,350,606,283},{4770,4810,794,1504,1327,6525,350,639,279},{4810,4850,752,1612,1399,6437,430,626,275},{4850,4880,714,1699,1454,6351,430,652,271},{4880,4900,687,1762,1493,6288,470,645,268},{4900,4917,670,1824,1531,6247,470,664,266}};
struct Par{double P,M,N,K,Z,B,C;}; 
Par par(int s){return{TB[s][2]/1e4,TB[s][3]/1e4,TB[s][4]/1e4,TB[s][5]/1e4,TB[s][6]/1e4,TB[s][7]/1e4,TB[s][8]/1e4};}
int slabOf(double r){for(int i=0;i<11;i++)if(r<=TB[i][1]/1e4)return i;return 10;}
double ang(double a,double b,double c){return acos(max(-1.,min(1.,(b*b+c*c-a*a)/(2*b*c))));}
double charge(const Par&p,int h,double dth,double g){double u=max(0.,dth),v=max(0.,-dth);
 if(h==0)return max({min(.22*u,.047),min(.185*v,.058),.05*v});
 if(h==1)return max({min(p.P*u,.019),min(.042*u,.031),min(p.M*v,.026),min(p.N*v+p.B*g,p.C),min(.062*v,.042),.025*v});
 return max(min(p.P*u,.019),p.Z*v);}
const double HH[3]={.5,.45,.42},WW[3]={.13,.19,.16};
double area(double a,double b,double c){double F=(a+b+c)*(b+c-a)*(c+a-b)*(a+b-c);return F>0?sqrt(F)/4:-1;}
// signed distances for all sides given s by coordinates; returns candidate s roots
int support(const double*R,const double*a,double*sr){double x=R[0],y=R[1],z=R[2],A=a[0],b=a[1],c=a[2];
 double X=(A*A+c*c-b*b)/(2*A),Y=sqrt(max(0.,c*c-X*X)); // j=(0,0) k=(A,0) i=(X,Y)
 double p0=(A*A+(y-z)*(y+z))/(2*A),p1=(y-z)/A;
 double q0=(c*c-2*X*p0-x*x+y*y)/(2*Y),q1=(-2*X*p1-2*x+2*y)/(2*Y);
 double qa=p1*p1+q1*q1-1,qb=2*(p0*p1+q0*q1-y),qc=p0*p0+q0*q0-y*y; int n=0;
 if(fabs(qa)<1e-14){if(qb!=0)sr[n++]=-qc/qb;return n;}
 double di=qb*qb-4*qa*qc;if(di<0)return 0;di=sqrt(di);double t=-.5*(qb+(qb>0?di:-di));sr[n++]=t/qa;if(t!=0)sr[n++]=qc/t;return n;}
double sdist(const double*R,const double*a,double s,int i){int j=(i+1)%3,k=(i+2)%3;double A=a[i],b=a[j],c=a[k],x=R[i],y=R[j],z=R[k];
 double X=(A*A+c*c-b*b)/(2*A),Y=2*area(a[0],a[1],a[2])/A,ox=(A*A+(y+s)*(y+s)-(z+s)*(z+s))/(2*A);
 return (c*c-2*X*ox-(x+s)*(x+s)+(y+s)*(y+s))/(2*Y);}
// slack of inequality (2)
double slack(int ty,double r,const Par&p,const double*w,double s,double*parts=nullptr){double R[3],L[3],a[3];int h[3];
 for(int i=0;i<3;i++){R[i]=i<ty?r:1;h[i]=ty-(i<ty);} for(int i=0;i<3;i++){L[i]=R[(i+1)%3]+R[(i+2)%3];a[i]=L[i]+w[i];}
 double S=area(a[0],a[1],a[2]),S0=area(L[0],L[1],L[2]);double E=DD*(S-S0),J=0,ed=0;
 for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3;double d=ang(a[i],a[j],a[k])-ang(L[i],L[j],L[k]);E-=.5*R[i]*R[i]*d;if(i<ty)J+=charge(p,h[i],d,ty==2?w[2]:0);
  if(w[i]>HH[h[i]])ed+=WW[h[i]]*sdist(R,a,s,i);}
 return E-J-ed;}
