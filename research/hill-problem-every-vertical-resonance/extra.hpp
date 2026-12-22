// Quartic polynomial evaluated along four input columns. Order i<=j<=k<=l.
#include <array>
using Q2=array<B,10>;
using Q4=array<B,35>;
int slot[10][10];
void init(){
 int idx[4][4][4][4]={},h=0;
 for(int i=0;i<4;i++)for(int j=i;j<4;j++)for(int k=j;k<4;k++)for(int l=k;l<4;l++)
    idx[i][j][k][l]=h++;
 int a=0;
 for(int i=0;i<4;i++)for(int j=i;j<4;j++,a++){
   int b=0;
   for(int k=0;k<4;k++)for(int l=k;l<4;l++,b++){
    int r[]={i,j,k,l};sort(r,r+4);slot[a][b]=idx[r[0]][r[1]][r[2]][r[3]];
   }
 }
}
Q2 pairprod(const B* x,const B* y){
 Q2 z;int a=0;
 for(int i=0;i<4;i++)for(int j=i;j<4;j++) {
  z[a]=x[i]*y[j]; if(i!=j)z[a]+=x[j]*y[i]; a++;
 }
 return z;
}
Q2 operator+(Q2 x,const Q2& y){for(int i=0;i<10;i++)x[i]+=y[i];return x;}
Q2 operator*(Q2 x,B y){for(auto& b:x)b=b*y;return x;}
void acc(Q4& out,const Q2& a,const Q2& b){
 for(int i=0;i<10;i++)for(int j=0;j<10;j++)out[slot[i][j]]+=a[i]*b[j];
}
Q4 integral;
struct Node{B t,w;};
vector<Node> nodes;
I readint(){
 string s;cin>>s;I n;
 if(!cin||s.size()>110||__gmpz_set_str(&n,s.c_str(),10))exit(2);
 return n;
}
B hor(const P& p,const B& x){
 B z=p.back();for(int j=int(p.size())-2;j>=0;--j)z=z*x+p[j];return z;
}
I variation(const P& p){
 I s;for(int i=int(p.size())-1;i>=1;--i)s=(s+p[i].norm())*3;return s;
}
bool good(const P& p,int n){
 I r=p[0].m-p[0].r-variation(p);return !(r*n<U);
}
void add_step(const P& u,const P& f,const P& m,const P& D2,const P& Q,const P& G,
              B e,B length,const vector<Mat>& A,const I& err,const I& bound){
 B b=e*e;
 for(auto nd:nodes){
   Mat W=A.back();
   for(int j=int(A.size())-2;j>=0;--j)
     for(int l=0;l<16;++l)W.v[l]=W.v[l]*nd.t+A[j].v[l];
   for(auto& x:W.v)x.r+=err;
   B w=hor(m,nd.t),t=hor(u,nd.t),d=hor(Q,nd.t).root().inv();
   B mn=t*hor(f,nd.t)*d;
   B scale=nd.w*length*d.div(2),k=B(1)-b+b*w*w*3;
   auto X=W.v,Y=W.v+4,P1=W.v+8,P2=W.v+12;
   Q2 xx=pairprod(X,X),xy=pairprod(X,Y),q=xx+pairprod(Y,Y);
   Q2 L=pairprod(X,P2)+pairprod(Y,P1)*B(-1);
   Q2 wd=(pairprod(P1,P1)+pairprod(P2,P2)+q*k+xx*(b*w*w*(-12))+L*(e*w*(-4)))*(-w*hor(G,nd.t).inv());
   Q2 s=wd+q;
   B lam=-b*(B(1)-w)*(B(1)+w*2)*hor(D2,nd.t).inv();
   acc(integral,L,(L*lam+xy*(b*w*mn*24)+s*(e*(-4)))*scale);
   acc(integral,s,s*(b*w*scale*3));
   acc(integral,xx,(wd+s)*(b*w*scale*(-12)));
 }
 // Interpolation error. bound units U. nodes.size()=68.
 I rem=(bound*bound*bound*bound).down(3*bits+3*int(nodes.size())-82)+unit;
 for(auto& x:integral)x.r+=rem;
}
