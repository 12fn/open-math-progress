// Strong branching experiment: optimize a smoothed dual with acceleration.
#include<bits/stdc++.h>
using namespace std;
const int E=325,M=975,H=8125,Q=1400;
struct Col {int a,b;int n;int t[60];double c;};
Col A[H];double b[Q];int m=M;int u[E],v[E];double warm[H];
struct Vec {double a[Q];double &operator[](int i){return a[i];}};
struct Node{
 Vec y; double lb;
 vector<int> fix;vector<double> primal;
};
double x[H];
int ban[H],sel[M];
double dot(Vec& y){
 double s=0;for(int i=E;i<m;i++)s+=y[i]*b[i];return s;
}
double slack(int i,Vec& y){
 auto &a=A[i];double t=a.c-y[a.a]-y[a.b];
 for(int j=0;j<a.n;j++)t-=y[a.t[j]];
 return t;
}
vector<int> av[E];
void build(Node &node){
 fill(ban,ban+H,0);fill(sel,sel+M,-1);
 for(int s:node.fix){
  if(s<0){ban[~s]=1;continue;}
  auto a=A[s];sel[s/25]=sel[a.a]=sel[a.b]=s;
 }
 for(int e=0;e<E;e++){
  av[e].clear();
  for(int i=25*e;i<25*e+25;i++){
    auto &a=A[i];
    if(ban[i] || (sel[e]!=-1&&sel[e]!=i)||(sel[a.a]!=-1&&sel[a.a]!=i)||(sel[a.b]!=-1&&sel[a.b]!=i))continue;
    av[e].push_back(i);
  }
 }
}
double exact(Vec&y){
 double z=dot(y);
 for(int e=0;e<E;e++){
   double v=1e8;
   for(int i:av[e])v=min(v,slack(i,y));
   z+=v;
   y[e]=v;
 }
 return z;
}
struct Sub{
 int e,k,id[25];
};
Sub sub[E];
int ns;
Vec grad;
void refresh(Vec&y){
 ns=0;exact(y);
 for(int e=0;e<E;e++){
  auto &s=sub[ns++];s.k=0;s.e=e;
  for(int h:av[e])if(slack(h,y)-y[e]<14.)s.id[s.k++]=h;
 }
}
double oracle(Vec&y,double mu){
 double v=dot(y);copy(b+E,b+m,grad.a+E);
 for(int t=0;t<ns;t++){
   auto &s=sub[t];double mx=1e9; double r[25];int l=0;
   int ids[25];
   for(int i=0;i<s.k;i++){
     int h=s.id[i];auto &a=A[h]; double val=slack(h,y)-mu*warm[h];
     // proximal penalty 0.5*mu*||x - warm||^2

     if(val<mx+mu){
       mx=min(mx,val);
       int j=l++;
       while(j && r[j-1]>val)ids[j]=ids[j-1],r[j]=r[j-1],j--;
       r[j]=val;ids[j]=h;
     }
   }
   double total=mx+mu;int n=1;
   while(n<l && total>n*r[n])total+=r[n++];
   total/=n;
   for(int j=0;j<n;j++){
      auto &a=A[ids[j]];double w=(total-r[j])/mu;
      v+=w*(r[j]+.5*mu*w);
      x[ids[j]]=w;grad[a.a]-=w;grad[a.b]-=w;
      for(int i=0;i<a.n;i++)grad[a.t[i]]-=w;
   }
 }
 return v;
}
void improve(Node &node,int its,double stop=1e9, double initial=3){
 copy(node.primal.begin(),node.primal.end(),warm);build(node);Vec y=node.y,prev=y,z=y;node.lb=exact(y);double best=node.lb;double mu=.2;
 double alpha=1,L=4;
 for(int k=0;k<its;k++){
   if(k%50==0){refresh(y);}
   mu=initial*pow(.035,double(k)/its); // proximity
   if(k==its-1)fill(x,x+H,0);
   double val=oracle(y,mu);
   Vec g=grad;
   double diff;
   while(true){
     double w=0;diff=0;
     for(int i=E;i<m;i++){
        double p=y[i]+g[i]*(mu/L);
        if(i>=M)p=min(p,0.);
        z[i]=p;
        double d=p-y[i];w+=d*(g[i]-.5*(L/mu)*d);diff+=d*d;
     }
     if(oracle(z,mu)+1e-8>=val+w || L>400)break;
     L*=1.8;
   }
   L*=.96;
   if(k%10==9 || k==its-1){
     double lb=exact(z);
     if(lb>best)best=lb,node.y=z;
     if(best>stop)break;
   }
   double old=alpha;alpha=(1+sqrt(1+4*alpha*alpha))*.5;
   for(int i=E;i<m;i++){
      y[i]=z[i]+(z[i]-prev[i])*((old-1)/alpha);
      if(i>=M)y[i]=min(y[i],0.);
      prev[i]=z[i];
   }
 }
 node.lb=best;if(best<stop){fill(x,x+H,0);oracle(z,mu);node.primal.assign(x,x+H);}
}
Node init(){
 Node nd{};ifstream f("cert/lower.txt"),in("search/input"),w("search/lp.frac");
 int S,T;f>>S>>T;
 fill(b,b+M,1);
 for(int i=0;i<M;i++){f>>nd.y[i];nd.y[i]/=S;}
 for(int e=0;e<E;e++){
   int temp;in>>u[e]>>v[e]>>temp;
   for(int r=0;r<25;r++){int h=e*25+r;auto&a=A[h];a.a=E+26*r+u[e];a.b=E+26*r+v[e];in>>a.c;double z;w>>warm[h]>>z;}
 }
 string a;getline(f,a);while(getline(f,a)){
   istringstream r(a);int c,p,l=0;bool s[M]={};r>>c;
   while(r>>p)s[p]=true,l++;
   for(int h=0;h<H;h++)if(s[A[h].a]&&s[A[h].b])A[h].t[A[h].n++]=m;
   nd.y[m]=-(double)c/S;b[m++]=l/2;
 }
 nd.primal.assign(warm,warm+H); build(nd);nd.lb=exact(nd.y);return nd;
}
string path;
int leaves=0,calls=0;double goal;
int iter=850,strength=6;
ofstream out;
void certify(Node&nd){
 leaves++;
 out<<"L";
 for(int i=E;i<m;i++)out<<" "<<llround(nd.y[i]*10000);
 out<<"\n";out.flush();
}
void prove(Node &nd,int depth=0,double frac=1){
 calls++;
 if(nd.lb>=goal)return certify(nd);
 if(depth>0){
   improve(nd,iter,goal,1.2);
   if(nd.lb>=goal)return certify(nd);
 }
 vector<pair<double,int>>cand;
 build(nd);
 double sums[M]={};
 auto &p=nd.primal;
 for(int i=0;i<H;i++)if(p[i]>1e-5){
   for(int j:{i/25,A[i].a,A[i].b})sums[j]+=p[i]*p[i];
 }
 for(int i=0;i<H;i++)if(p[i]>.15 && p[i]<.85 && !ban[i]&&sel[i/25]<0&&sel[A[i].a]<0&&sel[A[i].b]<0){
   double rel=0;
   for(int j:{i/25,A[i].a,A[i].b})rel+=(sums[j]-p[i]*p[i])/((1-p[i])*(1-p[i]));
   double w=p[i]*(1-p[i])*(1+rel);
   cand.emplace_back(-w,i);
 }
 sort(cand.begin(),cand.end());
 if(cand.empty()){cerr<<"integral? "<<nd.lb<<endl;exit(1);}
 int h=-1;Node winl,winr;
 double quality=-1;
 int tests=(depth<3?strength*3:(goal-nd.lb<14?3:strength));
 for(int t=0;t<min(tests,(int)cand.size());t++){
   int f=cand[t].second;Node l=nd,r=nd;l.fix.push_back(f);r.fix.push_back(~f);
   improve(l,iter/2,goal);improve(r,iter/2,goal);
   double vl=l.lb-nd.lb,vr=r.lb-nd.lb;
   double score=(vl+2)*(vr+2);
   if(score>quality)quality=score,h=f,winl=move(l),winr=move(r);
   if(winl.lb>=goal&&winr.lb>=goal)break;
 }
 out<<"B "<<h<<"\n";
 cerr<<calls<<" "<<leaves<<" "<<depth<<" "<<h<<" "<<fixed<<setprecision(2)<<nd.lb<<" "<<winl.lb<<" "<<winr.lb<<" "<<clock()*1.e-6<<endl;
 if(depth < (int)path.size()){
   prove(path[depth]=='0'?winl:winr,depth+1,frac/2);
 }else{
   prove(winl,depth+1,frac/2);prove(winr,depth+1,frac/2);
 }
 if(depth<=5)cerr<<"# finished depth "<<depth<<" "<<leaves<<" "<<clock()*1.e-6<<endl;
}
int main(int argc,char**argv){
 goal=atoi(argv[1])-.93;out.open(argv[2]);
 auto root=init();if(argc>3)iter=atoi(argv[3]);if(argc>4)strength=atoi(argv[4]);
 if(argc>5)path=argv[5];
 prove(root);
}
