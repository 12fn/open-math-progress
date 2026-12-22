// Column generation on a 15-row fractional packing problem.
#include <bits/stdc++.h>
using namespace std;
using I=long long;
using V=array<int,15>;
int edge[6][6];
V col[50000];
int n;
string show(const V &v){string s;for(int x:v)s+=char('0'+x);return s;}
V parse(string s){while(s.size()<15)s='0'+s; V v;for(int i=0;i<15;i++)v[i]=s[i]-'0';return v;}
double tab[15][16],price[15],dx[15],det;
int basic[15];
double dot(double *a,const V &v){
 double s=0;for(int k=0;k<15;k++)s+=a[k]*v[k];return s;
}
long long scans=0,pivots=0;
double enough=193./202+1e-8;
bool solve(const V &w){
 det=1;
 for(int i=0;i<15;i++){
 basic[i]=i;fill(tab[i],tab[i]+16,0);tab[i][i]=1;tab[i][15]=w[i];
 }
 vector<int> extra;
 for(int step=0;step<500;step++){
 fill(price,price+15,0);double val=0;
 for(int i=0;i<15;i++)if(basic[i]>=75){
 for(int j=0;j<15;j++)price[j]+=tab[i][j];
 val+=tab[i][15];}
 if(val>=enough-1e-9)return true;
 double best=1e-9;int p=-1;
 auto test=[&](int j){double t=(j>=75)-dot(price,col[j]);if(t>best){p=j;best=t;}};
 for(int j=0;j<min(n,180);j++)test(j);
 for(int j:extra)test(j);
 if(p<0){
 scans++;
 for(int j=180;j<n;j++)test(j);
 if(p<0)return false;
 extra.push_back(p);
 }
 int r=-1;double lim=1e12;
 for(int i=0;i<15;i++){
 dx[i]=dot(tab[i],col[p]);
 if(dx[i]>1e-9){
 double q=tab[i][15]/dx[i];
 if(q<lim-1e-9||(abs(q-lim)<1e-9&&(r<0||dx[i]>dx[r])))r=i,lim=q;
 }}
 assert(r>=0);det*=dx[r];
 for(double &x:tab[r])x/=dx[r];
 for(int i=0;i<15;i++)if(i!=r)
 for(int j=0;j<=15;j++)tab[i][j]-=dx[i]*tab[r][j];
 basic[r]=p;pivots++;
 }
 throw runtime_error("cycle");
}
int main(){
 int m=0;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)edge[a][b]=edge[b][a]=m++;
 for(;n<15;n++)col[n][n]=1;
 for(int i=0;i<15;i++)for(int k=0;k<6;k++)
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(edge[a][b]==i&&k!=a&&k!=b){
 col[n][edge[a][k]]=col[n][edge[b][k]]=1;col[n++][i]=-1;
 }
 set<V> line,first;vector<V> ws;
 string s;while(cin>>s)if(s[0]=='L')first.insert(parse(s.substr(1)));else ws.push_back(parse(s));
 for(auto v:first){
 col[n++]=v;
 int a[]={0,1,2,3,4,5};do{
 V u{};int l=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)u[l++]=v[edge[a[i]][a[j]]];
 line.insert(u);
 }while(next_permutation(a,a+6));}
 for(auto v:line)if(!first.count(v))col[n++]=v;
 cerr<<first.size()<<" base "<<line.size()<<" vectors "<<ws.size()<<" cases\n";
 ofstream out("packing.txt");
 for(int j=75;j<n;j++)out<<show(col[j])<<' ';
 out<<"\n";
 int num=0;
 for(V w:ws){
 bool ok;
 ok=solve(w);
 I d=llround(det);assert(d>0);
 I z=0;array<I,15> c{};
 vector<pair<int,I>> y;
 for(int i=0;i<15;i++){
 I a=llround(tab[i][15]*d);assert(a>=0);
 if(a&&basic[i]>=15)y.push_back({basic[i],a});
 if(basic[i]>=75)z+=a;
 for(int l=0;l<15;l++)c[l]+=a*col[basic[i]][l];}
 for(int i=0;i<15;i++)assert(c[i]==w[i]*d);
 if(!ok){
 I g=gcd(z,d);
 cerr<<"new "<<show(w)<<" "<<d/g<<"/"<<z/g<<" D";
 I h=0;for(double t:price)h=gcd(h,llround(t*d));
 for(double t:price)cerr<<" "<<llround(t*d)/h;cerr<<endl;
 assert(z*202==d*193);
 }
 assert(z*202>=d*193);
 I g=d;for(auto [i,a]:y)g=gcd(g,a);
 out<<show(w)<<" "<<d/g<<" "<<y.size();for(auto [i,a]:y)out<<" "<<i<<" "<<a/g;out<<"\n";
 if(++num%10000==0)cerr<<num<<" "<<pivots<<" "<<scans<<" "<<clock()/1.e6<<endl;
 }
}
