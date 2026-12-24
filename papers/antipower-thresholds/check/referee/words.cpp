#include "chk.hpp"
string s1(int k,int r,bool ex){int p=r/2,q=r-p;string U,W;for(int i=0;i<k-1;i++)U+=string(p-1,'0')+"1";U+=string(p-1,'0');for(int i=0;i<q;i++){if(i&&ex)W+="0";W+=U;}return W;}
string B(int p){string b;if(p==2)return "01";if(p&1){b="0";while((int)b.size()<p)b+="01";}else{b="0011";while((int)b.size()<p)b+="01";}return b;}
string ph(int k,int p,long Sn,long Sd,vector<int>a){string b=B(p);long L=(long)(k-2)*p,n=Sn*L/Sd-1;string w;for(long t=1;t<=n;t++){long j=t/L;char c=b[(t+a[j])%p];if(t%L==0&&a[j-1]==a[j])c^=1;w+=c;}return w;}
int fails=0,cnt=0;
void test(const char*nm,int k,int r,const string&w,bool expect=true){Chk c(w);int s=-1,d=-1;bool P=c.power(k,&s,&d);int s2=-1,b=-1;bool A=c.anti(r,&s2,&b);cnt++;if((P||A)==expect){fails++;printf("UNEXPECTED %s k=%d r=%d len=%zu power=%d(%d,%d) anti=%d(%d,%d)\n",nm,k,r,w.size(),P,s,d,A,s2,b);}else if(!expect)printf("control %s k=%d r=%d power=%d anti=%d\n",nm,k,r,P,A);}
int main(){
 // self-test against naive
 mt19937 g(1);for(int it=0;it<3000;it++){int n=5+g()%26;string w;int m=2+g()%4;for(int i=0;i<n;i++)w+=(i>=m&&g()%5)?w[i-m]:char('0'+g()%2);int k=2+g()%4,r=2+g()%4;bool P=0,A=0;for(int s=0;s<n;s++)for(int d=1;s+d*k<=n;d++){bool e=1;for(int i=1;i<k;i++)e&=w.substr(s,d)==w.substr(s+i*d,d);P|=e;}
  for(int s=0;s<n;s++)for(int d=1;s+d*r<=n;d++){set<string>S;for(int i=0;i<r;i++)S.insert(w.substr(s+i*d,d));A|=(int)S.size()==r;}Chk c(w);if(c.power(k)!=P||c.anti(r)!=A){puts("SELFTEST FAIL");return 1;}}
 puts("selftest ok");
 for(int r=6;r<=20;r++)for(int k=r-1;k<=r+22;k++){int p=r/2,q=r-p;string w=s1(k,r,0);if((int)w.size()!=q*(p*k-1))puts("LEN");test("orig",k,r,w);if(k>=2*p){w=s1(k,r,1);if((int)w.size()!=p*q*k-1)puts("LEN");test("extra",k,r,w);}}
 test("extra(2p-1)",5,6,s1(5,6,1),false);test("orig",4,6,s1(4,6,0),false);
 for(int k:{60,97,120})for(int r:{6,7,9,12}){test("orig",k,r,s1(k,r,0));test("extra",k,r,s1(k,r,1));}
 printf("section1: %d words, %d fails\n",cnt,fails);cnt=0;
 struct R{int r,p;vector<int>a;long n,d;};vector<R>T={{6,3,{0,1,1,0},7,2},{7,4,{0,2,0,2,0},23,5},{8,4,{0,2,0,2,0,0},26,5},{9,6,{0,0,2,0,0},5,1},{10,6,{0,0,0,2,0,3},6,1},{11,8,{0,0,2,0,2,0,0},7,1},{12,8,{0,0,2,0,2,0,0,2},8,1},{13,8,{0,0,0,2,0,2,0,0,4},9,1},{14,10,{0,1,3,1,3,9,3,0,0},65,8},{15,12,{0,0,2,0,6,6,0,10,0,0},10,1}};
 for(auto&t:T)for(int k=t.r;k<=t.r+13;k++)test("table",k,t.r,ph(k,t.p,t.n,t.d,t.a));
 printf("table: %d words, %d fails total\n",cnt,fails);cnt=0;
 for(auto&t:T)for(int k:{31,40})if(t.p<=8)test("table",k,t.r,ph(k,t.p,t.n,t.d,t.a));
 for(int r=6;r<=17;r++)for(int m=3;m<=r-2;m+=2)for(int k:{r,r+1,r+4})test("explicit",k,r,ph(k,r-m,(long)r*(m-1),2*m,vector<int>(r,0)));
 printf("explicit+large table: %d words, %d fails total\n",cnt,fails);cnt=0;
 // power avoidance for every phase choice, random S too
 for(int it=0;it<4000;it++){int r=6+g()%6,k=r+g()%3,p=2+g()%(r-3);long d=1+g()%9,nn=d+1+g()%(d*(r-2));vector<int>a;for(int i=0;i<r;i++)a.push_back(g()%3?g()%p:(i?a[i-1]:0));string w=ph(k,p,nn,d,a);Chk c(w);cnt++;int s,e;if(c.power(k,&s,&e)){fails++;printf("POWER r=%d k=%d p=%d S=%ld/%ld start %d root %d\n",r,k,p,nn,d,s,e);}}
 printf("random phases, power test: %d words, %d fails total\n",cnt,fails);
}
