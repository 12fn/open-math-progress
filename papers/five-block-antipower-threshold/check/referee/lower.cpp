// Referee: literal check of the lower-bound words (k=10..KMAX) and of all 64 words (k=15,25,...), defect counts and run lengths.
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <set>
using namespace std; typedef unsigned long long u64;
string rep(const char*s,int n){string r;while(n-->0)r+=s;return r;}
string wit(int k){string T=rep("01",k-1),U=rep("10",k-1);int i=k%10; if(k==11||k==13)return T+"00"+T+"00"+T+"00000";
 if(i==0)return "00"+T+"00"+T+"00"+T+"000"; if(i==5)return "0000"+T+"00"+T+"00"+T+"00"; if(i==6)return "000"+T+"11"+T+"11"+T+"10";
 if(i%2)return "00000000"+rep("01",k-3)+"00"+T+"00"+T+"0"; return rep("01",(k+2)/2)+U+"11"+U+"1"+rep("10",(k+2)/2);}
bool power(const string&w,int k){int n=w.size();for(int p=1;p*k<=n;p++){int run=0;for(int i=p;i<n;i++){run=w[i]==w[i-p]?run+1:0;if(run>=(k-1)*p)return true;}}return false;}
bool anti(const string&w){int n=w.size();const u64 P=(1ULL<<61)-1;vector<u64>h(n+1),q(n+1);q[0]=1;for(int i=0;i<n;i++){h[i+1]=((unsigned __int128)h[i]*911382323+w[i]-'0'+7)%P;q[i+1]=(unsigned __int128)q[i]*911382323%P;}
 // hashes only certify inequality (different hash => different block); equal hash is confirmed literally
 for(int b=1;5*b<=n;b++)for(int x=0;x+5*b<=n;x++){u64 v[5];for(int j=0;j<5;j++)v[j]=(h[x+(j+1)*b]+P-(unsigned __int128)h[x+j*b]*q[b]%P)%P;bool e=false;for(int i=0;i<5&&!e;i++)for(int j=i+1;j<5;j++)if(v[i]==v[j]&&!w.compare(x+i*b,b,w,x+j*b,b)){e=true;break;}if(!e)return true;}return false;}
int main(int c,char**v){int KM=atoi(v[1]);int bad=0,cnt=0;for(int k=10;k<=KM;k++){string w=wit(k);int n=w.size();if(n!=6*k+3+(k%10==5)||power(w,k)||anti(w)){bad++;printf("witness bad k=%d\n",k);}cnt++;
  int d=0,run=1;string rs;for(int i=1;i<n;i++)if(w[i]==w[i-1]){d++;if(run>1)rs+=to_string(run-2*k)+",";run=1;}else run++; if(run>1)rs+=to_string(run-2*k); if(k>=20&&k<30)printf("k=%d defects=%d runs-2k: %s\n",k,d,rs.c_str());
  if(k%10==5){set<string>S;for(int a=1;a<=4;a++)for(int m=0;m<8;m++){string f;for(int i=0;i<3;i++)f+=char('0'+(m>>i&1));string t=f.substr(0,a-1)+"0";for(int j=0;j<3;j++)t+=rep("01",k-1)+"00";t+=f.substr(a-1);string u=t;for(auto&x:u)x^=1;S.insert(t);S.insert(u);
     if((int)t.size()!=6*k+4||power(t,k)||anti(t)){bad++;printf("family bad k=%d\n",k);}
     for(char x:{'0','1'})if((!power(t+x,k)&&!anti(t+x))||(!power(x+t,k)&&!anti(x+t))){bad++;printf("extends k=%d\n",k);}}
   if(S.size()!=64||*S.begin()!=w){bad++;puts("count/lexmin");}}}
 printf("k=10..%d: %d witnesses, bad=%d\n",KM,cnt,bad);}
