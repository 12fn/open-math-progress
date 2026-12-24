// Run model for Theorem 16 (five blocks): runs disjoint in [0,6H), lengths<=2k-1, cores [s+hH,s+(h+1)H-C) inside a run; need for all s in[0,H) two active h of same parity.
#include <bits/stdc++.h>
using namespace std; typedef vector<pair<int,int>> V;
bool good(const V&R,int H,int C){for(int s=0;s<H;s++){int c[2]={0,0};for(int h=0;h<5;h++){int a=s+h*H,b=a+H-C;for(auto&x:R)if(x.first<=a&&b<=x.second){c[h&1]++;break;}}if(c[0]<2&&c[1]<2)return false;}return true;}
int H,C,mx,F;V cur;V wit;bool rec(int pos){ if(cur.size()>=2&&good(cur,H,C)){wit=cur;return true;} if(cur.size()==7)return false;
 for(int a=pos;a+F<=6*H;a++)for(int b=min(6*H,a+mx);b>=a+F;b--){cur.push_back({a,b});if(rec(b))return true;cur.pop_back();}return false;}
int main(){ for(H=5;H<=9;H++)for(C=0;C<=1;C++)for(int k=H/2+1;k<=H+2;k++){mx=2*k-1;F=H-C;cur.clear();bool g=rec(0);printf("H=%d C=%d k=%d (H-k=%d): %s",H,C,k,H-k,g?"config":"none");if(g)for(auto&x:wit)printf(" [%d,%d)",x.first,x.second);puts("");fflush(stdout);if(g)break;}
 // true constants, random near-tight configurations
 mt19937 g(3);long n=0,bad=0;for(int it=0;it<300000;it++){int k=(it%3==0)?2+g()%50:(it%3==1?g()%3000+2:3000+g()%50000);H=k+3000;C=110;F=H-C;int m=3+g()%3;int tot=6*H;if(2*k-1<F)continue;vector<int>L;int sum=0;for(int i=0;i<m;i++){int l=(g()%3)?2*k-1-g()%min(500,2*k-F):F+g()%(2*k-F);L.push_back(l);sum+=l;}while(sum>tot&&L.size()){sum-=L.back();L.pop_back();}int fr=tot-sum;V R;int pos=0;for(int l:L){int gg=(g()%2&&fr)?g()%(fr+1):0;fr-=gg;pos+=gg;R.push_back({pos,pos+l});pos+=l;}n++;
  bool ok=true;for(int s:{0,H-1,700,H/2,H/3,2*H/3,H/4,3*H/4}){int c[2]={0,0};for(int h=0;h<5;h++){int a=s+h*H,b=a+H-C;for(auto&x:R)if(x.first<=a&&b<=x.second){c[h&1]++;break;}}if(c[0]<2&&c[1]<2){ok=false;break;}}if(ok&&good(R,H,C))bad++;}
 printf("true constants: %ld random configurations, %ld satisfy parity (should be 0)\n",n,bad);
}
