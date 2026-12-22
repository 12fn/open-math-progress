// DFS from the definition: append a letter, reject if a 321 or abab ends there. n up to argv.
#include <cstdio>
#include <cstdlib>
int n,w[40],c[40]; long long cnt,even_fixed;
void go(int L){
  if(L==2*n){cnt++;return;}
  for(int x=1;x<=n;x++) if(c[x]<2){
    bool bad=false;
    for(int i=0;i<L&&!bad;i++) for(int j=i+1;j<L&&!bad;j++){
      if(w[i]>w[j]&&w[j]>x) bad=true;
      // abab ending at x: b at i? need a..x..a..x
      if(w[j]==x) continue;
      if(w[i]==x){ for(int k=0;k<i;k++) if(w[k]==w[j]) bad=true; }
    }
    if(bad) continue;
    w[L]=x;c[x]++;go(L+1);c[x]--;
  }
}
int main(int a,char**v){for(n=1;n<=atoi(v[1]);n++){cnt=0;go(0);printf("%d %lld\n",n,cnt);fflush(stdout);}}
