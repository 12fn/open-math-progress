// Exact independence number of GP(n,s), by DP over index with full boundary; a state different from that of independence.py:
// scan columns; state = choice of last s columns' inner bits + last outer bit, fix first s columns' inner bits and v_0.
#include <bits/stdc++.h>
using namespace std;
int main(){ for(int s:{1,3,5,7}){ int lim=max(41,(s-1)*(2*s-3)+21); map<int,vector<int>> hs;
  for(int n=2*s+1;n<=lim;n++){ int best=0,S=1<<s;
   for(int f=0;f<S;f++)for(int v0=0;v0<2;v0++){ if(v0&&(f&1))continue; // first s inner bits f (bit i=u_i)
     // process columns 0..n-1; state (window of last s inner bits, last v)
     vector<int> D(2*S,-1),N; D[2*0+0]=0; 
     for(int i=0;i<n;i++){ N.assign(2*S,-1);
       for(int w=0;w<S;w++)for(int pv=0;pv<2;pv++){int c=D[2*w+pv]; if(c<0)continue;
         for(int u=0;u<2;u++)for(int v=0;v<2;v++){ if(u&&v)continue; if(i<s&&u!=((f>>i)&1))continue; if(i==0&&v!=v0)continue;
           if(i>=s&&u&&(w&1))continue; if(i>0&&v&&pv)continue;
           if(i==n-1&&v&&v0)continue; if(i>=n-s&&u&&((f>>(i-n+s))&1))continue;
           int nw=(w>>1)|(u<<(s-1)); int&z=N[2*nw+v]; z=max(z,c+u+v);} }
       D.swap(N);} for(int x:D)best=max(best,x);}
   if(n%2) hs[n-best].push_back(n); else assert(best==n);}
  printf("s=%d odd n up to %d:",s,lim); for(auto&p:hs){printf(" h=%d at",p.first);if(p.second.size()<6)for(int n:p.second)printf(" %d",n);else printf(" %zu values from %d",p.second.size(),p.second[0]);printf(";");}puts("");}
}
