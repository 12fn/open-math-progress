// By the referee. Which numbers up to L are not a sum of at most three Connell sums?
// Bitset of all sums of two, then shifted copies, block by block. Memory L/8 bytes. Usage: three L
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int main(int c,char**v){u L=strtoull(v[1],0,10);size_t W=L/64+2;vector<u> S={0};{u t=0,x=1;bool e=0;for(u k=1;!e;k++)for(u j=0;j<k;j++){t+=x;if(t>L){e=1;break;}S.push_back(t);x+=(j+1<k)?2:1;}}
 vector<u> A(W,0);const u SEG=1ull<<21;size_t n=S.size();vector<size_t> pos(n);for(size_t i=0;i<n;i++)pos[i]=i;
 for(u lo=0;lo<=L;lo+=SEG){u hi=min(L+1,lo+SEG);for(size_t i=0;i<n&&2*S[i]<hi;i++){size_t j=pos[i];while(j<n&&S[i]+S[j]<hi){u s=S[i]+S[j];A[s>>6]|=1ull<<(s&63);j++;}pos[i]=j;}}
 u cnt2=0;for(u x:A)cnt2+=__builtin_popcountll(x);printf("L=%llu |S|=%zu density of S+S %.4f\n",L,n,cnt2/(double)L);fflush(stdout);
 vector<u> miss;const size_t BL=512;vector<u> C(BL);size_t mx=0;
 for(size_t b=0;b<W;b+=BL){size_t e=min(W,b+BL);fill(C.begin(),C.end(),0);bool full=0;size_t i=0;
  for(;i<n&&!full;i++){u s=S[i];size_t w=s>>6;int r=s&63;if(w>=e)break;bool f=1;for(size_t q=max(b,w);q<e;q++){u x=A[q-w]<<r;if(r&&q>w)x|=A[q-w-1]>>(64-r);C[q-b]|=x;}for(size_t q=b;q<e;q++)if(~C[q-b]){f=0;break;}full=f;}
  mx=max(mx,i);if(!full)for(size_t q=b;q<e;q++)for(u m=~C[q-b];m;m&=m-1){u x=q*64+__builtin_ctzll(m);if(x<=L)miss.push_back(x);}}
 printf("not a sum of <=3: %zu numbers:",miss.size());for(size_t i=0;i<miss.size()&&i<20;i++)printf(" %llu",miss[i]);printf("\nmax shifts used %zu\n",mx);}
