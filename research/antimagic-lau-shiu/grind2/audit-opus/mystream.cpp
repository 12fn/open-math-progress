// Audit checker for large.cpp streams (independent of streamcheck.cpp). Streams from stdin.
// Format (RESULT.md): int32 LE a,b,m; N=ab matching labels; for each column j: N u-labels, N v-labels.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <set>
#include <cstdlib>
static int32_t rd(){int32_t x; if(fread(&x,4,1,stdin)!=1){fprintf(stderr,"short stream\n");exit(2);} return x;}
int main(){
  long long a=rd(), b=rd(), m=rd(); long long N=a*b, q=N*(2*m+1);
  std::vector<uint8_t> seen(q+1,0);
  std::vector<long long> us(N), vs(N), xs(a*m,0);
  auto take=[&](long long l){ if(l<1||l>q||seen[l]){fprintf(stderr,"not bijective at %lld\n",l);exit(1);} seen[l]=1; };
  for(long long r=0;r<N;r++){long long l=rd(); take(l); us[r]=l; vs[r]=l;}
  std::vector<int32_t> ub(N);
  for(long long j=0;j<m;j++){
    for(long long r=0;r<N;r++){ ub[r]=rd(); take(ub[r]); us[r]+=ub[r]; xs[(r/b)*m+j]+=ub[r]; }
    for(long long r=0;r<N;r++){ long long l=rd(); take(l); vs[r]+=l; xs[(r/b)*m+j]+=l; }
  }
  int32_t extra; if(fread(&extra,4,1,stdin)==1){fprintf(stderr,"trailing data\n");return 1;}
  for(long long l=1;l<=q;l++) if(!seen[l]){fprintf(stderr,"missing label\n");return 1;}
  std::set<long long> cols;
  for(long long r=0;r<N;r++){
    long long c=r/b; if(us[r]==vs[r]){fprintf(stderr,"uv clash\n");return 1;}
    cols.insert(us[r]); cols.insert(vs[r]);
    for(long long j=0;j<m;j++){ long long x=xs[c*m+j]; if(x==us[r]||x==vs[r]){fprintf(stderr,"spoke clash\n");return 1;} }
  }
  for(auto x:xs) cols.insert(x);
  printf("stream %lld %lld %lld q=%lld distinct=%zu\n",a,b,m,q,cols.size());
  return 0;
}
