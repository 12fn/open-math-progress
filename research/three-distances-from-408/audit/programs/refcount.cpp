// Referee's counter. Drop-in for the author's bin/count: args n want; word(s) on stdin, one circle per line.
// Checks one circle, letters 0..n-1, length n(n-1), every ordered pair of different letters exactly once at 1, 2, 3; looks for a distinct window.
// Appends "n ok maxmult window_start length" to $REFLOG; saves the word as uint16 to $REFSAVE/n.u16 if n is in $REFLIST (comma list).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <cstdint>
#include <string>
using namespace std;
int main(int c,char**v){ long n=atol(v[1]); vector<uint16_t> w; w.reserve(n*(n-1)); static char buf[1<<20]; size_t k; long x=-1; int lines=0; bool cur=false; long big=0;
 while((k=fread(buf,1,sizeof buf,stdin))>0) for(size_t i=0;i<k;i++){ unsigned d=(unsigned char)buf[i]-'0'; if(d<10){x=(x<0?0:x)*10+d;cur=true;} else { if(buf[i]=='-')big++; if(x>=0){ if(x>=n)big++; w.push_back((uint16_t)x);x=-1;} if(buf[i]=='\n'&&cur){lines++;cur=false;} } }
 if(x>=0){w.push_back(x);} if(cur)lines++;
 size_t N=w.size(); bool ok= lines==1 && !big && N==(size_t)n*(n-1);
 vector<uint64_t> B((size_t)(n*n+63)/64); long rep=0,eq=0;
 if(ok) for(int d=1;d<=3;d++){ fill(B.begin(),B.end(),0); for(size_t i=0;i<N;i++){ size_t j=i+d; if(j>=N)j-=N; if(w[i]==w[j])eq++; size_t z=(size_t)w[i]*n+w[j]; uint64_t m=1ull<<(z&63); if(B[z>>6]&m)rep++; B[z>>6]|=m; } }
 ok=ok&&!rep&&!eq;  // n(n-1) pairs, none repeated, none equal: each exactly once
 long win=-1; for(size_t i=0;i<N&&win<0;i++){ bool g=true; for(int a=0;a<6&&g;a++)for(int b=0;b<a;b++)if(w[(i+a)%N]==w[(i+b)%N]){g=false;break;} if(g)win=i; }
 if(const char*l=getenv("REFLOG")){FILE*h=fopen(l,"a");fprintf(h,"%ld %s circles %d window %ld length %zu\n",n,ok?"PASS":"FAIL",lines,win,N);fclose(h);}
 const char*L=getenv("REFLIST"),*S=getenv("REFSAVE"); if(ok&&L&&S&&strstr((string(",")+L+",").c_str(),(string(",")+to_string(n)+",").c_str())){FILE*h=fopen((string(S)+"/"+to_string(n)+".u16").c_str(),"wb");fwrite(w.data(),2,N,h);fclose(h);}
 printf("%ld %s\n",n,ok?"OK":"FAIL"); return !ok; }
