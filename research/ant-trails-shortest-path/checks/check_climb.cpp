// The 17 networks and starts on which the hill climber climb.cpp (constant inflow, every directed cycle loses something) saw the slowest progress,
// from the file climb_ends.txt. An independent stepper in the source's own units follows each one until every edge of the best path holds
// more than 0.99 of the scent at both of its ends, without a break, for a last stretch of a tenth of the time. All 17 must get there.
// usage: check_climb FILE MAXSTEPS
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
static void fail(const char* s, int k) { printf("FAILED: network %d: %s\n",k,s); exit(1); }
static vector<double> row(ifstream& in) { string l,w; getline(in,l); istringstream q(l); q>>w; vector<double> r; double x; while (q>>x) r.push_back(x); return r; }
int main(int c, char** v) {
  if (c!=3) { fprintf(stderr,"usage: check_climb FILE MAXSTEPS\n"); return 2; }
  ifstream in(v[1]); const long T=atol(v[2]); string l; int done=0; long longest=0;
  while (getline(in,l)) {
    if (l.compare(0,5,"GRAPH")) continue;
    done++; istringstream q(l); string w; double eps,f,b; q>>w>>w>>eps>>w>>f>>w>>b>>w; vector<int> P; int x; while (q>>x) P.push_back(x);
    vector<double> m=row(in),F=row(in),B=row(in); const int n=m.size(); if ((int)F.size()!=n||(int)B.size()!=n||P.size()<2||P.back()!=n-1||P[0]!=0) fail("bad entry",done);
    for (int i=1;i<n-1;i++) if (!(m[i]>0&&m[i]<1)) fail("a vertex without loss",done);
    vector<int> a,z,best; vector<double> p; getline(in,l); istringstream e(l); e>>w;
    while (e>>w) { int s,t; double lg; if (sscanf(w.c_str(),"%d,%d,%lf",&s,&t,&lg)!=3) fail("bad edge",done); a.push_back(s); z.push_back(t); p.push_back((1-eps)/eps*pow(10,lg)); }
    const int M=a.size(); for (size_t i=0;i+1<P.size();i++) for (int j=0;j<M;j++) if (a[j]==P[i]&&z[j]==P[i+1]) best.push_back(j);
    if (best.size()+1!=P.size()) fail("best path not found",done);
    long run=0,t=0; double first=-1,least=1,s=0;
    for (;;t++) {
      if (t>T) { printf("network %d share %.2e after %ld steps, lowest %.2e\n",done,s,T,least); fail("not above 0.99 in the time allowed",done); }
      F[0]=f; B[n-1]=b; vector<double> O(n,0.),I(n,0.),G(n,0.),H(n,0.);
      for (int j=0;j<M;j++) { O[a[j]]+=p[j]; I[z[j]]+=p[j]; }
      s=1; for (int j:best) s=min(s,min(p[j]/O[a[j]],p[j]/I[z[j]]));
      if (!(s>0)) fail("not a number or zero",done);
      if (first<0) first=s; least=min(least,s);
      if (s>.99) { if (++run>=max(100L,t/10)) break; } else run=0;
      for (int j=0;j<M;j++) { double g=F[a[j]]*p[j]/O[a[j]], h=B[z[j]]*p[j]/I[z[j]]; G[z[j]]+=m[z[j]]*g; H[a[j]]+=m[a[j]]*h; p[j]=(1-eps)*(p[j]+g+h); }
      F=G; B=H;
    }
    longest=max(longest,t); printf("network %2d 1-delta %.4f edges %2d: least share on the best path %.1e at the start, %.1e at the lowest, above 0.99 from step %ld on\n",done,eps,M,first,least,t-run+1); fflush(stdout);
  }
  if (done!=17) fail("expected 17 networks",done);
  printf("all 17 reach the best path, longest run %ld steps\nALL OK\n",longest);
}
