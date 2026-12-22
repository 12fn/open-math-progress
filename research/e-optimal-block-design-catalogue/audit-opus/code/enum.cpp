// Vertex-by-vertex enumeration, up to isomorphism, of principal submatrices of hollow symmetric integer
// matrices D (order v, row sums q) with largest contrast eigenvalue <= t.  (Author used row-by-row search with
// lexicographic pruning; this is breadth first with isomorph rejection after each added vertex.)
// Condition: M = t I - D + ((q-t)/v) J is PSD.  Every principal submatrix must be PSD.
#include <bits/stdc++.h>
using namespace std; typedef vector<signed char> Mat; // n*n
int v,q,lo,hi; double t; const double EPS=1e-7;
static Mat canon(const Mat&A,int n){
  // colour refinement + individualisation, minimal matrix over all leaves
  auto refine=[&](vector<int>&c){ int k=set<int>(c.begin(),c.end()).size();
    for(;;){ vector<pair<vector<int>,int>> s(n);
      for(int i=0;i<n;i++){ vector<int> w; for(int j=0;j<n;j++) if(j!=i) w.push_back(c[j]*8+A[i*n+j]+1); sort(w.begin(),w.end()); w.insert(w.begin(),c[i]); s[i]={w,i}; }
      sort(s.begin(),s.end()); int id=-1; vector<int> d(n); for(int i=0;i<n;i++){ if(!i||s[i].first!=s[i-1].first) id=i; d[s[i].second]=id; }
      int kk=set<int>(d.begin(),d.end()).size(); c=d; if(kk==k) return; k=kk; } };
  Mat best; 
  function<void(vector<int>)> rec=[&](vector<int> c){ refine(c); 
    vector<vector<int>> cell(n); for(int i=0;i<n;i++) cell[c[i]].push_back(i);
    int s=-1; for(int i=0;i<n;i++) if(cell[i].size()>1){ s=i; break; }
    if(s<0){ vector<int> p(n); for(int i=0;i<n;i++) p[c[i]]=i; Mat B(n*n); for(int i=0;i<n;i++) for(int j=0;j<n;j++) B[i*n+j]=A[p[i]*n+p[j]]; if(best.empty()||B<best) best=B; return; }
    vector<int> done; for(int x:cell[s]){ bool tw=false; for(int y:done){ bool ok=true; for(int z=0;z<n&&ok;z++) if(z!=x&&z!=y&&A[x*n+z]!=A[y*n+z]) ok=false; if(ok){tw=true;break;} } if(tw) continue; done.push_back(x);
      vector<int> d=c; for(int y:cell[s]) if(y!=x) d[y]=s+1; rec(d); } };
  rec(vector<int>(n,0)); return best; }
int main(int c,char**a){ v=atoi(a[1]); q=atoi(a[2]); t=atof(a[3])+1e-8; 
  double g=(q-t)/v, dg=t+g; // |D_ij - g| <= dg
  lo=ceil(g-dg-1e-6); hi=floor(g+dg+1e-6); printf("v=%d q=%d t=%.9f entries [%d,%d]\n",v,q,t,lo,hi);
  vector<Mat> cur{Mat(1,0)};
  for(int n=1;n<v;n++){ set<Mat> nx; int m=v-n-1; // remaining after adding
    for(auto&A:cur){ vector<vector<double>> L(n,vector<double>(n)); 
      for(int i=0;i<n;i++) for(int j=0;j<=i;j++){ double s=(i==j?dg+EPS:g-A[i*n+j]); for(int k=0;k<j;k++) s-=L[i][k]*L[j][k]; if(i==j){ if(s<=0){puts("chol");exit(1);} L[i][i]=sqrt(s);} else L[i][j]=s/L[j][j]; }
      vector<int> rs(n); for(int i=0;i<n;i++) for(int j=0;j<n;j++) rs[i]+=A[i*n+j];
      vector<int> x(n); vector<double> y(n);
      function<void(int,double,int)> go=[&](int i,double sq,int sum){
        if(i==n){ if(q-sum<lo*m||q-sum>hi*m) return; Mat B((n+1)*(n+1)); for(int p=0;p<n;p++){ for(int r=0;r<n;r++) B[p*(n+1)+r]=A[p*n+r]; B[p*(n+1)+n]=B[n*(n+1)+p]=x[p]; } 
          nx.insert(canon(B,n+1)); return; }
        for(int e=lo;e<=hi;e++){ int rem=q-rs[i]-e; if(rem<lo*m||rem>hi*m) continue; double s=g-e; for(int k=0;k<i;k++) s-=L[i][k]*y[k]; y[i]=s/L[i][i]; double z=sq+y[i]*y[i]; if(z>dg+2*EPS) continue; x[i]=e; go(i+1,z,sum+e);} };
      go(0,0,0); }
    cur.assign(nx.begin(),nx.end()); printf("order %d: %zu\n",n+1,cur.size()); fflush(stdout); }
  for(auto&A:cur){ printf("M"); for(int i=0;i<v;i++) for(int j=i+1;j<v;j++) printf(" %d",A[i*v+j]); puts(""); } }
