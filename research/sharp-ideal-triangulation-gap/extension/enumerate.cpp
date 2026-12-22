// Independent enumeration for the one-degree-5 / one-degree-7 case. Shares no code with check.py.
// Differences: every local edge carries its final degree label (5,6,7) from the moment its
// tetrahedron appears; the support bound is optimised afresh at EVERY node; the next facet is the
// one with fewest feasible gluings; isomorphic states are merged at every node.
// usage: enumerate TARGET {o|n} {strip|nostrip} [certfile] [maxn] [heur]
//   o = orientable (odd face maps only), n = all face maps.
#include <bits/stdc++.h>
using namespace std;
typedef array<int,4> P4;
static vector<P4> S4; static int inv_[24], sgn_[24], mulT[24][24]; // mulT[a][b]=a after b
static int EI[4][4]; static int EA[6]={0,0,0,1,1,2}, EB[6]={1,2,3,2,3,3}; static int typ[6]={0,1,2,2,1,0};
static const double PI=acos(-1.0), R=PI/3; static double ck[45];
static double Lam(double t){ if(t>PI/2) return -Lam(PI-t); double x=t*t,s=0; for(int k=44;k>=1;k--) s=(s+ck[k]/(2*k+1))*x; return t*(1-log(2*t)+s);}
static double V3;
static bool tri(const double*w,double*th,double*cot){ double m=max({w[0],w[1],w[2]}); double s[3]; for(int i=0;i<3;i++) s[i]=exp(w[i]-m);
  double q=(s[0]+s[1]+s[2])*(-s[0]+s[1]+s[2])*(s[0]-s[1]+s[2])*(s[0]+s[1]-s[2]); if(!(q>1e-6)|| s[0]+s[1]+s[2]-2>=0==false) return false; q=sqrt(q);
  for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3; cot[i]=(s[j]*s[j]+s[k]*s[k]-s[i]*s[i])/q; th[i]=atan2(1,cot[i]);} return true;}
static double K(const double*w){ if(w[0]==w[1]&&w[1]==w[2]) return 0; double t[3],c[3]; if(!tri(w,t,c)) return 1e9; double v=-V3; for(int i=0;i<3;i++) v+=Lam(t[i])+w[i]*(t[i]-R); return v;}
static double outside(double y){ if(y==0) return 0; double b=0; for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++) if(i+j+k){double w[3]={i*y,j*y,k*y}; b=max(b,K(w)/(i+j+k));} return b;}

struct St{ int n; vector<int> nb,pm; vector<char> lab; };   // nb[4t+f], pm = perm index, lab[6t+e]
static vector<int> okp; static bool orient, usestrip; static double TARGET; static int maxn=60, heur=0;
static St fresh(const St&s){St t=s; t.n++; for(int i=0;i<4;i++){t.nb.push_back(-1);t.pm.push_back(-1);} for(int i=0;i<6;i++)t.lab.push_back(0); return t;}
static void gluef(St&s,int f,int u,int p){ int a=f/4,x=f%4; int g=4*u+S4[p][x]; s.nb[f]=u;s.pm[f]=p;s.nb[g]=a;s.pm[g]=inv_[p]; }
struct Comp{ vector<int> e; int end[2]{}; bool closed; char lab; bool rev=false; };
// walk both ways round each local edge
static vector<Comp> comps(const St&s){ vector<Comp> out; vector<char> seen(6*s.n,0);
 for(int e0=0;e0<6*s.n;e0++) if(!seen[e0]){ Comp c; c.closed=false; c.lab=s.lab[e0]; c.e.push_back(e0); seen[e0]=1; int a=EA[e0%6],b=EB[e0%6]; int fs[2],m=0; for(int f=0;f<4;f++) if(f!=a&&f!=b) fs[m++]=f;
  for(int side=0;side<2&&!c.closed;side++){ int t=e0/6,x=a,y=b,f=fs[side]; while(true){ if(s.nb[4*t+f]<0){c.end[side]=4*t+f;break;} const P4&p=S4[s.pm[4*t+f]]; int g=p[f],nx=p[x],ny=p[y]; t=s.nb[4*t+f]; x=nx;y=ny; f=6-x-y-g; int e=6*t+EI[x][y]; if(e==e0){c.closed=true; c.rev=(x!=a); break;} if(seen[e]){fprintf(stderr,"walk\n");exit(1);} seen[e]=1; c.e.push_back(e);} }
  out.push_back(c);} return out;}
static string code(const St&s,const vector<int>&anch){ string best; vector<int> lab(s.n),ord,ini(s.n);
 for(int e:anch) for(int q=0;q<24;q++){ if(EI[S4[q][0]][S4[q][1]]!=e%6) continue; fill(lab.begin(),lab.end(),-1); ord.clear(); ord.push_back(e/6); lab[e/6]=0; ini[e/6]=q; string c;
   for(size_t i=0;i<ord.size();i++){int t=ord[i]; const P4&x=S4[ini[t]]; for(int j=0;j<6;j++) c.push_back(s.lab[6*t+EI[x[EA[j]]][x[EB[j]]]]); for(int j=0;j<4;j++){int f=4*t+x[j]; if(s.nb[f]<0){c.push_back(99);continue;} int u=s.nb[f],y=mulT[s.pm[f]][ini[t]]; if(lab[u]<0){lab[u]=ord.size();ord.push_back(u);ini[u]=y;} c.push_back(lab[u]); c.push_back(mulT[inv_[ini[u]]][y]);}}
   if((int)ord.size()!=s.n){fprintf(stderr,"disc\n");exit(1);} if(best.empty()||c<best) best=c;} return best;}
static map<string,long> stats; static FILE*cert=0; static set<string> certs;
struct Dual{ vector<vector<int>> cols; int r7; };
// returns certified-in-double lower bound; dev[] trial deviations by 3*t+type
static double bound(const St&s,const vector<Comp>&C,vector<double>&dev){
 vector<vector<int>> cols(2); int c7=0; for(int e=0;e<6*s.n;e++){ if(s.lab[e]==5) cols[0].push_back(e); if(s.lab[e]==7){cols[1].push_back(e);c7++;} }
 for(auto&c:C) if(c.lab==6&&c.e.size()==6) cols.push_back(c.e);
 int d=cols.size(),n=s.n,r=7-c7; int N=n+(r>0); vector<vector<double>> B(3*N,vector<double>(d,0)); for(int j=0;j<d;j++) for(int e:cols[j]) B[3*(e/6)+typ[e%6]][j]+=1; vector<double> W(N,1.0); if(r>0){B[3*n][1]=2;W[n]=r/2.0;}
 vector<double> y(d,0),g(d); vector<vector<double>> H(d,vector<double>(d)); dev.assign(3*N,0);
 auto evalf=[&](const vector<double>&y){ double v=R*(y[0]-y[1]); for(int i=0;i<N;i++){double w[3]; for(int k=0;k<3;k++){w[k]=0; for(int j=0;j<d;j++) w[k]+=B[3*i+k][j]*y[j];} v-=W[i]*K(w);} return v;};
 double cur=0; 
 for(int it=0;it<40;it++){ fill(g.begin(),g.end(),0); g[0]=R;g[1]=-R; for(auto&h:H) fill(h.begin(),h.end(),0);
  for(int i=0;i<N;i++){ double w[3],t[3],c[3]; for(int k=0;k<3;k++){w[k]=0; for(int j=0;j<d;j++) w[k]+=B[3*i+k][j]*y[j];} if(!tri(w,t,c)){fprintf(stderr,"tri\n");exit(1);} 
   for(int k=0;k<3;k++){dev[3*i+k]=t[k]-R; for(int j=0;j<d;j++) g[j]-=W[i]*B[3*i+k][j]*(t[k]-R);} 
   for(int k=0;k<3;k++){auto&p=B[3*i+(k+1)%3];auto&q=B[3*i+(k+2)%3]; for(int a=0;a<d;a++){double u=p[a]-q[a]; if(u) for(int b=0;b<=a;b++) H[a][b]+=W[i]*c[k]*u*(p[b]-q[b]);}}}
  double gm=0; for(double x:g) gm=max(gm,fabs(x)); if(gm<1e-9) break;
  vector<vector<double>> L=H; for(int i=0;i<d;i++) L[i][i]+=1e-9; vector<double> z=g; // cholesky
  for(int i=0;i<d;i++){ for(int j=0;j<=i;j++){double v=L[i][j]; for(int k=0;k<j;k++) v-=L[i][k]*L[j][k]; if(i==j) L[i][i]=sqrt(max(v,1e-12)); else L[i][j]=v/L[j][j];}}
  for(int i=0;i<d;i++){for(int k=0;k<i;k++) z[i]-=L[i][k]*z[k]; z[i]/=L[i][i];} for(int i=d-1;i>=0;i--){for(int k=i+1;k<d;k++) z[i]-=L[k][i]*z[k]; z[i]/=L[i][i];}
  double st=1; bool ok=false; for(int h=0;h<40;h++,st/=2){ vector<double> yy=y; for(int j=0;j<d;j++) yy[j]+=st*z[j]; double v=evalf(yy); if(v>cur){ok=true;y=yy;cur=v;break;} } if(!ok) break; if(cur>TARGET*1.6) break; }
 // re-evaluate at rounded multipliers with the true exterior allowance
 vector<long> Y(d); for(int j=0;j<d;j++) Y[j]=lround(y[j]*1e7); double v=(Y[0]-Y[1])*1e-7*R; vector<array<long,3>> ws; for(int i=0;i<n;i++){array<long,3> w={0,0,0}; for(int k=0;k<3;k++) for(int j=0;j<d;j++) w[k]+=lround(B[3*i+k][j])*Y[j]; sort(w.begin(),w.end()); double x[3]={0,(w[1]-w[0])*1e-7,(w[2]-w[0])*1e-7}; v-=K(x); ws.push_back({0,w[1]-w[0],w[2]-w[0]});}
 if(r>0) v-=r*outside(Y[1]*1e-7);
 if(v>TARGET+1e-9&&cert){ string l=to_string(Y[0]-Y[1])+" "+to_string(r)+" "+to_string(Y[1]); sort(ws.begin(),ws.end()); for(auto&w:ws) if(w[2]) l+=" "+to_string(w[1])+","+to_string(w[2]); if(certs.insert(l).second) fprintf(cert,"%s\n",l.c_str()); }
 return v; }
static bool feasible(const St&s,const vector<Comp>&C){ int c7=0; for(char l:s.lab) c7+=l==7; if(c7>7) return false;
 for(auto&c:C){ for(int e:c.e) if(s.lab[e]!=c.lab) return false; int m=c.e.size(); if(m>c.lab) return false; if(c.closed&&(m!=c.lab||c.rev)) return false; if(!c.closed&&m==c.lab&&c.end[0]==c.end[1]) return false; } return true;}
static bool isstrip(const St&s,const vector<Comp>&C){ int one=-1; for(size_t i=0;i<C.size();i++){ if(C[i].closed) continue; if(C[i].lab!=6) return false; if(C[i].e.size()==1){ if(one>=0) return false; one=i; } } if(one<0) return false; int f=min(C[one].end[0],C[one].end[1]),g=max(C[one].end[0],C[one].end[1]); if(f==g) return false; int c7=0; for(char l:s.lab) c7+=l==7; if(c7!=7) return false; vector<int> L; for(auto&c:C) if(!c.closed&&min(c.end[0],c.end[1])==f&&max(c.end[0],c.end[1])==g) L.push_back(c.e.size()); sort(L.begin(),L.end()); return L==vector<int>{1,3,5};}
// all children for facet f. Labels must match across the glued facet.
static bool labmatch(const St&s,int f,int g,int p){ const P4&q=S4[p]; for(int a=0;a<4;a++)for(int b=a+1;b<4;b++) if(a!=f%4&&b!=f%4) if(s.lab[6*(f/4)+EI[a][b]]!=s.lab[6*(g/4)+EI[q[a]][q[b]]]) return false; return true;}
static void children(const St&s,int f,vector<St>&out,bool one=false){ 
 for(int g=0;g<4*s.n;g++) if(g!=f&&s.nb[g]<0) for(int p:okp) if(S4[p][f%4]==g%4&&labmatch(s,f,g,p)){ St t=s; gluef(t,f,g/4,p); if(feasible(t,comps(t))) out.push_back(t);} 
 { St t=fresh(s); int p=okp[0]; gluef(t,f,s.n,p); const P4&q=S4[p]; vector<int> op; for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){ int e=6*s.n+EI[q[a]][q[b]]; if(a!=f%4&&b!=f%4) t.lab[e]=s.lab[6*(f/4)+EI[a][b]]; else op.push_back(e);} 
  int c7=0; for(char l:s.lab) c7+=l==7; for(int m=0;m<8;m++){ if(one&&m) break; if(m&&c7>=7) break; for(int i=0;i<3;i++) t.lab[op[i]]=(m>>i&1)?7:6; if(feasible(t,comps(t))) out.push_back(t);} } }
static unordered_set<string> seen; static vector<pair<St,double>> survivors; static set<string> survcodes; static long guard=0; static int stripdump=0;
static void rec(const St&s,int depth){ stats["nodes"]++; if(stats["nodes"]%100000==0) fprintf(stderr,"%ld nodes seen %zu depth %d n %d surv %zu\n",stats["nodes"],seen.size(),depth,s.n,survivors.size());
 vector<int> A; for(int e=0;e<6*s.n;e++) if(s.lab[e]==5) A.push_back(e); string c=code(s,A); if(!seen.insert(c).second){stats["merged"]++;return;} stats["maxn"]=max(stats["maxn"],(long)s.n);
 auto C=comps(s); bool open=false; for(int x:s.nb) open|=x<0;
 if(open&&usestrip&&isstrip(s,C)){stats["strip"]++;return;}
 vector<double> dev; double v=bound(s,C,dev); if(v>TARGET+1e-9){stats["bounded"]++; if(!open) stats["closed bounded"]++; return;}
 if(!open){ int c7=0; for(char l:s.lab) c7+=l==7; if(c7!=7){stats["closed without 7"]++;return;} stats["survivor visits"]++; survivors.push_back({s,v}); return;}
 if(s.n>=maxn){ stats["GUARD"]++; return; }
 // choose facet
 vector<St> best; bool have=false; double bs=0; bool forced=false; vector<double> sc(4*s.n,0); int c7=0; for(char l:s.lab) c7+=l==7; bool seven_open=false; for(auto&k:C) if(!k.closed&&k.lab==7) seven_open=true;
 for(auto&k:C) if(!k.closed){ if(k.e.size()==(size_t)k.lab){ vector<St> t; int f=k.end[0],g=k.end[1]; for(int p:okp) if(S4[p][f%4]==g%4&&labmatch(s,f,g,p)){St u=s; gluef(u,f,g/4,p); if(feasible(u,comps(u))) t.push_back(u);} best=t; forced=true; break; }
   double x=0; for(int e:k.e) x+=dev[3*(e/6)+typ[e%6]]; x=fabs(x)*pow(2.5,k.e.size()); if(k.lab==7) x+=1e6*k.e.size(); for(int f:{k.end[0],k.end[1]}) sc[f]=heur?max(sc[f],x):sc[f]+x; }
 if(!forced){ // rank facets: fewest feasible children, ties by accumulated angle error
  vector<int> F; for(int f=0;f<4*s.n;f++) if(s.nb[f]<0) F.push_back(f); sort(F.begin(),F.end(),[&](int a,int b){return sc[a]>sc[b];});
  int lim=(c7<7||seven_open||heur==1)?1:(int)F.size(); if(heur==2) lim=min(lim,3); for(int i=0;i<lim;i++){ vector<St> t; children(s,F[i],t); if(!have||t.size()<best.size()){best.swap(t);have=true;} } stats["branch"]++; }
 else stats["forced"]++;
 for(auto&t:best) rec(t,depth+1); }
static map<string,St> stars; static long rawstars=0;
static void star(const St&s){ auto C=comps(s); Comp&c=C[0]; int m=c.e.size(); if(m>5) return; if(c.closed){ if(m!=5||c.rev) return; for(auto&k:C) if(k.closed&&k.rev) return; rawstars++; St t=s; for(int e:c.e) t.lab[e]=5; stars.emplace(code(t,c.e),t); return; }
 int f=c.end[m&1]; for(int g=0;g<4*s.n;g++) if(g!=f&&s.nb[g]<0) for(int p:okp) if(S4[p][f%4]==g%4){St t=s;gluef(t,f,g/4,p);star(t);} if(m<5){St t=fresh(s);gluef(t,f,s.n,okp[0]);star(t);} }
int main(int ac,char**av){ TARGET=atof(av[1]); orient=av[2][0]=='o'; usestrip=string(av[3])=="strip"; if(ac>4&&av[4][0]!='-') cert=fopen(av[4],"w"); if(ac>5) maxn=atoi(av[5]); if(ac>6) heur=atoi(av[6]);
 P4 p={0,1,2,3}; do S4.push_back(p); while(next_permutation(p.begin(),p.end())); map<P4,int> id; for(int i=0;i<24;i++) id[S4[i]]=i;
 for(int i=0;i<24;i++){P4 q; int s=0; for(int a=0;a<4;a++){q[S4[i][a]]=a; for(int b=a+1;b<4;b++) s+=S4[i][a]>S4[i][b];} inv_[i]=id[q]; sgn_[i]=s&1; for(int j=0;j<24;j++){P4 r; for(int a=0;a<4;a++) r[a]=S4[i][S4[j][a]]; mulT[i][j]=id[r];} }
 for(int i=0;i<6;i++) EI[EA[i]][EB[i]]=EI[EB[i]][EA[i]]=i; for(int i=23;i>=0;i--) if(!orient||sgn_[i]) okp.push_back(i);
 if(!orient) {/* any fixed map for a fresh tetrahedron */}
 for(int k=1;k<45;k++){ double z=0; for(int n=200;n>=1;n--) z+=pow(n,-2.0*k); if(k==1) z=PI*PI/6; else if(k==2) z=pow(PI,4)/90; else if(k==3) z=pow(PI,6)/945; ck[k]=z/(k*pow(PI,2*k)); } V3=3*Lam(R); fprintf(stderr,"v3 %.16g\n",V3);
 St s; s.n=0; s=fresh(s); star(s); printf("raw stars %ld codes %zu\n",rawstars,stars.size());
 long marks=0; for(auto&kv:stars){ St b=kv.second; auto C=comps(b); vector<int> rest; for(size_t i=0;i<C.size();i++) if(b.lab[C[i].e[0]]!=5) rest.push_back(i); int k=rest.size(); for(long m=0;m<(1L<<k);m++){ int c7=0; for(int i=0;i<k;i++) if(m>>i&1) c7+=C[rest[i]].e.size(); if(c7>7) continue; St t=b; for(int i=0;i<k;i++) for(int e:C[rest[i]].e) t.lab[e]=(m>>i&1)?7:6; bool ok=true; for(int e=0;e<6*t.n;e++) if(!t.lab[e]) ok=false; if(!ok){fprintf(stderr,"lab\n");return 1;} if(!feasible(t,comps(t))) {stats["infeasible marking"]++;continue;} marks++; rec(t,0);} }
 printf("markings %ld\n",marks); for(auto&kv:stats) printf("%s: %ld\n",kv.first.c_str(),kv.second);
 for(auto&x:survivors){ St&t=x.first; bool ori=true; vector<int> o(t.n,0); o[0]=1; vector<int> q={0}; for(size_t i=0;i<q.size();i++) for(int f=0;f<4;f++){int u=t.nb[4*q[i]+f]; int w=o[q[i]]*(sgn_[t.pm[4*q[i]+f]]?1:-1); if(!o[u]){o[u]=w;q.push_back(u);} else if(o[u]!=w) ori=false;} printf("SURVIVOR n=%d dual=%.12f %s ",t.n,x.second,ori?"orientable":"nonorientable"); for(int f=0;f<4*t.n;f++){const P4&p=S4[t.pm[f]]; printf("%d:%d%d%d%d ",t.nb[f],p[0],p[1],p[2],p[3]);} printf("\n"); }
 if(cert) fclose(cert); }
