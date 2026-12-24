// Part 2. Pair rules and root rules of the certificate: form, order, margin (2).
// usage: rules constants.txt certificate.txt P|R from to [ratio step nq maxit target smallratio]
#include "arms.hpp"
int main(int argc,char**argv){ Tab T; T.read(argv[1]); initArms(); bool Eok; auto C=readCert(argv[2],Eok); char ty=argv[3][0]; int from=atoi(argv[4]),to=atoi(argv[5]);
  double ratio=argc>6?atof(argv[6]):1.08,step=argc>7?atof(argv[7]):0.008; int nq=argc>8?atoi(argv[8]):400,mi=argc>9?atoi(argv[9]):300; double target=argc>10?atof(argv[10]):2e-4;
  if(argc>11) MS.sr=atof(argv[11]);
  MS.build(ratio,step); buildWeights(T,nq); setDefault(); printf("E agrees with the text: %s ; %d cells\n",Eok?"yes":"NO",MS.n);
  auto SA=standardArms(); std::set<std::string> SS(SA.begin(),SA.end()); if(SS.size()!=128) abort();
  int cnt=0,bad=0,form=0,hard=0; double worst=9; std::string wn; Prod*D=new Prod,*P=new Prod; Rule*R=new Rule;
  for(auto&r:C) if(r.type==ty){ int id=cnt++; if(id<from||id>=to) continue; bool ok=true; ArmInfo ai; long sw=0,sk=0; std::vector<std::string> K;
    if(ty=='P'){ K={r.a,r.b}; if(!SS.count(r.a)||!SS.count(r.b)) ok=false; } else { K={r.a}; if(kids(r.a).size()<2||EIDX.count(r.a)||!branchesAreArms(r.a)) ok=false; }
    int L=0,V=0; for(auto&s:K){ L+=leavesOf(s); V+=nv(s); }
    prodOf(K,*D);
    for(auto&[w,Q]:r.rhs){ if(w<=0) ok=false; sw+=w; sk+=(long)w*Q.size(); int l=0,v=0; for(auto&s:Q){ l+=leavesOf(s); v+=nv(s); if(ty=='P'&&!armOf(s,ai)) ok=false; }
      if(ty=='P'){ if(!(l<L||(l==L&&v<V))) ok=false; } else { if(Q.size()!=1) ok=false; const std::string&S=Q[0]; bool a=armOf(S,ai)&&ai.e>=0; if(!(l<L||(l==L&&(a||(kids(S).size()>=2&&branchesAreArms(S)&&v<V))))) ok=false; }
      prodOf(Q,*P); addProd(*D,-w/1048576.0,*P); }
    if(sw!=1048576||sk!=(long)K.size()*1048576) ok=false; if(!ok){ form++; printf("FORM %s %s\n",r.a.c_str(),r.b.c_str()); }
    makeRule(*R,*D); long e0=EVALS; int i,j; double m=margin(*R,target,mi,&i,&j); if(EVALS-e0>20) hard++; if(m<worst){ worst=m; wn=r.a+" "+r.b; } if(!(m>=target)){ bad++; if(bad<40) printf("NOT PROVED %s %s margin %.6f at cells %d %d (%.4f %.4f)\n",r.a.c_str(),r.b.c_str(),m,i,j,MS.E[i+1],MS.E[j+1]); }
  }
  printf("%c %d..%d of %d: wrong form %d, margin below %.6f: %d; smallest margin found %.6f (%s); evaluations %ld, rules with >20: %d\n",ty,from,std::min(to,cnt),cnt,form,target,bad,worst,wn.c_str(),EVALS,hard); return bad||form||!Eok; }
