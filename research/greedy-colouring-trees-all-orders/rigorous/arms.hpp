#pragma once
#include "margin.hpp"
#include <set>
// arms of Section 6
struct ArmInfo{ int j; int e; }; // path: e=-1, j vertices; (j,e): j>=0
static std::vector<std::string> EXC; static std::map<std::string,int> EIDX;
static bool armOf(const std::string&s,ArmInfo&A){ std::string q=s; int j=0; while(true){ auto it=EIDX.find(q); if(it!=EIDX.end()){ A={j,it->second}; return true; } auto k=kids(q); if(k.empty()){ A={j+1,-1}; return true; } if(k.size()>1) return false; q=k[0]; j++; } }
static bool branchesAreArms(const std::string&s){ ArmInfo a; for(auto&k:kids(s)) if(!armOf(k,a)) return false; return true; }
static std::vector<std::string> standardArms(){ std::vector<std::string> r; for(int j=1;j<=8;j++) r.push_back(thread(j-1,"()")); for(auto&e:EXC) for(int j=0;j<=7;j++) r.push_back(thread(j,e)); return r; }
static void initArms(){ EXC=readE(); for(size_t i=0;i<EXC.size();i++) EIDX[EXC[i]]=(int)i; if(EIDX.size()!=15) abort(); }
struct CertRule{ char type; std::string a,b; std::vector<std::pair<int,std::vector<std::string>>> rhs; };
static std::vector<CertRule> readCert(const char*fn,bool&Eok){ std::vector<CertRule> R; FILE*f=fopen(fn,"r"); if(!f) abort(); static char b[4096]; int np,nr,ne; if(fscanf(f,"%d %d %d",&np,&nr,&ne)!=3) abort(); std::set<std::string> es; for(int i=0;i<ne;i++){ if(fscanf(f,"%4095s",b)!=1) abort(); es.insert(canon(b)); }
  Eok=es==std::set<std::string>(EXC.begin(),EXC.end());
  for(int i=0;i<np+nr;i++){ CertRule r; char ty; int nk; if(fscanf(f," %c %4095s",&ty,b)!=2) abort(); r.type=ty; r.a=canon(b); if(fscanf(f,"%4095s %d",b,&nk)!=2) abort(); r.b=ty=='P'?canon(b):"-"; for(int q=0;q<nk;q++){ int w,l; if(fscanf(f,"%d %d",&w,&l)!=2) abort(); std::vector<std::string> K; for(int z=0;z<l;z++){ if(fscanf(f,"%4095s",b)!=1) abort(); K.push_back(canon(b)); } r.rhs.push_back({w,K}); } R.push_back(r); } fclose(f); return R; }
static void prodOf(const std::vector<std::string>&K,Prod&P){ static Prod Q; unit(P); for(auto&s:K){ mulBranch(Q,P,branch(s)); P=Q; } }
