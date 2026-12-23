// usage: cover t collection|row cp lo hi R logfile [seeds]
// For every order n in lo..hi that is not in the log yet, tries to build one circle from a truncated transversal design over F_t.
// collection: file with the circles used on a complete group, or "row" for the listed row of order t+cp. cp=1: one more point lies in every group.
// A circle is logged only after count has accepted it. Line: n t cp a e m sizes seed
// (a complete groups, e smaller groups whose circles have the listed sizes, m groups of a single point)
#include "td.hpp"
#include <ctime>
static Coll fromFile(int g,const char*f){Coll C;C.g=g;FILE*h=fopen(f,"r");assert(h);char*s=0;size_t z=0;while(getline(&s,&z,h)>0){Word w;char*p=s;while(1){char*e;long x=strtol(p,&e,10);if(e==p)break;w.push_back(x);p=e;}if(w.size())C.w.push_back(w);}free(s);fclose(h);return C;}
int main(int c,char**v){int t=atoi(v[1]);const char*cf=v[2];int cp=atoi(v[3]),lo=atoi(v[4]),hi=atoi(v[5]),R=atoi(v[6]);const char*lg=v[7];int maxseed=c>8?atoi(v[8]):4;
 Seeds S;S.load(file("rows.txt").c_str());while(!S.A.count(R))R--;GF F=makeGF(t);TD T(F,S);T.loadDirs(file("explicit/dirs.txt").c_str());
 map<int,Coll> K;for(auto&zz:S.B){int s=zz.first;Coll C;C.g=s;C.w.push_back(S.B.at(s));K[s]=C;}
 Coll fc;if(!strcmp(cf,"row"))fc=K.at(t+cp);else fc=fromFile(t+cp,cf);
 set<int> have;if(FILE*h=fopen(lg,"r")){int n;char*s=0;size_t z=0;while(getline(&s,&z,h)>0)if(sscanf(s,"%d",&n)==1)have.insert(n);free(s);fclose(h);}
 map<array<int,3>,pair<Plan,int>> memo;map<array<int,3>,int> tried;
 int Emin=17-cp,Emax=min(R-cp,t); // points of an extra group outside the common point
 for(int n=lo;n<=hi;n++){if(have.count(n))continue;struct O{int a,e,m;};vector<O> os;
   for(int a=17;a<=min(min(R,39),t+1);a++)for(int e=0;a+e<=min(min(R,39),t+1);e++)for(int m=0;a+e+m<=min(min(R,39),t+1);m++){if(cp&&m)break;int r=n-cp-a*t-m;if(r<e*Emin||r>e*Emax)continue;if(e&&(r==0))continue; if(t%2==0&&(a*(int)fc.w.size()+e)%2==0)continue;os.push_back({a,e,m});}
   auto sc=[&](const O&o){array<int,3>k{o.a,o.e,o.a+o.e+o.m};auto it=memo.find(k);if(it!=memo.end())return it->second.first.ok?-1000:1000;return -(o.a+o.e)+o.m+abs(o.e-4);};
   stable_sort(os.begin(),os.end(),[&](const O&x,const O&y){return sc(x)<sc(y);});
   bool done=false;double t0=clock();
   for(int ms=1;ms<=maxseed&&!done;ms*=2)for(auto&o:os){if(done)break;array<int,3>k{o.a,o.e,o.a+o.e+o.m};auto it=memo.find(k);
     if(it==memo.end()||(!it->second.first.ok&&tried[k]<ms)){for(int s=tried[k]+1;s<=ms;s++){VI cc(o.a,fc.w.size());for(int i=0;i<o.e;i++)cc.push_back(1);Plan L=T.plan(o.a,o.e,cc,s,o.a,k[2],Emin);tried[k]=s;memo[k]={L,s};if(L.ok)break;}it=memo.find(k);}
     if(!it->second.first.ok)continue;
     int r=n-cp-o.a*t-o.m;VI sz(o.e);bool good=true;for(int i=0;i<o.e;i++){int left=o.e-1-i,x=min(Emax,r-left*Emin);
         x=max(x,Emin);sz[i]=x+cp;r-=x;}if(r!=0)good=false; if(!good)continue;
     vector<const Coll*> ep;for(int x:sz){if(!K.count(x)){good=false;break;}ep.push_back(&K[x]);}if(!good)continue;
     vector<int> w;int nn;if(!T.build(it->second.first,fc,ep,o.m,w,nn,cp)||nn!=n){fprintf(stderr,"build fail n=%d a=%d e=%d m=%d\n",n,o.a,o.e,o.m);continue;}
     if(!counted(n,w)){fprintf(stderr,"COUNT FAIL n=%d\n",n);return 1;}
     FILE*h=fopen(lg,"a");fprintf(h,"%d %d %d %d %d %d ",n,t,cp,o.a,o.e,o.m);if(sz.empty())fprintf(h,"-");for(size_t i=0;i<sz.size();i++)fprintf(h,"%s%d",i?",":"",sz[i]);fprintf(h," %d\n",it->second.second);fclose(h);done=true;}
   if(!done)fprintf(stderr,"t=%d cp=%d n=%d not built (%zu options, %.0fs)\n",t,cp,n,os.size(),(clock()-t0)/CLOCKS_PER_SEC);
 }}
