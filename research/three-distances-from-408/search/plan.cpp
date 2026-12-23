// usage: plan f a e maxseed [limit catalogue-repeats catalogue-size]     run through plans.sh
// Searches for an attachment plan over F_f with a full groups and e cut-down groups. Output format: see ../checks/check_plans.py.
#include "../checks/explicit/td.hpp"
int main(int c,char**v){int f=atoi(v[1]),a=atoi(v[2]),e=atoi(v[3]),ms=atoi(v[4]);Seeds S;S.load(file("rows.txt").c_str());GF F=makeGF(f);TD T(F,S);T.verbose=true;T.loadDirs(file("explicit/dirs.txt").c_str());T.effort=60;if(c>5)T.catLim=atol(v[5]);if(c>6)T.catReps=atoi(v[6]);if(c>7)T.catWant=atoi(v[7]);
 VI cc(a+e,1);for(int s=1;s<=ms;s++){Plan L=T.plan(a,e,cc,s,a,a+e);if(!L.ok)continue;
  printf("PLAN %d %d %d %d\n",f,a,e,(int)L.cut.size()/12);printf("POLY %d",F.p);for(int x:F.red)printf(" %d",x);puts("");printf("DIRS");for(int i=0;i<a+e;i++)printf(" %d",L.dir[i]);puts("");printf("JOIN");for(int x:L.J.par)printf(" %d",x);puts("");
  for(size_t i=0;i<L.cut.size();i++){auto&C=L.cut[i];printf("%c %d",C.kind?'G':'B',C.b);for(int x:C.w)printf(" %d",x);printf(" -> %d\n",L.im[i]);}puts("END");return 0;}
 fprintf(stderr,"FAILED %d %d %d\n",f,a,e);return 1;}
