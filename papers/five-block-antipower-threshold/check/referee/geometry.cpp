// Referee: concrete check of the two five-block tests by literal words as well as inequalities.
#include <cstdio>
#include <string>
#include <set>
#include <vector>
using namespace std;
int main(){ long f1=0,c1=0;
 for(int F=35;F<=3000;F++)for(int g=2;11*g<=F;g++){bool ok=false;for(int y=1;3*y<F;y+=2)if(F+2<=4*y&&4*y<=F+18&&g<y&&4*y!=F+g){ok=true;break;}c1++;if(!ok){f1++;printf("first fails F=%d g=%d\n",F,g);}}
 printf("first test: %ld cases, %ld failures\n",c1,f1);
 long c2=0,f2=0,lit=0,litbad=0;
 for(int F=70;F<=420;F++)for(int g=0;g<2;g++)for(int d=2;d<F-10;d++){ int T=max(d+1,(F+24+3)/4); bool ok=false;
   for(int y=3;y<F&&!ok;y+=2)for(int h=1;h<y;h++){ if(!(h<d&&d<h+y&&h+y<=T&&3*y-h<F&&F+g<4*y-h&&2*(4*y-h-F-g)<=F&&d!=y&&d!=4*y-F-g&&3*y!=F+g))continue; ok=true;
     // literal: left part: defects at -d, 0, (optional) -1 ; letters left of -d arbitrary: two extremes
     for(int v=0;v<4;v++){ string w; set<int> D={-d,0}; D.insert(F); if(g)D.insert(F+1); if(v&1)D.insert(-1); if(v&2)for(int q=-T;q<-d;q++)D.insert(q);
       int c=0; vector<char> s; for(int q=-T;q<F+g+F/2;q++){ if(q>-T) c = D.count(q)? c : 1-c; s.push_back('0'+c);} w=string(s.begin(),s.end());
       int st=-h-y+T; set<string> B; if(st<0||st+5*y>(int)w.size()){litbad++;break;} for(int i=0;i<5;i++)B.insert(w.substr(st+i*y,y)); lit++; if(B.size()!=5)litbad++; }
     break;}
   c2++; if(!ok){f2++; if(f2<20)printf("second fails F=%d g=%d d=%d\n",F,g,d);} }
 printf("second test: %ld cases, %ld without a test; literal words %ld, bad %ld\n",c2,f2,lit,litbad);
 // sharpness of side conditions
 for(int F=55;F<=75;F++){int bad=0;for(int g=0;g<2;g++)for(int d=2;d<F-10;d++){int T=max(d+1,(F+27)/4);bool ok=false;for(int y=3;y<F&&!ok;y+=2)for(int h=1;h<y;h++)if(h<d&&d<h+y&&h+y<=T&&3*y-h<F&&F+g<4*y-h&&2*(4*y-h-F-g)<=F&&d!=y&&d!=4*y-F-g&&3*y!=F+g){ok=true;break;}bad+=!ok;}printf("F=%d:%d ",F,bad);}puts("");
}
