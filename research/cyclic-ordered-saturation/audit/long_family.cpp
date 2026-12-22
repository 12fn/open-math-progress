// Written by the referee.
#include "copies.hpp"
// link endpoints of word
void ends(const VI&m,vector<pair<int,int>>&L){int k=m.size();VI p=word(m);L.assign(k+1,{0,0});int pos=0;for(int i=1;i<=k;i++){int o=pos;L[i]={o,p[o]};pos+=1+(i>1)+2*m[i-1];}}
int main(int c,char**v){ int maxp=atoi(v[1]); long cases=0,bad=0; bool full=c>2;
 function<void(VI)> run=[&](VI m){ int k=m.size(); VI pat=word(m); int p=pat.size(); if(p>maxp)return; vector<pair<int,int>> LK;ends(m,LK);
  int T=p-3,x=T-1; int core=2*p-6;
  auto build=[&](int iso){ Host h(core+iso); auto q=[&](int y){return y<=x?y:y+iso;}; 
   set<int> dl={LK[k].first,LK[k].second}, dr={LK[1].first,LK[1].second};
   // left: pattern without last link & ends, relabelled consecutively
   VI mapl(p,-1),mapr(p,-1);int t=0;for(int i=0;i<p;i++)if(!dl.count(i))mapl[i]=t++; t=0;for(int i=0;i<p;i++)if(!dr.count(i))mapr[i]=x+t++;
   assert(t==p-2);
   for(int i=0;i<p;i++){int j=pat[i];if(i<j){if(mapl[i]>=0&&mapl[j]>=0)h.add(q(mapl[i]),q(mapl[j]));if(mapr[i]>=0&&mapr[j]>=0)h.add(q(mapr[i]),q(mapr[j]));}}
   int u=mapl[LK[k-3].second], z=mapr[LK[4].second]; int s=m[k-3];
   // formula checks
   assert(u==T-3-2*s); assert(mapl[LK[1].first]==0&&mapl[LK[1].second]==2&&mapl[LK[2].first]==1&&mapl[LK[2].second]==4);
   assert(mapl[LK[k-2].first]==u-1&&mapl[LK[k-2].second]==x&&mapl[LK[k-1].first]==T-2&&mapl[LK[k-1].second]==T);
   assert(mapr[LK[2].first]==x&&mapr[LK[2].second]==x+2&&mapr[LK[3].first]==T&&mapr[LK[3].second]==x+6&&mapr[LK[4].first]==x+5);
   assert(h.a[q(x+3)][q(x+4)]);
   h.add(q(1),q(T-2));h.add(q(u),q(x+3));h.add(q(x+2),q(z)); return h;};
  string st; cases++;
  Host h0=build(0); if(haslin(h0,pat))st+=" LINCOPY"; if(hascyc(h0,pat))st+=" CYCCOPY";
  for(int iso=1;iso<=3;iso++){Host h=build(iso); string s=sat(h,pat,false,[&](int a,int b){return (a>x&&a<=x+iso)||(b>x&&b<=x+iso);}); if(!s.empty())st+=" iso"+to_string(iso)+":"+s;}
  if(full){ // greedy completion in both orders, then full check from the definition
   for(int cyc=0;cyc<2;cyc++){Host h=build(2); auto isI=[&](int y){return y>x&&y<=x+2;}; for(int a=0;a<h.n;a++)for(int b=a+1;b<h.n;b++)if(!h.a[a][b]&&!isI(a)&&!isI(b)){h.add(a,b);if(has(h,pat,cyc))h.a[a][b]=h.a[b][a]=0;}
     string s=sat(h,pat,cyc); if(!s.empty())st+=" full"+to_string(cyc)+":"+s; }}
  if(!st.empty()){bad++;printf("k=%d m=",k);for(int y:m)printf("%d ",y);printf("p=%d%s\n",p,st.c_str());fflush(stdout);} };
 for(int k=5;2*k+2<=maxp;k++){ // decorations positions 4..k-2 free
  int fr=k-5; VI m(k,0); m[2]=1; int bud=(maxp-2*k-2)/2;
  function<void(int,int)> rec=[&](int i,int left){ if(i==fr){run(m);return;} for(int d=0;d<=left;d++){m[3+i]=d;rec(i+1,left-d);}m[3+i]=0;}; rec(0,bud); printf("k=%d done, cases so far %ld bad %ld\n",k,cases,bad);fflush(stdout);} }
