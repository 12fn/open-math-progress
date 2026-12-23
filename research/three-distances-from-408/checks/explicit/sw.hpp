// The 12-cut switch placed in a transversal design over F_t: 10 blocks and 2 windows inside groups.
#pragma once
#include "gf.hpp"
static const int N12=12;
static const int PI12[12]={3,6,9,0,7,10,1,4,11,2,5,8};
static const int CL[5][12]={ // L1 L2 R0 R1 R2
 {0,1,2,1,3,0,2,1,3,0,3,2},{0,1,2,2,0,3,0,3,1,1,2,3},{0,1,2,0,3,4,1,3,5,2,4,5},{0,1,2,3,1,2,3,0,2,3,0,1},{0,0,0,1,1,1,2,2,2,3,3,3}};
// line through two different points; block (x,y) has the letter x+s*y in direction s, y in direction q (infinity)
struct Shape{int i1; int g[2]; array<int,12> X,Y;}; // cut 0 is on group g[0], cut i1 on group g[1]
struct Solver{
  const GF&F; int q; VI dix; // dix[s]= group index of direction s or -1
  VI dir; int K; // directions usable now: group index < K
  mt19937 R;
  Solver(const GF&f,VI d,unsigned seed):F(f),q(f.q),dix(f.q+1,-1),dir(d),K(d.size()),R(seed){for(int i=0;i<(int)d.size();i++)dix[d[i]]=i;}
  int slope(int x1,int y1,int x2,int y2)const{ if(y1==y2)return q; return F.dv(F.sub(x2,x1),F.sub(y1,y2)); }
  int lab(int s,int x,int y)const{return s==q?y:F.add(x,F.mul(s,y));}
  vector<char> okg; // group allowed for foreign points
  // incidences: for each cut, its 4 triples and its partner
  vector<array<int,3>> trip; vector<VI> of;
  void prep(){trip.clear();of.assign(12,VI());for(int c:{0,1,3,4})for(int k=0;k<4;k++){array<int,3>t;int n=0;for(int i=0;i<12;i++)if(CL[c][i]==k)t[n++]=i;for(int i:t)of[i].push_back(trip.size());trip.push_back(t);}}
  bool adj(int i,int j){for(int t:of[i])for(int k:trip[t])if(k==j)return true;return false;}
  VI order(int i1){ VI o;vector<char>kn(12,0);kn[0]=kn[i1]=1;
    while(o.size()<10){int b=-1;double bs=-1;for(int i=0;i<12;i++)if(!kn[i]){double s=0;for(int t:of[i]){int c=0;for(int k:trip[t])if(k!=i&&kn[k])c++;if(c==2)s+=10;else if(c==1)s+=1;}if(kn[PI12[i]])s+=.7;if(s>bs){bs=s;b=i;}}o.push_back(b);kn[b]=1;}
    return o;}
  long nodes,lim; int X[12],Y[12]; char kn[12]; int G0,G1,I1; VI ord; vector<Shape>*out; size_t want;
  bool sok(int s)const{int d=dix[s];return d>=0&&d<K&&(okg.empty()||okg[d]);}
  bool place(int i,int x,int y){ // check constraints for point i against known
    for(int j=0;j<12;j++)if(kn[j]&&j!=0&&j!=I1&&X[j]==x&&Y[j]==y)return false;
    int used[6],n=0; // directions at this block from known relations
    for(int t:of[i]){int a=-1,b=-1;for(int k:trip[t])if(k!=i){if(a<0)a=k;else b=k;}
      int s=-1; 
      if(a==0||b==0)s=dir[G0];else if(a==I1||b==I1)s=dir[G1];
      for(int k:{a,b})if(kn[k]&&k!=0&&k!=I1){int z=slope(X[k],Y[k],x,y);if(s<0)s=z;else if(s!=z)return false;}
      if(s<0)continue; if(!(a==0||b==0||a==I1||b==I1)&&!sok(s))return false;
      for(int u=0;u<n;u++)if(used[u]==s)return false; used[n++]=s;}
    int p=PI12[i];int s=-1;if(p==0)s=dir[G0];else if(p==I1)s=dir[G1];else if(kn[p]){s=slope(X[p],Y[p],x,y);if(!sok(s))return false;}
    if(s>=0){for(int u=0;u<n;u++)if(used[u]==s)return false;}
    return true;}
  void rec(int d){ if(nodes>lim||out->size()>=want)return; nodes++;
    if(d==10){Shape S;S.i1=I1;S.g[0]=G0;S.g[1]=G1;for(int i=0;i<12;i++){S.X[i]=X[i];S.Y[i]=Y[i];}out->push_back(S);return;}
    int i=ord[d];auto go=[&](int x,int y){if(place(i,x,y)){X[i]=x;Y[i]=y;kn[i]=1;rec(d+1);kn[i]=0;}};
    if(d==0){go(0,0);return;}
    // candidate lines: known lines first, then slope-limited
    int bl=-1,bx=0,by=0;
    for(int t:of[i]){int a=-1,b=-1;for(int k:trip[t])if(k!=i){if(a<0)a=k;else b=k;} if(!(kn[a]||a==0||a==I1)||!(kn[b]||b==0||b==I1))continue;
      if(a==I1||a==0)swap(a,b); if(a==I1||a==0)continue; int s=b==0?dir[G0]:b==I1?dir[G1]:slope(X[a],Y[a],X[b],Y[b]); 
      if(bl<0){bl=s;bx=X[a];by=Y[a];}
      else if(s!=bl){ // intersect: x+s1 y=h1, x+s2 y=h2
        int h1=lab(bl,bx,by),h2=lab(s,X[a],Y[a]),x,y; if(bl==q){y=h1;x=F.sub(h2,F.mul(s,y));}else if(s==q){y=h2;x=F.sub(h1,F.mul(bl,y));}else{y=F.dv(F.sub(h1,h2),F.sub(bl,s));x=F.sub(h1,F.mul(bl,y));}
        go(x,y);return;}
      else {} }
    auto walk=[&](int s,int x0,int y0,bool one){int off=R()%(q-1);for(int t0=0;t0<q-1;t0++){int t=1+(t0+off)%(q-1);if(one)t=1;if(s==q)go(F.add(x0,t),y0);else go(F.sub(x0,F.mul(s,t)),F.add(y0,t));if(one||nodes>lim||out->size()>=want)return;}};
    if(bl>=0){walk(bl,bx,by,d==1);return;}
    // slope-limited line through one known point
    int a0=-1;for(int t:of[i])for(int k:trip[t])if(k!=i&&kn[k]&&k!=0&&k!=I1)a0=k; if(a0<0&&kn[PI12[i]])a0=PI12[i];
    if(a0>=0){int off=R()%K;for(int u=0;u<K;u++){int s=dir[(u+off)%K];if(sok(s))walk(s,X[a0],Y[a0],d==1);}}
    else for(int n=0;n<q*q;n++){go(R()%q,R()%q);if(nodes>lim||out->size()>=want)return;}
  }
  // find up to w shapes for groups g0,g1
  void solve(int g0,int g1,int i1,size_t w,long limit,vector<Shape>&o){G0=g0;G1=g1;I1=i1;out=&o;want=o.size()+w;nodes=0;lim=limit;ord=order(i1);for(int i=0;i<12;i++)kn[i]=0;rec(0);}
  VI types(){prep();VI r;for(int i=1;i<12;i++)if(!adj(0,i)&&PI12[0]!=i)r.push_back(i);return r;}
};
