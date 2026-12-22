// Referee's own builder + verifier, written from the text of proof.md only.
// Uses the author's four data files as input data and none of the author's code.
// usage: build_verify DATA_DIR MODE...
//   short            all rows of rows.txt, plus one-letter corruptions of each
//   n1 n2 ...        both circles at order n (odd multiple of 243)
//   bad:b            runs the first multiplication with a forbidden b (3, 2 or 6..); must fail
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <fstream>
#include <sstream>
#include <map>
#include <stdexcept>
using namespace std;
typedef vector<uint16_t> W;
#define NEED(c,m) do{ if(!(c)) throw runtime_error(m); }while(0)

// ---- verifier: sees only the word, the order, and whether equal pairs are wanted ----
string why;
bool balanced(const W&s,uint32_t n,bool loops){
  uint64_t L=uint64_t(n)*(loops?n:n-1);
  if(s.size()!=L){why="length";return false;}
  for(auto x:s) if(x>=n){why="letter";return false;}
  for(int d=1;d<=3;d++){
    vector<uint8_t> c(uint64_t(n)*n,0);
    for(uint64_t i=0;i<L;i++){
      uint64_t j=i+d; if(j>=L) j-=L;
      uint8_t &e=c[uint64_t(s[i])*n+s[j]];
      if(e<255) e++;
    }
    for(uint32_t a=0;a<n;a++)for(uint32_t b=0;b<n;b++){
      int want=(loops||a!=b)?1:0;
      if(c[uint64_t(a)*n+b]!=want){why="lag "+to_string(d);return false;}
    }
  }
  return true;
}

// ---- field F_3[T]/(f), elements as coefficient triples ----
struct El{int c[3];};
struct Fld{int q,dg;
  El dec(int z)const{El e{{0,0,0}};for(int i=0;i<dg;i++){e.c[i]=z%3;z/=3;}return e;}
  int enc(El e)const{int z=0;for(int i=dg-1;i>=0;i--)z=3*z+e.c[i];return z;}
  El add(El a,El b)const{for(int i=0;i<3;i++)a.c[i]=(a.c[i]+b.c[i])%3;return a;}
  El neg(El a)const{for(int i=0;i<3;i++)a.c[i]=(3-a.c[i])%3;return a;}
  El mul(El a,El b)const{ // schoolbook then reduce
    int p[5]={0,0,0,0,0};
    for(int i=0;i<dg;i++)for(int j=0;j<dg;j++)p[i+j]+=a.c[i]*b.c[j];
    if(dg==2){p[0]-=p[2];p[2]=0;}             // T^2=-1
    else{for(int i=4;i>=3;i--){p[i-2]+=p[i];p[i-3]+=p[i];p[i]=0;}} // T^3=T+1
    El r{{0,0,0}};for(int i=0;i<dg;i++)r.c[i]=((p[i]%3)+3)%3;return r;}
};
string dir;
vector<int> ints(string f){ifstream in(dir+"/"+f);vector<int>v;int x;while(in>>x)v.push_back(x);NEED(!v.empty(),"cannot read "+f);return v;}

struct Pair{uint32_t n;W S,O;}; // windows at position 0

// slopes: field slope coded 0,1,2, 3=T, 4=-T; ring slope an integer
void slopes(uint64_t L,vector<int>&f,vector<int>&r){
  f={3,0,1, 2,3,0, 1,2,3, 0,1,2, 0,1,2};
  r={-1,1,0, 2,-2,1, 0,2,-2, 1,0,2, -1,1,0};
  auto fill=[](uint64_t len,vector<int>&v,vector<int>four,vector<int>five){
    uint64_t k5=len%4, k4; NEED(len>=5*k5,"short"); k4=(len-5*k5)/4;
    // different block order from the author's: fours first
    for(uint64_t i=0;i<k4;i++)v.insert(v.end(),four.begin(),four.end());
    for(uint64_t i=0;i<k5;i++)v.insert(v.end(),five.begin(),five.end());};
  fill(L-15,f,{3,0,1,2},{3,4,0,1,2});
  fill(L-12,r,{2,-1,1,0},{2,-2,-1,1,0});
  NEED(f.size()==L&&r.size()==L+3,"slope length");
  NEED(r[L]==-1&&r[L+1]==1&&r[L+2]==0,"ring wrap"); r.resize(L);
}
Pair mult(const Pair&p,int q,int b,bool check=true){
  NEED(p.n>=27,"order"); for(int i=0;i<15;i++)NEED(p.S[i]==p.O[i],"unmatched");
  Fld F{q,q==9?2:3}; int K=q*q; vector<int> P=ints(q==9?"nine.txt":"join.txt"); NEED((int)P.size()==K,"P");
  El sl[5]={{{0,0,0}},{{1,0,0}},{{2,0,0}},{{0,1,0}},{{0,2,0}}};
  vector<vector<int>> H(5,vector<int>(K)); vector<int> N(K);
  for(int k=0;k<K;k++){El u=F.dec(k%q),v=F.dec(k/q);
    for(int s=0;s<5;s++)H[s][k]=F.enc(F.add(u,F.mul(sl[s],v)));
    N[k]=F.enc(F.neg(u))+q*F.enc(F.neg(v));}
  int a=P[0],d=P[a];
  Pair o; uint64_t m=uint64_t(p.n)*q*b; NEED(m<65536,"too large"); o.n=m;
  vector<int> fS,rS,fO,rO; slopes(p.S.size(),fS,rS); slopes(p.O.size(),fO,rO);
  uint64_t states=uint64_t(K)*b*b; size_t cutS=0,cutO=0;
  for(int which=0;which<2;which++){
    W&out=which?o.O:o.S; out.reserve(m*(which?m-1:m));
    int k=0,x=0,y=0; bool have=false; uint64_t steps=0;
    do{
      auto put=[&](const W&w,const vector<int>&f,const vector<int>&r,size_t i,size_t j){
        for(;i<j;i++){long h=(x+(long)r[i]*y)%b; if(h<0)h+=b;
          out.push_back(uint16_t((uint64_t(w[i])*q+H[f[i]][k])*b+h));}};
      put(p.S,fS,rS,0,3);   if(k==a||k==d) y=(b-y)%b;                       // A
      put(p.S,fS,rS,3,6);   if(x==0) k=N[k];                               // B
      put(p.S,fS,rS,6,9);   if(k==a) y=(y+1)%b; if(k==0) x=(x+1)%b;        // C
      put(p.S,fS,rS,9,12);  if(x==0) k=N[k]; k=P[k];                       // D
      bool diag=(k/q==0&&y==0);
      if(!diag&&!have){have=true;(which?cutO:cutS)=out.size();} // same state in both runs
      if(which&&diag) put(p.O,fO,rO,12,p.O.size()); else put(p.S,fS,rS,12,p.S.size());
      steps++; NEED(steps<=states,"no closure");
    }while(k||x||y);
    if(steps!=states){ if(check) throw runtime_error("several cycles"); printf("  first return after %lu of %lu states\n",steps,states);}
  }
  auto rot=[](W&w,size_t c){W t;t.reserve(w.size());t.insert(t.end(),w.begin()+c,w.end());t.insert(t.end(),w.begin(),w.begin()+c);w.swap(t);};
  rot(o.S,cutS);rot(o.O,cutO); return o;
}
map<int,vector<int>> rows(){ifstream in(dir+"/rows.txt");string l;map<int,vector<int>>m;while(getline(in,l)){istringstream s(l);int n,x;s>>n;while(s>>x)m[n].push_back(x);}return m;}
W develop(int n,const vector<int>&c){int m=n-1;NEED((int)c.size()==m,"row length");W w;for(int j=0;j<m;j++){w.push_back(m);for(int x:c)w.push_back((x+j)%m);}return w;}
Pair seed(){
  Pair p;p.n=27; W S;for(int x:ints("strong.txt"))S.push_back(x); W O=develop(27,rows()[27]);
  NEED(balanced(S,27,true),"strong seed "+why);NEED(balanced(O,27,false),"ordinary seed "+why);
  for(int i=0;i<729;i++)p.S.push_back(S[(82+i)%729]);
  int ren[27],used[27]={0};for(int&i:ren)i=-1;
  for(int i=0;i<15;i++){int o=O[(675+i)%702],s=p.S[i];NEED(ren[o]==-1?!used[s]:ren[o]==s,"window pattern");ren[o]=s;used[s]=1;}
  for(int i=0;i<27;i++)if(ren[i]<0){int j=0;while(used[j])j++;ren[i]=j;used[j]=1;}
  for(int i=0;i<702;i++)p.O.push_back(ren[O[(675+i)%702]]);
  return p;
}
int main(int c,char**v){
 try{ dir=v[1];
  for(int i=2;i<c;i++){ string a=v[i];
   if(a=="short"){auto R=rows();NEED(R.size()==17&&R.begin()->first==17&&R.rbegin()->first==33,"orders");
     for(auto&e:R){W w=develop(e.first,e.second);NEED(balanced(w,e.first,false),"row "+to_string(e.first));
       int rej=0;for(size_t j=0;j<w.size();j++){W t=w;t[j]=(t[j]+1)%e.first;rej+=!balanced(t,e.first,false);}
       NEED(rej==(int)w.size(),"mutation accepted");
       printf("n=%d L=%zu balanced at 1,2,3; %d/%zu one-letter corruptions rejected\n",e.first,w.size(),rej,w.size());}
     continue;}
   if(a.rfind("bad:",0)==0){int b=atoi(a.c_str()+4);printf("forbidden b=%d\n",b);Pair p=mult(seed(),9,b,false);
     bool s=balanced(p.S,p.n,true);string ws=why;bool o=balanced(p.O,p.n,false);printf("  strong %s (%s), ordinary %s (%s)\n",s?"PASS":"fail",ws.c_str(),o?"PASS":"fail",why.c_str());continue;}
   int n=atoi(a.c_str()),j=0,b=n;NEED(n%243==0&&n%2,"order");while(b%3==0){b/=3;j++;}j-=5;
   Pair p=mult(seed(),j%2?27:9,b); for(int r=0;r<j/2;r++)p=mult(p,9,1);
   NEED((int)p.n==n,"order arithmetic");
   NEED(balanced(p.O,n,false),"ordinary "+why);NEED(balanced(p.S,n,true),"strong "+why);
   for(int t=0;t<15;t++)NEED(p.S[t]==p.O[t],"no new match");
   size_t mid=p.O.size()/3;uint16_t old=p.O[mid];p.O[mid]=(old+1)%n;NEED(!balanced(p.O,n,false),"mutation accepted");
   printf("n=%d = 3^%d*%d: ordinary L=%zu, strong L=%zu, 15-letter match, corruption rejected (%s)\n",n,j+5,b,p.O.size(),p.S.size(),why.c_str());fflush(stdout);
  }
 }catch(exception&e){printf("REJECTED: %s\n",e.what());return 1;}
}
