// Discovery search. Independent checker in check_lower.cpp.
// Line r = n-1+x-y. Bits indexed by x, one for occupied or exterior.
// Sweep up to y-x=3, then try y-x=2 against a reflected frontier.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int n,w,h;
struct Tile{U a[5];};
struct P{U x,y;};
struct F{int x[7],y[7];};
F ori[8]; Tile pos[64][8];
U b[1000];
int cnt[64];
const int LG=24;
P mem[1<<LG];uint16_t dep[1<<LG];
// Bar runs right or down. Normalize at the leftmost first-line cell.
void gen(){
 int j=0;
 for(int d=1;d<=2;d++)for(int side:{1,-1})for(int v:{0,1}){
    F f;
    for(int i=0;i<7;i++){
      int t=i<5?i:d+i-5,s=i<5?0:side;
      f.x[i]=v?s:t;
      f.y[i]=(v?t:s)+f.x[i];
    }
    int z=0;for(int i=1;i<7;i++)if(!f.y[i])z=min(z,f.x[i]);
    for(int i=0;i<7;i++)f.x[i]-=z;
    ori[j++]=f;
    for(int x=0;x<56;x++){
      Tile a={};bool ok=true;
      for(int i=0;i<7;i++)if(x+f.x[i]<0)ok=false;else a.a[f.y[i]]|=1ULL<<(x+f.x[i]);
      if(ok)pos[x][cnt[x]++]=a;
    }
 }
}
// Check that every free cell on p[0] has support. z_i gives all
// starting positions for one orientation, using the five lines.
inline bool fail(U*p){
U z0=(~p[0])&((~p[1])>>1)&((~p[2])>>2)&((~p[3])>>3)&((~p[4])>>4)&((~p[0])>>1)&((~p[1])>>2);
U z1=((~p[0])>>1)&((~p[1])>>1)&((~p[2])>>1)&((~p[3])>>1)&((~p[4])>>1)&(~p[0])&(~p[1]);
U z2=(~p[0])&((~p[1])>>1)&((~p[2])>>2)&((~p[3])>>3)&((~p[4])>>4)&((~p[2])>>1)&((~p[3])>>2);
U z3=(~p[0])&(~p[1])&(~p[2])&(~p[3])&(~p[4])&((~p[2])>>1)&((~p[3])>>1);
U z4=(~p[0])&((~p[1])>>1)&((~p[2])>>2)&((~p[3])>>3)&((~p[4])>>4)&((~p[1])>>2)&((~p[2])>>3);
U z5=(~p[0])&(~p[1])&(~p[2])&(~p[3])&(~p[4])&((~p[1])<<1)&((~p[2])<<1);
U z6=(~p[0])&((~p[1])>>1)&((~p[2])>>2)&((~p[3])>>3)&((~p[4])>>4)&((~p[3])>>2)&((~p[4])>>3);
U z7=(~p[0])&(~p[1])&(~p[2])&(~p[3])&(~p[4])&((~p[3])>>1)&((~p[4])>>1);
return (~p[0]&~(z0|(z0<<1)|(z1<<1)|z1|z2|z3|z4|z5|z6|z7));}
U mask[1000];
// In a ten-column window at either end, require an extension
// over eight diagonals. Forget cells beyond the window. On the
// right use the coordinates (n-1-y,n-1-x), preserving line numbers.
namespace Patch{
using T=__uint128_t;
const int K=10,M=8;
const U one=(1ULL<<K)-1;
T options[128][56];int ct[128];
U cache[1<<23];
T suffix[2][1000];
void init(){
 for(auto f:ori)for(int r=0;r<M;r++)for(int x=0;x<=K;x++){
    bool ok=true; T a=0;
    for(int i=0;i<7;i++){
      int y=r+f.y[i],c=x+f.x[i];
      if(c<0)ok=false;
      if(c>=0&&c<K&&y<M)a|=T(1)<<(y*K+c);
    }
    if(!ok||!a)continue;
    int i=U(a)?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);
    assert(ct[i]<56); options[i][ct[i]++]=a;
 }
}
void reset(){
 memset(cache,0xff,sizeof cache);
 for(int r=0;r<=n;r++)for(int side=0;side<=1;side++){
    T a=0;
    for(int i=4;i<M;i++)for(int j=0;j<K;j++){
       int x=side?r+i-j:j;
       if(x>=0&&x<64&&((mask[r+i]>>x)&1))a|=T(1)<<(i*K+j);
    }
    suffix[side][r]=a;
 }
}
bool fill(T a){
 if(!a)return true;
 int i=U(a)?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);
 for(int j=0;j<ct[i];j++){
    T m=options[i][j];
    if((a&m)==m&&fill(a^m))return true;
 }
 return false;
}
inline bool bad(U a,int side,int r){
 U k= a| (U(2*r+side)<<(K*4));
 U &c=cache[(k*0xd6e8feb86659fd93ULL)>>41];
 if((c>>1)!=k)c=k*2+!fill(a|suffix[side][r]);
 return c&1;
}
inline U rev(U a){
 a=((a&0x5555555555555555ULL)<<1)|((a>>1)&0x5555555555555555ULL);
 a=((a&0x3333333333333333ULL)<<2)|((a>>2)&0x3333333333333333ULL);
 a=((a&0x0f0f0f0f0f0f0f0fULL)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0fULL);
 return __builtin_bswap64(a);
}
inline bool left(U*p,int r){
 U a=0;for(int i=0;i<4;i++)a|=(~p[i]&one)<<(K*i);
 return bad(a,0,r);
}
inline bool right(U*p,int r){
 if(r<K-1||r>=w+K-2)return false;
 U a=0;for(int i=0;i<4;i++)a|=((~p[i]>>(r+i+1-K))&one)<<(K*(3-i));
 return bad(rev(a)>>(64-4*K),1,r);
}
}

struct Step {int x,r,i;};
vector<Step> path,ans;
struct H{size_t operator()(P a)const{U h= a.x*0xd6e8feb86659fd93ULL+a.y*0x9e3779b97f4a7c15ULL;h^=h>>27;h*=0x9e3779b97f4a7c15ULL;return h^(h>>32);}};
bool operator==(P a,P b){return a.x==b.x&&a.y==b.y;}
unordered_set<P,H> have;
P target;
bool restore,done;
// Optional exhaustive enumeration of the equality board.
// Pass 1 records terminal profiles, pass 2 records the matching
// longer histories, pass 3 combines these with all shorter histories.
int pass=0;
unordered_map<P, vector<vector<Step>>, H> matches;
void emit(ostream& out,const vector<Step>& other) {
    for(int k=0;k<2;k++)for(auto [x,r,id]:k?other:path){
        for(int l=0;l<5;l++)for(U a=pos[x][id].a[l];a;a&=a-1){
            int X=__builtin_ctzll(a),Y=X+n-1-r-l;
            if(k)swap(X,Y);
            out<<X<<" "<<Y<<" ";
        }
        out<<"\n";
    }
}
inline P pack(U a,U b,U c,U d){return {uint32_t(a)|(b<<32),uint32_t(c)|(d<<32)};}

void go(int r){
 U*p=b+r;
 if(!~*p){
    if(fail(p+1)||Patch::left(p+1,r+1)||Patch::right(p+1,r+1))return;
    P a=pack(~p[1],~p[2],~p[3],~p[4]);
    if(r==n-3){
       P q=pack((mask[r+4]&p[4])>>2,(mask[r+3]&p[3])>>1,mask[r+2]&p[2],(mask[r+1]&p[1])<<1);
       if(pass==2){
           if(have.count(q))matches[q].push_back(path);
           return;
       }
       if(have.count(q)){target=q;done=true;ans=path;}
       return;
    }
    if(r==n-4){
       if(pass==3){
           auto it=matches.find(a);
           if(it!=matches.end())for(auto& other:it->second)emit(cout,other);
           return;
       }
       if(pass==2){go(r+1);return;}
       if(pass==1){have.insert(a);return;}
       if(restore){
          if(a==target)done=true;
          return;
       }
       if(!have.insert(a).second)return;
    }
    if(pass>=2){go(r+1);return;}
    U k=(a.x*0xd6e8feb86659fd93ULL+a.y*0x9e3779b97f4a7c15ULL+U(r)*0x925c6e1cb4ac36b1ULL)>>(64-LG);
    if(dep[k]==r+1&&mem[k]==a)return;
    dep[k]=r+1;mem[k]=a;
    go(r+1);
    return;
 }
 int x=__builtin_ctzll(~*p);
 for(int i=0;i<cnt[x];i++){
   auto &u=pos[x][i].a;
   if((p[0]&u[0])|(p[1]&u[1])|(p[2]&u[2])|(p[3]&u[3])|(p[4]&u[4]))continue;
   for(int j=0;j<5;j++)p[j]^=u[j];
   path.push_back({x,r,i});
   go(r);
   for(int j=0;j<5;j++)p[j]^=u[j];
   if(done)return;
   path.pop_back();
 }
}
// Recover the matching half by searching for its saved profile.
bool solve(ostream* out){
    n=w+h;
    assert(w>=1 && w<=29 && h>=1 && 4<=n && n<490);
    memset(b,-1,sizeof b);
    memset(dep,0,sizeof dep);
    for(int x=0;x<n && x<64;x++)for(int y=0;y<n;y++)
        if(x<w || y<w)b[n-1+x-y]^=1ULL<<x;
    for(int i=0;i<1000;i++)mask[i]=~b[i];
    Patch::reset();
    path.clear(); have.clear(); restore=done=false;
    go(0);
    if(done && out){
        memset(dep,0,sizeof dep);
        path.clear(); restore=true; done=false;
        go(0);
        assert(done);
        emit(*out,ans);
    }
    return done;
}

int main(int argc,char**argv){
    gen(); Patch::init();
    if(argc==2 && string(argv[1])=="--all"){
        w=21; h=12; pass=1;
        solve(nullptr);
        pass=2; go(0);
        pass=3; go(0);
        return 0;
    }
    if(argc==3) {
        w=stoi(argv[1]); h=stoi(argv[2]);
        return solve(&cout)?0:1;
    }
    // Generate candidates by factoring the area.
    int checked=0;
    for(int t=1;t<135;t++) for(w=1;w*w<7*t;w++) {
        if(7*t%w || (7*t/w-w)%2) continue;
        h=(7*t/w-w)/2;
        if(solve(nullptr)) {
            cerr<<"Unexpected hit at "<<w<<" "<<h<<endl;
            return 1;
        }
        cout<<w+h<<" "<<w<<" "<<t<<endl;
        ++checked;
    }
    cerr<<"Excluded "<<checked<<" candidates"<<endl;
}
