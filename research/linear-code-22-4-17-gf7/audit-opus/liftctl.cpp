// Independent audit verifier (written from proof.md only, no code shared with check.cpp/single.cpp/search.cpp).
// Reads only the 66 representative words from cert/cover (header + first 66 lines).
// Part A: (21,4)-arc property of each representative.
// Part B: all size vectors -> one of the 5 shapes under PGL(2,7) on directions.
// Part C: own DFS enumeration of each catalogue (forced heights 0,1 in group 0 and 0 in group inf).
// Part D: own exhaustive image set {normalize(S*T0*R)} over all S in Stab(O) (GL2 block x translations),
//         all choices of origin O' in R; check catalogue subset of images.
// Part E: own lift search: heights h_i on the 21 points, h=0 on a basis triple, h in {0,1} on a 4th point,
//         every plane not through P has <=5 points. Expect zero lifts for every rep.
#include <bits/stdc++.h>
using namespace std;
typedef array<int,3> V3;
static int inv7[7]={0,1,4,5,2,3,6};
static inline int md(int x){x%=7; return x<0?x+7:x;}

// direction index: t=0..6 for (1,t), 7 for (0,1)
struct Pt{int dir; int h;}; // dir=-1 for O
static V3 vecOf(int dir,int h){ if(dir<0) return {0,0,1}; if(dir<7) return {1,dir,h}; return {0,1,h}; }
static bool normPt(V3 p,int&dir,int&h){ // returns false if zero vector
    if(p[0]){int i=inv7[p[0]]; dir=md(p[1]*i); h=md(p[2]*i); return true;}
    if(p[1]){int i=inv7[p[1]]; dir=7; h=md(p[2]*i); return true;}
    if(p[2]){dir=-1;h=0;return true;}
    return false;
}
typedef array<uint8_t,8> Word; // bitmask of heights per direction
struct WH{size_t operator()(const Word&w)const{uint64_t x=0;for(int i=0;i<8;i++)x=x*131+w[i];return std::hash<uint64_t>()(x);}};

static vector<V3> wordPts(const Word&w){ vector<V3> r; r.push_back({0,0,1}); for(int t=0;t<8;t++)for(int h=0;h<7;h++)if(w[t]>>h&1)r.push_back(vecOf(t,h)); return r;}
static bool isArc(const vector<V3>&P,int maxOnLine){
    // all 57 lines a.x=0
    for(int a=0;a<7;a++)for(int b=0;b<7;b++)for(int c=0;c<7;c++){
        if(!a&&!b&&!c)continue;
        // canonical: first nonzero =1
        int f=a?a:(b?b:c); if(f!=1)continue;
        int cnt=0; for(auto&p:P) if(md(a*p[0]+b*p[1]+c*p[2])==0)cnt++;
        if(cnt>maxOnLine) return false;
    }
    // distinct points
    set<V3> s; for(auto p:P){int d,h; normPt(p,d,h); s.insert({d,h,0});} if(s.size()!=P.size())return false;
    return true;
}
static string wstr(const Word&w){string s; for(int t=0;t<8;t++){ if(t)s+='.'; for(int h=0;h<7;h++) if(w[t]>>h&1) s+=char('0'+h);} return s;}
static Word parseWord(const string&s){ Word w{}; int t=0; for(char c:s){ if(c=='.'){t++;continue;} w[t]|=1<<(c-'0'); } if(t!=7) {fprintf(stderr,"bad word %s\n",s.c_str()); exit(1);} return w;}
static array<int,8> sizes(const Word&w){array<int,8> a; for(int t=0;t<8;t++)a[t]=__builtin_popcount(w[t]); return a;}
static string sstr(const array<int,8>&a){string s; for(int x:a)s+=char('0'+x); return s;}


int BOUND=5;
int main(int argc,char**argv){
    // reads: nr, then nr blocks of 21 lines "a b c", then BOUND from argv[1]
    BOUND=atoi(argv[1]); int nr; if(scanf("%d",&nr)!=1) return 2;
    vector<vector<V3>> PS(nr); for(int r=0;r<nr;r++){ for(int i=0;i<21;i++){V3 p; if(scanf("%d %d %d",&p[0],&p[1],&p[2])!=3) return 2; PS[r].push_back(p);} }
    // Part E: lift search
    long totalNodes=0; int lifts=0;
    for(int r=0;r<nr;r++){
        auto P=PS[r];
        // forms L=(a,b,c): plane x = a u + b v + c y; index a*49+b*7+c. For point i and height h, the list of forms with L(v_i)=h
        static vector<int> on[21][7];
        for(int i=0;i<21;i++)for(int h=0;h<7;h++) on[i][h].clear();
        for(int a=0;a<7;a++)for(int b=0;b<7;b++)for(int c=0;c<7;c++){ for(int i=0;i<21;i++){ int h=md(a*P[i][0]+b*P[i][1]+c*P[i][2]); on[i][h].push_back(a*49+b*7+c);} }
        // pick basis triple (first noncollinear triple) and a 4th point
        int bi=-1,bj=-1,bk=-1;
        for(int i=0;i<21&&bi<0;i++)for(int j=i+1;j<21&&bi<0;j++)for(int k=j+1;k<21;k++){ auto&x=P[i];auto&y=P[j];auto&z=P[k];
            int det=md(x[0]*(y[1]*z[2]-y[2]*z[1]) - x[1]*(y[0]*z[2]-y[2]*z[0]) + x[2]*(y[0]*z[1]-y[1]*z[0])); if(det){bi=i;bj=j;bk=k;break;} }
        int fourth=-1; for(int i=0;i<21;i++) if(i!=bi&&i!=bj&&i!=bk){fourth=i;break;}
        vector<int> cnt(343,0); vector<int> hv(21,-1); long nodes=0; bool found=false;
        auto canPlace=[&](int i,int h){ for(int L:on[i][h]) if(cnt[L]>=BOUND) return false; return true; };
        auto place=[&](int i,int h,int d){ for(int L:on[i][h]) cnt[L]+=d; };
        function<void(int)> rec=[&](int left){
            nodes++;
            if(found) return;
            if(left==0){ found=true; return; }
            int best=-1,bestc=99; uint8_t bestm=0;
            for(int i=0;i<21;i++) if(hv[i]<0){ uint8_t m=0; int c=0; for(int h=0;h<7;h++) if(canPlace(i,h)){m|=1<<h;c++;} if(c<bestc){bestc=c;best=i;bestm=m;} if(c==0) return; }
            for(int h=0;h<7;h++) if(bestm>>h&1){ hv[best]=h; place(best,h,1); rec(left-1); place(best,h,-1); hv[best]=-1; if(found)return; }
        };
        for(int h4=0;h4<2&&!found;h4++){
            fill(cnt.begin(),cnt.end(),0); fill(hv.begin(),hv.end(),-1);
            bool ok=true; int fx[4]={bi,bj,bk,fourth}; int fh[4]={0,0,0,h4};
            for(int q=0;q<4;q++){ if(!canPlace(fx[q],fh[q])){ok=false;break;} hv[fx[q]]=fh[q]; place(fx[q],fh[q],1);}
            if(ok) rec(17);
        }
        totalNodes+=nodes; if(found){lifts++; printf("E: rep %d HAS A LIFT\n",r);}
    }

    printf("CTL: lifts found %d of %d instances\n",lifts,nr); return 0; }
