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

int main(int argc,char**argv){
    if(argc<2){fprintf(stderr,"usage: indep cert/cover\n");return 2;}
    ifstream in(argv[1]); int nr; long nw; in>>nr>>nw; vector<Word> reps(nr);
    for(int i=0;i<nr;i++){string s; in>>s; reps[i]=parseWord(s);}
    printf("read %d reps (header says %ld covered words, not used)\n",nr,nw);
    // Part A
    for(int i=0;i<nr;i++){ auto P=wordPts(reps[i]); if(P.size()!=21||!isArc(P,4)){printf("rep %d NOT a (21,4)-arc\n",i);return 1;} }
    printf("A: all %d reps are (21,4)-arcs\n",nr);
    // PGL(2,7) on directions as GL(2) matrices acting on (u,v)
    vector<array<int,4>> gl2; for(int a=0;a<7;a++)for(int b=0;b<7;b++)for(int c=0;c<7;c++)for(int d=0;d<7;d++) if(md(a*d-b*c)) gl2.push_back({a,b,c,d});
    auto dirMap=[&](const array<int,4>&g,int t){ V3 p=vecOf(t,0); V3 q={md(g[0]*p[0]+g[1]*p[1]), md(g[2]*p[0]+g[3]*p[1]),0}; int d,h; normPt(q,d,h); return d; };
    // Part B
    set<string> shapes={"33232223","33322223","33332213","33333113","33333203"};
    {
        long nvec=0; bool ok=true;
        for(int code=0;code<65536;code++){ array<int,8> s; int sum=0; for(int t=0;t<8;t++){s[t]=(code>>(2*t))&3; sum+=s[t];} if(sum!=20)continue; nvec++;
            bool found=false; for(auto&g:gl2){ array<int,8> s2; for(int t=0;t<8;t++) s2[dirMap(g,t)]=s[t]; if(shapes.count(sstr(s2))){found=true;break;} }
            if(!found){ok=false; printf("B: size vector %s reaches no shape\n",sstr(s).c_str());}
        }
        printf("B: %ld size vectors, all reach one of 5 shapes: %s\n",nvec,ok?"yes":"NO"); if(!ok)return 1;
    }
    // lines missing O: (A,B): h = A*U + B*V; for dir t<7: A+B t ; t=7: B
    auto lineH=[&](int A,int B,int t){ return t<7? md(A+B*t): B; };
    // Part C: catalogue enumeration, plain DFS over groups, subsets by bitmask with forced elements
    map<string, vector<Word>> cat;
    for(auto&sh:shapes){
        array<int,8> sz; for(int t=0;t<8;t++) sz[t]=sh[t]-'0';
        vector<vector<uint8_t>> opts(8);
        for(int t=0;t<8;t++) for(int m=0;m<128;m++){ if(__builtin_popcount(m)!=sz[t])continue; if(t==0 && (m&3)!=3)continue; if(t==7 && !(m&1))continue; opts[t].push_back(m);}
        vector<Word>& out=cat[sh];
        int cnt[49]={0}; Word w{};
        function<void(int)> rec=[&](int t){
            if(t==8){ out.push_back(w); return; }
            for(uint8_t m:opts[t]){
                bool bad=false; for(int A=0;A<7&&!bad;A++)for(int B=0;B<7;B++){ if((m>>lineH(A,B,t))&1){ if(cnt[A*7+B]>=4){bad=true;break;} } }
                if(bad)continue;
                for(int A=0;A<7;A++)for(int B=0;B<7;B++) if((m>>lineH(A,B,t))&1) cnt[A*7+B]++;
                w[t]=m; rec(t+1);
                for(int A=0;A<7;A++)for(int B=0;B<7;B++) if((m>>lineH(A,B,t))&1) cnt[A*7+B]--;
            }
        };
        rec(0);
        long ok=0; for(auto&x:out){ if(isArc(wordPts(x),4))ok++; }
        printf("C: shape %s catalogue %zu (re-verified arcs %ld)\n",sh.c_str(),out.size(),ok);
    }
    // Part D: images of reps
    unordered_set<Word,WH> img; long nimg=0;
    for(int r=0;r<nr;r++){
        auto P=wordPts(reps[r]);
        for(int o=0;o<21;o++){
            // T0: matrix whose inverse maps e3 -> P[o]; build basis: P[o], and two std vectors completing it
            V3 c=P[o]; // find M with M*c = e3 : choose invertible B with columns b1,b2,c, M=B^{-1}
            int Bm[3][3]; bool got=false;
            V3 E[3]={V3{1,0,0},V3{0,1,0},V3{0,0,1}};
            for(int i=0;i<3&&!got;i++)for(int j=i+1;j<3&&!got;j++){
                int det=md(E[i][0]*(E[j][1]*c[2]-E[j][2]*c[1]) - E[i][1]*(E[j][0]*c[2]-E[j][2]*c[0]) + E[i][2]*(E[j][0]*c[1]-E[j][1]*c[0]));
                if(det){ for(int k=0;k<3;k++){Bm[k][0]=E[i][k];Bm[k][1]=E[j][k];Bm[k][2]=c[k];} got=true; }
            }
            // invert Bm mod 7 via adjugate
            int M[3][3]; {int det=0; int (&b)[3][3]=Bm;
                det=md(b[0][0]*(b[1][1]*b[2][2]-b[1][2]*b[2][1]) - b[0][1]*(b[1][0]*b[2][2]-b[1][2]*b[2][0]) + b[0][2]*(b[1][0]*b[2][1]-b[1][1]*b[2][0]));
                int id=inv7[det];
                for(int i=0;i<3;i++)for(int j=0;j<3;j++){ int r1=(j+1)%3,r2=(j+2)%3,c1=(i+1)%3,c2=(i+2)%3; M[i][j]=md((b[r1][c1]*b[r2][c2]-b[r1][c2]*b[r2][c1])*id);} }
            vector<V3> Q; for(auto&p:P){ V3 q; for(int i=0;i<3;i++) q[i]=md(M[i][0]*p[0]+M[i][1]*p[1]+M[i][2]*p[2]); Q.push_back(q);}
            { int d,h; normPt(Q[o],d,h); if(d!=-1){printf("T0 bug\n");return 1;} }
            for(auto&g:gl2){
                // apply (u,v)->(g u), h unchanged ; then translations h -> h + e u' + f v'  (on transformed coords)
                vector<V3> R2; R2.reserve(20);
                array<int,8> sz{};
                for(int i=0;i<21;i++){ if(i==o)continue; V3 q=Q[i]; V3 s={md(g[0]*q[0]+g[1]*q[1]), md(g[2]*q[0]+g[3]*q[1]), q[2]}; R2.push_back(s); int d,h; normPt(s,d,h); if(d<0){printf("collision\n");return 1;} sz[d]++; }
                if(!shapes.count(sstr(sz)))continue;
                for(int e=0;e<7;e++)for(int f=0;f<7;f++){
                    Word w{}; for(auto&s:R2){ V3 s2={s[0],s[1],md(s[2]+e*s[0]+f*s[1])}; int d,h; normPt(s2,d,h); w[d]|=1<<h; }
                    if((w[0]&3)!=3 || !(w[7]&1)) continue;
                    img.insert(w); nimg++;
                }
            }
        }
    }
    printf("D: %ld normalized images, %zu distinct\n",nimg,img.size());
    long tot=0,miss=0; for(auto&kv:cat) for(auto&w:kv.second){ tot++; if(!img.count(w)){ if(miss<5) printf("D: MISSING %s\n",wstr(w).c_str()); miss++; } }
    long extra=0; { unordered_set<Word,WH> cs; for(auto&kv:cat) for(auto&w:kv.second) cs.insert(w); for(auto&w:img) if(!cs.count(w)) extra++; }
    printf("D: catalogue total %ld, missing from rep images %ld, images outside catalogue %ld\n",tot,miss,extra);
    if(miss) return 1;
    if(getenv("SKIP_E")){puts("E skipped"); return 0;}
    // Part E: lift search
    long totalNodes=0; int lifts=0;
    for(int r=0;r<nr;r++){
        auto P=wordPts(reps[r]);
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
        auto canPlace=[&](int i,int h){ for(int L:on[i][h]) if(cnt[L]>=5) return false; return true; };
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
    printf("E: lifts found %d over %d reps, nodes %ld\n",lifts,nr,totalNodes);
    puts(lifts?"RESULT: LIFT EXISTS":"RESULT: NO LIFT, coverage complete");
    return lifts?1:0;
}
