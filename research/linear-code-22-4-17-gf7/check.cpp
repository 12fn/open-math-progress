// Standalone verifier, C++17. Uses ordinary integer incidence counters.
// No calls to, files included from, or tables compiled by the generator.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
[[noreturn]] void reject(const string &where){
    cerr<<"REJECT "<<where<<"\n"; exit(1);
}
void check(bool ok,const string &why){ if(!ok) reject(why); }
string token(istream &in){
    string s;
    if(!(in>>s)) reject("incomplete file");
    return s;
}
int number(istream &in) {
    string s=token(in);
    check(!s.empty()&&s.size()<=7,"integer length");
    int n=0;
    for(char c:s){
        check(c>='0'&&c<='9',"expected number");
        n=n*10+c-'0';
    }
    check(to_string(n)==s,"integer format");
    return n;
}
void done(istream &in){
    string s;
    check(!(in>>s)&&in.eof()&&!in.bad(),"file length or read error");
}
int elem(char c){
    check(c>='0'&&c<='6',"field element");
    return c-'0';
}
void witness(istream &in){
    int g[4][23];
    for(auto &row:g) {
        string s=token(in);
        check(s.size()==23,"matrix width");
        for(int j=0;j<23;j++) row[j]=elem(s[j]);
    }
    done(in);
    int min23=23,min22=22;
    array<int,24> dist{};
    for(int i=1;i<2401;i++){
        int n=0;
        for(int j=0;j<23;j++){
            int s=0,r=i;
            for(auto &row:g){s+=(r%7)*row[j]; r/=7;}
            if(s%7!=0)n++;
            if(j==21) min22=min(min22,n);
        }
        min23=min(min23,n);
        dist[n]++;
    }
    check(min23==17&&min22==16,"generator matrix minimum");
    cout<<"witness d23="<<min23<<" d22="<<min22<<" nonzero weights";
    for(int i=1;i<=23;i++) if(dist[i])cout<<" "<<i<<"="<<dist[i];
    cout<<endl;
}

// All profiles in the order t=0,1,...,6,infinity. Derive canonical
// profiles independently as the lex largest within each orbit
// subject to the two end groups being full.
using Shape = array<int,8>;
int ratio(int a,int b){ // direction of (a,b)
    a%=7; b%=7;
    if(!a){check(b!=0,"zero direction");return 7;}
    for(int j=0;j<7;j++) if(j*a%7==b)return j;
    reject("division");
}
int U(int t){return t==7?0:1;}
int V(int t){return t==7?1:t;}
set<Shape> shapes(){
    set<Shape> all;
    for(int i=0;i<65536;i++){
        Shape p;
        int sum=0,r=i;
        for(int &v:p){v=r%4; r/=4; sum+=v;}
        if(sum==20)all.insert(p);
    }
    set<Shape> types;
    while(!all.empty()){
        Shape p=*all.begin(),best{};
        for(int a=0;a<7;a++) for(int b=0;b<7;b++)
        for(int c=0;c<7;c++) for(int d=0;d<7;d++) if((a*d-b*c)%7){
            Shape q{};
            for(int t=0;t<8;t++)
                q[ratio(a*U(t)+b*V(t),c*U(t)+d*V(t))]=p[t];
            all.erase(q);
            if(q[0]==3&&q[7]==3)best=max(best,q);
        }
        check(best[0]==3,"normalization of directions");
        types.insert(best);
    }
    return types;
}

// A word represents O=(0,0,1) and the twenty (U(t),V(t),height).
using Word = array<vector<int>,8>;
Shape sizes(const Word &a){
    Shape p;
    for(int t=0;t<8;t++) p[t]=int(a[t].size());
    return p;
}
Word readWord(istream &in,const set<Shape> &allowed){
    string s=token(in);
    check(s.size()==27,"point list length");
    Word w;
    int t=0;
    for(char c:s){
        if(c=='.'){check(++t<=7,"too many groups");continue;}
        int i=elem(c);
        check(w[t].empty()||i>w[t].back(),"group order");
        w[t].push_back(i);
    }
    check(allowed.count(sizes(w))==1,"invalid profile");
    check(w[0][0]==0&&w[0][1]==1&&w[7][0]==0,"normalization");
    return w;
}
using Vec = array<int,3>;
set<Vec> image(const Word &w,const string &matrix){
    check(matrix.size()==9,"matrix size");
    int m[3][3];
    for(int i=0;i<9;i++)m[i/3][i%3]=elem(matrix[i]);
    int det=0;
    for(int i=0;i<3;i++){
        int j=(i+1)%3,k=(i+2)%3;
        det+=m[0][i]*(m[1][j]*m[2][k]-m[1][k]*m[2][j]);
    }
    check(det%7!=0,"singular map");
    set<Vec> pts;
    auto insertPoint=[&](int a,int b,int h){
        Vec z;
        for(int i=0;i<3;i++) z[i]=(a*m[i][0]+b*m[i][1]+h*m[i][2])%7;
        int first=z[0]?z[0]:(z[1]?z[1]:z[2]);
        check(first!=0,"zero image");
        for(int &x:z)x=ratio(first,x);
        pts.insert(z);
    };
    insertPoint(0,0,1);
    for(int t=0;t<8;t++) for(int h:w[t])insertPoint(U(t),V(t),h);
    check(pts.size()==21,"projective image cardinality");
    return pts;
}

// Independent reconstruction. Select points one at a time, using
// counts on the lines h=A*u+B*v. Disallow a point on a full line.
struct PlaneCatalog {
    int through[8][7][7]; // 7 lines for each point, excluding its O-line
    int hits[49]{};
    Shape p;
    Word w;
    set<Word> missing;
    explicit PlaneCatalog(Shape shape):p(shape){
        for(int t=0;t<8;t++)for(int h=0;h<7;h++) {
            int n=0;
            for(int A=0;A<7;A++)for(int B=0;B<7;B++)
                if((A*U(t)+B*V(t))%7==h)through[t][h][n++]=7*B+A;
            check(n==7,"line pencil");
        }
    }
    void visit(int step){
        // first and last groups, then 1..6
        if(step==8){
            if(!missing.erase(w)) reject("cover misses a planar configuration");
            return;
        }
        int t=step==0?0:(step==1?7:step-1);
        int need=p[t]-int(w[t].size());
        if(!need){visit(step+1);return;}
        int lo=w[t].empty()?0:w[t].back()+1;
        int hi=7-need;
        if((t==0&&need>=2)||(t==7&&need==3)) hi=lo;
        for(int h=lo;h<=hi;h++){
            auto &ls=through[t][h];
            bool good=true;
            for(int l:ls) if(hits[l]==4) {good=false;break;}
            if(!good)continue;
            for(int l:ls)++hits[l];
            w[t].push_back(h);
            visit(step);
            w[t].pop_back();
            for(int l:ls)--hits[l];
        }
    }
};

// Within a group, take all bijections by selecting distinct indices
// recursively. Store for each point the 7 planes through it at each slope.
struct Assignment {
    int m=0;
    int plane[6][21]{}; // 3 points times 7 planes, repetitions count
};
struct Join {
    vector<Assignment> opts[8];
    int order[8]={0,7,1,2,3,4,5,6};
    int hit[6][49]{};
    void local(int t,const vector<int>& y,const vector<int>& x,
               int j,int used,array<int,3> h){
        if(j<int(y.size())){
            if(j>=3)reject("invalid group width");
            for(int k=0;k<int(x.size());k++){
                if((used>>k)&1)continue;
                if(t==0&&j<2&&x[k]!=j)continue;
                if(t==7&&j==0&&x[k]!=0)continue;
                h[j]=x[k];
                local(t,y,x,j+1,used|(1<<k),h);
            }
            return;
        }
        // Three points (y,x) in the group have to be noncollinear.
        if(j==3&&((h[2]-h[0])*(y[1]-y[0])-(h[1]-h[0])*(y[2]-y[0]))%7==0)return;
        opts[t].emplace_back();
        Assignment &z=opts[t].back();
        z.m=j*7;
        for(int s=1;s<=6;s++)for(int i=0;i<j;i++)for(int r=0;r<7;r++){
            // x = A*u+B*v+s*y. Vary B for finite t, A otherwise.
            int d=(h[i]+98-s*y[i]-r*(t==7?0:t))%7;
            z.plane[s-1][7*i+r]=t==7?7*r+d:7*d+r;
        }
    }
    bool exists(int step,int slopes){
        if(step==8)return true;
        for(const auto &z:opts[order[step]]){
            bool ok=true;
            int s=0;
            for(;s<slopes&&ok;++s) {
                for(int i=0;i<z.m;i++)
                    if(++hit[s][z.plane[s][i]]>5) ok=false;
            }
            bool sat=ok&&exists(step+1,slopes);
            while(s>0) {
                --s;
                for(int i=0;i<z.m;i++)--hit[s][z.plane[s][i]];
            }
            if(sat)return true;
        }
        return false;
    }
    void verify(const Word &y,const Word &x,int k){
        for(int t=0;t<8;t++){
            opts[t].clear();
            local(t,y[t],x[t],0,0,{});
        }
        if(exists(0,k))reject("lift threshold too small or a lift exists");
        if(k>0&&!exists(0,k-1))reject("lift threshold too large");
    }
};

int main(int argc,char**argv){
    check(argc==2,"supply certificate directory");
    string base=string(argv[1])+"/";
    ifstream g(base+"G"),cover(base+"cover"),lift(base+"lift");
    witness(g);
    set<Shape> types=shapes();
    int n=number(cover),m=number(cover);
    check(n>0&&n<=m&&m<=1000000,"cover header");
    vector<Word> roots;
    for(int i=0;i<n;i++)roots.push_back(readWord(cover,types));
    map<Shape,vector<Word>> table;
    for(int i=0;i<m;i++){
        Word w=readWord(cover,types);
        int id=number(cover);
        check(id<n,"root index");
        check(image(roots[id],token(cover))==image(w,"100010001"),"incorrect projectivity");
        table[sizes(w)].push_back(w);
    }
    done(cover);
    for(auto &r:roots) {
        auto &v=table[sizes(r)];
        check(find(v.begin(),v.end(),r)!=v.end(),"unlisted representative");
    }
    for(Shape p:types){
        PlaneCatalog gen(p);
        auto &v=table[p];
        gen.missing.insert(v.begin(),v.end());
        check(gen.missing.size()==v.size(),"duplicate configuration");
        gen.visit(0);
        check(gen.missing.empty(),"extra configuration");
        for(int c:p)cout<<c;
        cout<<" catalog="<<v.size()<<" roots="<<count_if(roots.begin(),roots.end(),
            [&](const Word &r){return sizes(r)==p;})<<endl;
    }
    cout<<"verified "<<m<<" projectivities from "<<n<<" roots"<<endl;
    long long total=0,hist[7]{};
    Join J;
    for(auto &a:roots){
        string cert=token(lift);
        auto &partners=table[sizes(a)];
        check(cert.size()==partners.size(),"threshold list length");
        for(size_t i=0;i<partners.size();i++){
            int k=elem(cert[i]);
            J.verify(a,partners[i],k);
            ++total;
            ++hist[k];
        }
    }
    done(lift);
    cout<<"verified "<<total<<" pairs, threshold counts";
    for(auto f:hist)cout<<" "<<f;
    cout<<"\nACCEPT\n";
}
