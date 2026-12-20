// Dense BFS on rooted trees with repeated colours. Build with OpenMP.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
using U=unsigned;
using L=unsigned long long;
struct T{U m,r;}; // multiset number, tree number in that multiset
struct Block{U at,a,b;};
constexpr int MAX=4096;
U cnt[MAX],len[MAX],full;
U *base[MAX];
vector<Block> parts[MAX];
string alphabet;
vector<int> radix,unit;
bool sub(U a,U m){
    for(int x:radix){if(a%x>m%x)return false;a/=x;m/=x;}
    return true;
}
void init(string s) {
    sort(s.begin(),s.end());
    int n=1;
    for(char c:s)if(alphabet.empty()||c!=alphabet.back()){
        alphabet+=c; unit.push_back(n);
        radix.push_back(1+count(s.begin(),s.end(),c));n*=radix.back();
    }
    assert(n<=MAX); full=n-1;
    for(U m=1;m<=full;m++){
        for(U j=0;j<radix.size();j++)len[m]+=m/unit[j]%radix[j];
        if(len[m]==1){cnt[m]=1;continue;}
        base[m]=new U[m+1]();
        L total=0;
        for(U a=1;a<=m/2;a++) if(sub(a,m)){
            U b=m-a;
            base[m][a]=total;
            parts[m].push_back({U(total),a,b});
            total+=a==b ? L(cnt[a])*(cnt[a]+1)/2 : L(cnt[a])*cnt[b];
        }
        assert(total<4294967295ULL);
        cnt[m]=total;
    }
}
inline T join(T x,T y){
    if(x.m>y.m)swap(x,y);
    U m=x.m+y.m,i=base[m][x.m];
    if(x.m==y.m){
        U b=max(x.r,y.r);
        return {m,i+b*(b+1)/2+min(x.r,y.r)};
    }
    return {m,i+x.r*cnt[y.m]+y.r};
}
inline void unpack(T t,T &x,T &y){
    auto &v=parts[t.m];
    auto p=upper_bound(v.begin(),v.end(),t.r,[](U k,Block z){return k<z.at;})-1;
    U r=t.r-p->at,a=p->a,b=p->b;
    if(a==b){
        U j=U((sqrt(8.*r+1)-1)/2);
        x={a,r-j*(j+1)/2};y={b,j};
    }else{x={a,r/cnt[b]};y={b,r%cnt[b]};}
}
T readtree(string &s,int &i){
    char c=s.at(i++);
    if(c!='(')return {U(unit.at(alphabet.find(c))),0};
    T t=readtree(s,i);
    assert(s.at(i++)==',');
    T u=readtree(s,i);
    assert(s.at(i++)==')');
    return join(t,u);
}
string printtree(T t){
    if(len[t.m]==1)return string(1,alphabet[find(unit.begin(),unit.end(),t.m)-unit.begin()]);
    T a,b;unpack(t,a,b);
    return "("+printtree(a)+","+printtree(b)+")";
}
// Return all rotations of t. Changes inside x leave the partition x.m,y.m fixed.
int rotations(T t, T *out,T &x,T &y){
    unpack(t,x,y);
    T a,b;
    int n=0;
    if(len[x.m]>1){
        n=rotations(x,out,a,b);
        if(x.m!=y.m){
            U scale=cnt[y.m],off=t.r-x.r*scale;
            for(int j=0;j<n;j++)out[j]={t.m,off+scale*out[j].r};
        }else for(int j=0;j<n;j++)out[j]=join(out[j],y);
        out[n++]=join(a,join(b,y)); out[n++]=join(b,join(a,y));
    }
    if(len[y.m]>1){
        int k=n;
        n+=rotations(y,out+n,a,b);
        if(x.m!=y.m){
            U off=t.r-y.r;
            for(int j=k;j<n;j++)out[j]={t.m,off+out[j].r};
        }else for(int j=k;j<n;j++)out[j]=join(x,out[j]);
        out[n++]=join(a,join(b,x)); out[n++]=join(b,join(a,x));
    }
    return n;
}

// Memoize small subtrees. Above the cut, propagate an affine map to
// global indices. Fall back to ordinary ranking for equal subbags.
struct Record{T x,y;U r[8];};
vector<Record> memo[MAX];
void fill_cache(){
    for(U m=1;m<=full;m++) if(len[m]>=2 && len[m]<=6){
        memo[m].resize(cnt[m]);
        for(U i=0;i<cnt[m];i++){
            auto &line=memo[m][i];
            T out[24];
            int n=rotations({m,i},out,line.x,line.y);
            for(int j=0;j<n;j++)line.r[j]=out[j].r;
        }
    }
}
void scatter(T t,U *&out,T &x,T &y,U off,U step){
    if(len[t.m]<=6){
        auto &line=memo[t.m][t.r];
        x=line.x;y=line.y;
        for(U j=0;j<2*len[t.m]-4;j++) *out++=off+step*line.r[j];
        return;
    }
    unpack(t,x,y);
    if(x.m==y.m){
        T v[24];
        int n=rotations(t,v,x,y);
        for(int j=0;j<n;j++)*out++=off+step*v[j].r;
        return;
    }
    T a,b;
    if(len[x.m]>1){
        U stride=cnt[y.m];
        scatter(x,out,a,b,off+step*(t.r-stride*x.r),step*stride);
        *out++=off+step*join(a,join(b,y)).r;
        *out++=off+step*join(b,join(a,y)).r;
    }
    if(len[y.m]>1){
        scatter(y,out,a,b,off+step*(t.r-y.r),step);
        *out++=off+step*join(a,join(b,x)).r;
        *out++=off+step*join(b,join(a,x)).r;
    }
}
using B=unsigned char;
B get(B *p){return __atomic_load_n(p,__ATOMIC_RELAXED);}
void put(B *p,B z){__atomic_store_n(p,z,__ATOMIC_RELAXED);}
int main(int argc,char**argv){
    string s=argv[1],leaves;
    for(char c:s)if(c>='a'&&c<='z')leaves+=c;
    init(leaves);
    fill_cache();
    int pos=0;
    T root=readtree(s,pos); assert(pos==int(s.size()) && root.m==full);
    U N=cnt[full];
    printf("%s N %u rank %u\n",s.c_str(),N,root.r);
    auto d=new B[N](); d[root.r]=1;
    double t=omp_get_wtime();
    U rem=N,last=0;
    int h=0;
    for(int level=1;rem;level++){
        U count=0,far=0;
        #pragma omp parallel for schedule(dynamic,65536) reduction(+:count) reduction(max:far)
        for(L i=0;i<N;i++)if(get(d+i)==level){
            ++count;far=max(far,U(i));
            T x,y; U out[24],*end=out;
            scatter({full,U(i)},end,x,y,0,1);
            for(U *j=out;j!=end;j++){
                B *p=d+*j;
                if(!get(p))put(p,level+1);
            }
        }
        assert(count && count<=rem);
        rem-=count;last=far;h=level;
        printf("d %2d %10u remain %10u time %.2f last %s\n",level-1,count,rem,omp_get_wtime()-t,printtree({full,last}).c_str());fflush(stdout);
    }
    for(int level=h;level;level--){
        printf("%d %s\n",level-1,printtree({full,last}).c_str());
        if(level>1){
            T x,y,out[24];int n=rotations({full,last},out,x,y);
            int j=0;while(j<n && d[out[j].r]!=level-1)j++;
            assert(j<n);last=out[j].r;
        }
    }
    if(argc==3){
        FILE *f=fopen(argv[2],"wb");assert(f&&fwrite(d,1,N,f)==N);assert(!fclose(f));
    }
}
