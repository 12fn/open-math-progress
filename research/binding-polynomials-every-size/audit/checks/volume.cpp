// Exact regular subdivision for the repeated polytopes of the reduced system.
// No root counts, permutation enumeration or input from source/.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <vector>
using namespace std;
using Z=long long;
template<int N> struct Run {
    static constexpr int K=N-1, D=2*K;
    using Point=array<Z,D>;
    using Row=array<Z,D+1>; // normal equations with rhs
    struct Triple { int a,b,c; Row r,s; };
    vector<Row> pts[K];
    vector<Triple> tris[K];
    const Triple* which[K];
    Z tested=0, full=0;
    map<Z,Z> hist;

    set<Point> support(int a,int b){
        set<Point> S;
        Point sum{};
        for(int I=0;I<(1<<N);I++) if(__builtin_popcount(I)==a)
            for(int J=0;J<8;J++) if(__builtin_popcount(J)==b){
                Point x{};
                for(int i=0;i<K;i++)for(int j=0;j<2;j++){
                    auto elem=[&](int s,int t){return ((I>>s)&1)*((J>>t)&1);};
                    int k=2*i+j;
                    x[k]=elem(i,j)-elem(i,2)-elem(K,j)+elem(K,2);
                    sum[k]+=x[k];
                }
                assert(x!=Point{} && S.insert(x).second);
            }
        // The target at 0 is already in the convex hull.
        assert(sum==Point{});
        return S;
    }
    static Row diff(Row a,const Row& b){
        for(int i=0;i<=D;i++)a[i]-=b[i];
        return a;
    }
    explicit Run(unsigned seed){
        mt19937 rng(seed);
        cout<<"n "<<N<<" seed "<<seed<<" nonconstant points";
        for(int k=0;k<K;k++){
            auto S=support(k+1,1);
            assert(S==support(N-k-1,2));
            auto& f=pts[k];
            for(auto x:S){
                Row a{};copy(x.begin(),x.end(),a.begin());
                a[D]=rng()%10000000;f.push_back(a);
            }
            int m=f.size(); cout<<" "<<m;
            for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int l=j+1;l<m;l++)
                tris[k].push_back({i,j,l,diff(f[j],f[i]),diff(f[l],f[i])});
        }
        cout<<endl;
        enumerate(0);
        Z volume=0,cells=0;
        cout<<"tuples "<<tested<<" independent "<<full<<" histogram (det,count)";
        for(auto [d,c]:hist){cout<<" ("<<d<<","<<c<<")";volume+=d*c;cells+=c;}
        cout<<" cells "<<cells<<" mixed volume "<<volume<<endl;
    }
    void enumerate(int k){
        if(k==K){cell();return;}
        for(const auto& t:tris[k]){which[k]=&t;enumerate(k+1);}
    }
    void cell(){
        ++tested;
        Row M[D];
        for(int k=0;k<K;k++){M[2*k]=which[k]->r;M[2*k+1]=which[k]->s;}
        // Fraction-free forward elimination, then solve for |det| * normal.
        Z den=1;
        for(int k=0;k<D-1;k++){
            int r=k;while(r<D && M[r][k]==0)r++;
            if(r==D)return;
            if(r!=k)swap(M[r],M[k]);
            Z pivot=M[k][k];
            for(int i=k+1;i<D;i++)for(int j=k+1;j<=D;j++){
                Z t=pivot*M[i][j]-M[i][k]*M[k][j];
                assert(t%den==0);
                M[i][j]=t/den;
            }
            den=pivot;
        }
        Z det=abs(M[D-1][D-1]); if(det==0)return;
        ++full;
        Point x;
        for(int i=D-1;i>=0;i--){
            Z y=det*M[i][D];for(int j=i+1;j<D;j++)y-=M[i][j]*x[j];
            assert(y%M[i][i]==0);
            x[i]=y/M[i][i];
        }
        auto h=[&](const Row& v){
            Z r=det*v[D];
            for(int i=0;i<D;i++)r-=v[i]*x[i];
            return r;
        };
        bool extra=false;
        for(int k=0;k<K;k++){
            const auto& f=pts[k]; const auto& t=*which[k];
            Z y=h(f[t.a]); assert(y==h(f[t.b]) && y==h(f[t.c]));
            for(int j=0;j<int(f.size());j++)if(j!=t.a && j!=t.b && j!=t.c){
                Z z=h(f[j]);
                if(z<y)return;
                if(z==y)extra=true;
            }
        }
        assert(!extra); // no feasible basis has an unselected tie
        hist[det]++;
    }
};
int main(){
    for(unsigned seed:{17813u,47071u}){Run<3> a(seed); Run<4> b(seed);}
}
