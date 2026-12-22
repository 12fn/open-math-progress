// Independent Laurent elimination. All exponents refer to w, no t or paired equations.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <vector>
using namespace std;
#ifdef PAPER
constexpr int p=1000000123;
#else
constexpr int p=1000000007;
#endif
int mul(int a,int b){return 1LL*a*b%p;}
int add(int a,int b){int t=a+b; return t>=p?t-p:t;}
int inv(int a){
    assert(0<a && a<p);
    int r=1;
    for(int b=p-2;b;b>>=1){if(b&1)r=mul(r,a);a=mul(a,a);}
    return r;
}
using V=vector<int>;
using Mat=vector<V>;
using Exp=array<int,4>;
Exp operator+(Exp x,const Exp& y){for(int i=0;i<4;i++)x[i]+=y[i]; return x;}
Exp neg(Exp x){for(int &a:x)a=-a; return x;}
struct Term{Exp e{};int a=1;};
Term operator*(Term x, Term y){return {x.e+y.e,mul(x.a,y.a)};}
Term over(int a,Term y){return {neg(y.e),mul(a,inv(y.a))};}
int prod(const V& v){int r=1;for(int a:v)r=mul(r,a);return r;}
void axpy(V& x,int a,const V& y,int end){
    for(int j=0;j<end;j++)x[j]=add(x[j],mul(a,y[j]));
}
struct Rows {
    int m,rank=0;
    Mat row;
    Rows(int width):m(width),row(m){}
    void insert(V x){
        for(int k=m-1;k>=0;k--)if(x[k]){
            if(!row[k].empty())axpy(x,p-x[k],row[k],k+1);
            else{
                int z=inv(x[k]);
                for(int j=0;j<=k;j++) x[j]=mul(x[j],z);
                x.resize(k+1);row[k]=move(x);rank++;return;
            }
        }
    }
};
void print(const V& a){for(int x:a)cout<<x<<' ';}
int solve(int n,V g,V h,V u,V v,V y,int depth){
    int d=2*(n-1);
    // Eliminate bottom and right margins using the opposite edge factors.
    Term w[3][3];
    for(int i=0;i<n-1;i++){
        Term r;
        for(int j=0;j<2;j++){
            w[i][j].e[2*i+j]=1;
            r=r*w[i][j];
        }
        w[i][2]=over(mul(u[i],inv(g[i])),r);
    }
    for(int j=0;j<3;j++){
        Term c;
        for(int i=0;i<n-1;i++)c=c*w[i][j];
        w[n-1][j]=over(mul(v[j],inv(h[j])),c);
    }
    vector<vector<Term>> f(d);
    set<Exp> gen;
    for(int k=0;k<d;k++) f[k].push_back({{},p-y[k]});
    for(int I=1;I<(1<<n)-1;I++)for(int J=1;J<7;J++){
        Term a;
        for(int i=0;i<n;i++)if((I>>i)&1){
            a.a=mul(a.a,g[i]);
            for(int j=0;j<3;j++)if((J>>j)&1)a=a*w[i][j];
        }
        for(int j=0;j<3;j++)if((J>>j)&1)a.a=mul(a.a,h[j]);
        f[2*(__builtin_popcount(I)-1)+__builtin_popcount(J)-1].push_back(a);
        gen.insert(a.e);
    }
    vector<Exp> S(1);
    map<Exp,int> idx{{Exp{},0}};
    int inner=0;
    for(int i=1;i<=depth;i++){
        inner=S.size();
        for(int k=0;k<inner;k++)for(auto e:gen){
            Exp a=S[k]+e;
            if(idx.emplace(a,S.size()).second)S.push_back(a);
        }
    }
    int m=S.size(); Rows A(m);
    for(auto b:S)for(auto &eq:f){
        V r(m);
        bool fits=true;
        for(auto a:eq){
            auto it=idx.find(b+a.e);
            if(it==idx.end()){fits=false;break;}
            int j=it->second; r[j]=add(r[j],a.a);
        }
        if(fits)A.insert(move(r));
    }
    // Reduce low monomials. A spanning set B suffices if 1 is in B and
    // each product B*x_i and B/x_i reduces into B modulo these relations.
    V basis;
    for(int i=0;i<inner;i++) if(A.row[i].empty())basis.push_back(i);
    int D=basis.size();assert(D>0 && basis[0]==0);
    Mat normal(m);
    for(int i=0;i<m;i++){
        if(A.row[i].empty()){
            if(i<inner){
                normal[i]=V(D);
                normal[i][lower_bound(basis.begin(),basis.end(),i)-basis.begin()]=1;
            }
        }else{
            V r(D);
            for(int j=0;j<i;j++)if(A.row[i][j]){
                if(normal[j].empty()){r.clear();break;}
                axpy(r,p-A.row[i][j],normal[j],D);
            }
            normal[i]=move(r);
        }
    }
    vector<Mat> maps;
    for(int i=0;i<d;i++)for(int sign:{1,-1}){
        Exp e{};e[i]=sign;
        Mat T;
        for(int b:basis){
            auto& row=normal[idx.at(S[b]+e)];
            if(row.empty())return 0;
            T.push_back(row);
        }
        maps.push_back(move(T));
    }
    // Express 1,x_1,...,x_1^D and each coordinate and its inverse in B.
    // Solve for the last power and all coordinates in the power basis.
    int rhs=1+maps.size(); Mat aug(D,V(D+rhs));
    V vec(D);vec[0]=1;
    for(int i=0;i<=D;i++){
        V next(D);
        for(int j=0;j<D;j++){
            aug[j][i]=vec[j];
            axpy(next,vec[j],maps[0][j],D);
        }
        vec=move(next);
    }
    for(int a=0;a<rhs-1;a++)for(int j=0;j<D;j++)aug[j][D+1+a]=maps[a][0][j];
    for(int i=0;i<D;i++){
        int k=i;while(k<D && !aug[k][i])k++;
        assert(k<D);swap(aug[i],aug[k]);
        int z=inv(aug[i][i]);for(int& a:aug[i])a=mul(a,z);
        for(int j=0;j<D;j++)if(i!=j && aug[j][i])axpy(aug[j],p-aug[j][i],aug[i],D+rhs);
    }
    cout<<n<<' '<<depth<<' '<<m<<' '<<A.rank<<' '<<D<<' ';
    print(g);print(h);print(u);print(v);print(y);
    for(int k=D;k<D+rhs;k++)for(auto& r:aug)cout<<r[k]<<' ';
    cout<<endl;
    return D;
}
void all_orders(V g,V h,V u,V v,V y){
        int n=g.size();
        sort(u.begin(),u.end());sort(v.begin(),v.end());
        do{
            do{
                int D=0;
                for(int depth=n;depth<=n+2 && !D;depth++)D=solve(n,g,h,u,v,y,depth);
                assert(D);
            }while(next_permutation(v.begin(),v.end()));
        }while(next_permutation(u.begin(),u.end()));
}

int main(){
#ifdef PAPER
    // Transposed Ren, Martini and Torres section 5.1. Verify the split in verify.py.
    all_orders({11,13},{2,3,5},{428270811,138395928},
               {166134237,779247354,40632517},{71,73});
#else
    mt19937 rng(923415);
    auto randvec=[&](int n){V x(n);for(int& a:x)a=1+rng()%(p-1);return x;};
    for(int n:{2,3}){
        V g=randvec(n),h=randvec(3),u=randvec(n),v=randvec(2),y=randvec(2*(n-1));
        v.push_back(mul(mul(prod(h),prod(u)),inv(mul(prod(g),prod(v)))));
        all_orders(g,h,u,v,y);
    }
#endif
}
