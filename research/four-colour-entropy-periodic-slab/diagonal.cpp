// Find an approximate invariant vector of the diagonal row transfer.
// All checks, including correct indexing, are separate.
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <iomanip>
#include <cmath>
#include <cassert>
#include <omp.h>
using namespace std;
using Letter=array<int,4>;
using Vec=vector<double>;
int N[24][11],A[24][24],G[24][24],I[24],H[6],J[24][24],pw[7]={1};
struct Set{ int n=0,elt[11]; } good[24][24];
void setup(){
    vector<Letter> vs; Letter p{0,1,2,3};
    int h=0;
    do{
        if(p[3]==3)H[h++]=vs.size();
        vs.push_back(p);
    }while(next_permutation(p.begin(),p.end()));
    for(int a=0;a<24;a++){
        int n=0;
        for(int b=0;b<24;b++){
            A[a][b]=1;
            for(int i=0;i<4;i++){
                p[i]=vs[a][vs[b][i]];
                if(i<3 && vs[a][i]==vs[b][i])A[a][b]=0;
            }
            if(A[a][b])N[a][n++]=b;
            G[a][b]=lower_bound(vs.begin(),vs.end(),p)-vs.begin();
            if(!G[a][b])I[a]=b;
        }
    }
    for(int a=0;a<24;a++)for(int b=0;b<24;b++){
        J[a][b]=G[G[a][b]][I[a]];
        auto &r=good[a][b];
        for(int j=0;j<11;j++)if(A[N[a][j]][b])r.elt[r.n++]=j;
    }
    for(int i=1;i<7;i++)pw[i]=24*pw[i-1];
}
int at(int i,int rev,int k,int w){return (i+rev*k+w)%w;}
struct Diag {
    const int w,n,B;
    vector<int> orbit,rep;
    struct Pick{ int id,pos,y; };
    vector<pair<int,vector<Pick>>> list;
    Diag(int m):w(m),n(pw[w-1]),B(n/24),orbit(n,-1){
        // Canonical first entry = identity; remaining entries sorted
        // as a base-24 number. Include layer, shift and mirror symmetries.
        for(int i=0;i<n;i++)if(orbit[i]<0){
            int u[7]={},z=i;
            for(int k=w-1;k>0;k--){u[k]=z%24;z/=24;}
            for(int s=0;s<w;s++)for(int h:H)for(int dir:{-1,1}){
                int code=0;
                for(int k=1;k<w;k++)code=code*24+J[h][G[I[u[s]]][u[at(s,dir,k,w)]]];
                orbit[code]=rep.size();
            }
            rep.push_back(i);
        }
        cerr<<rep.size()<<" orbits\n";
        // To evaluate the representative y with y0=identity, group
        // x0 by conjugacy, conjugating y the same way.
        for(int s:N[0]){
            int best=s,which=0;
            for(int h:H)if(J[h][s]<best){best=J[h][s];which=h;}
            auto it=find_if(list.begin(),list.end(),[&](auto &p){return p.first==best;});
            if(it==list.end()){list.push_back({best,{}});it=list.end()-1;}
            for(int j=0;j<(int)rep.size();j++){
                int y=rep[j]%24;
                if(!A[s][y])continue;
                int z=rep[j]/24,pos=0;
                for(int k=0;k<w-2;k++){pos+=pw[k]*J[which][z%24];z/=24;}
                it->second.push_back({j,pos,J[which][y]});
            }
        }
    }
    void run(int steps){
        Vec v(rep.size(),1.),x(11*B),u(11*B);
        for(int iter=1;iter<=steps;iter++){
            double t=omp_get_wtime();
            Vec a(v.size());
            for(auto &[s,picks]:list){
                // x_1 adjacent to y_0. Normalize by x_0=s for look-up.
                #pragma omp parallel for
                for(int j=0;j<11*B/24;j++){
                    int z=j,p=0;
                    for(int i=0;i<w-3;i++){p+=G[I[s]][z%24]*pw[i];z/=24;}
                    p+=pw[w-3]*G[I[s]][N[0][z]];
                    for(int k=0;k<24;k++)x[j*24+k]=v[orbit[p*24+G[I[s]][k]]];
                }
                for(int i=1;i<w-1;i++){
                    int P=pw[i-1],S=B/(P*24);
                    #pragma omp parallel for collapse(2)
                    for(int j=0;j<P;j++)for(int y=0;y<24;y++){
                        auto &r=good[i==1?0:j%24][y];
                        for(int k=0;k<11;k++){
                            int b=N[y][k];
                            auto dst=&u[((j*24+y)*11+k)*S];
                            auto src=&x[(j*11*24+b)*S];
                            if(S==1){
                                double sum=0;
                                for(int q=0;q<r.n;q++)sum+=src[r.elt[q]*24];
                                *dst=sum;
                            }else{
                                fill_n(dst,S,0.);
                                for(int q=0;q<r.n;q++){
                                    auto ptr=src+r.elt[q]*24*S;
                                    for(int l=0;l<S;l++)dst[l]+=ptr[l];
                                }
                            }
                        }
                    }
                    u.swap(x);
                }
                for(auto [id,p,y]:picks){
                    auto &r=good[p%24][y]; double sum=0;
                    for(int j=0;j<r.n;j++)sum+=x[p*11+r.elt[j]];
                    a[id]+=sum;
                }
            }
            double lo=1e50,hi=0,mx=*max_element(a.begin(),a.end());
            for(int i=0;i<(int)a.size();i++){
                lo=min(lo,a[i]/v[i]);hi=max(hi,a[i]/v[i]);
                a[i]/=mx;
            }
            cerr<<iter<<" "<<setprecision(14)<<lo<<" "<<hi<<" root "<<pow(hi,1./(3*w))<<" min "<<*min_element(a.begin(),a.end())<<" dt "<<setprecision(4)<<omp_get_wtime()-t<<"\n";
            v.swap(a);
            if(hi-lo<hi*1e-10)break;
        }
        ofstream f;
        for(int i=0;i<(int)v.size();i++){
            if(i%300000==0){
                if(f.is_open())f.close();
                f.open("cert/D"+to_string(w)+"."+to_string(i/300000));
                assert(f);
            }
            f<<llround(v[i]*1.e11)<<'\n';
        }
    }
};
int main(int argc,char**argv){
    assert(argc==3);int w=atoi(argv[1]);assert(w>=3&&w<=7);
    setup();Diag(w).run(atoi(argv[2]));
}
