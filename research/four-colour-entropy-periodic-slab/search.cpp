// Heuristic vector finder. No part of the proof relies on this program.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <vector>
#include <omp.h>
using namespace std;
using V=vector<double>;
using Perm=array<int,4>;
vector<Perm> group;
vector<int> D,H;
int timesG[24][24], invG[24], digit[24], conjD[24][11], power11[10]={1};
int mul(int x,int y){return timesG[x][y];}
int inv(int x){return invG[x];}
struct Terms { int n=0, d[11]; void add(int a){d[n++]=a;} };
Terms mat[24][11];
void setup(){
    Perm p={0,1,2,3};
    do{
        if(p[3]==3)H.push_back(group.size());
        if(p[0]!=0 && p[1]!=1 && p[2]!=2)D.push_back(group.size());
        group.push_back(p);
    }while(next_permutation(p.begin(),p.end()));
    fill_n(digit,24,-1);
    for(int i=0;i<11;i++)digit[D[i]]=i;
    for(int a=0;a<24;a++)for(int b=0;b<24;b++){
        for(int i=0;i<4;i++)p[i]=group[a][group[b][i]];
        timesG[a][b]=find(group.begin(),group.end(),p)-group.begin();
        if(mul(a,b)==0)invG[b]=a;
    }
    for(int h:H)for(int i=0;i<11;i++)conjD[h][i]=digit[mul(mul(h,D[i]),inv(h))];
    for(int t=0;t<24;t++)for(int i=0;i<11;i++)for(int j=0;j<11;j++)
        if(digit[mul(mul(inv(D[i]),t),inv(D[j]))]>=0)mat[t][i].add(j);
    for(int i=1;i<=8;i++)power11[i]=11*power11[i-1];
}
double weights[24]={};
double scale=1.e11;
bool weighted=false;
struct Finder {
    const int w,N;
    const bool cyl;
    vector<unsigned char> prod;
    vector<int> orbit, reps, seams, mult;
    Finder(int width,bool c):w(width),N(power11[w-1]),cyl(c),prod(N),orbit(N,-1){
        for(int n=1;n<w;n++)for(int i=power11[n]-1;i>=0;i--)prod[i]=mul(prod[i/11],D[i%11]);
        for(int i=0;i<11;i++){
            int m=i; for(int h:H)m=min(m,conjD[h][i]);
            if(m==i){ seams.push_back(D[m]); mult.push_back(0); }
            mult[find(seams.begin(),seams.end(),D[m])-seams.begin()]++;
        }
        for(int k=0;k<N;k++){
            if(orbit[k]>=0 || (cyl && digit[inv(prod[k])]<0)) continue;
            int a[10], len=cyl?w:w-1,z=k;
            for(int j=w-2;j>=0;j--){ a[j]=z%11;z/=11; }
            if(cyl)a[w-1]=digit[inv(prod[k])];
            for(int h:H)for(int r=0;r<(cyl?w:1);r++){
                int x=0,y=0;
                for(int j=0;j<w-1;j++){
                    x=11*x+conjD[h][a[(r+j)%len]];
                    y=11*y+conjD[h][digit[inv(D[a[(r+len-1-j)%len]])]];
                }
                orbit[x]=orbit[y]=reps.size();
            }
            reps.push_back(k);
        }
        cerr<<"orbits "<<reps.size()<<"\n";
    }
    V expand(const V &v){
        V f(N);
        #pragma omp parallel for
        for(int i=0;i<N;i++)if(orbit[i]>=0)f[i]=v[orbit[i]];
        return f;
    }
    // On the moving path keep all 11-valued links except a two-step
    // gap with product g. In the free case g is stored explicitly.
    V path(const V &v){
        auto f=expand(v);
        int B=N/11;
        V x(B*24), y(B*24);
        #pragma omp parallel for
        for(int g=0;g<24;g++)for(int b=0;b<11;b++)if(digit[mul(g,inv(D[b]))]>=0)
            for(int j=0;j<B;j++) x[g*B+j]+=weights[mul(g,inv(D[b]))]*f[b*B+j];
        for(int i=0;i<w-2;i++){
            int P=power11[i], S=B/P/11;
            #pragma omp parallel for collapse(2)
            for(int p=0;p<P;p++)for(int t=0;t<24;t++)for(int a=0;a<11;a++){
                auto &m=mat[t][a];
                double* dst=&y[((p*11+a)*24+mul(inv(D[a]),t))*S];
                fill_n(dst,S,0.);
                for(int j=0;j<m.n;j++){
                    int b=m.d[j];
                    auto src=&x[((p*24+mul(t,inv(D[b])))*11+b)*S];
                    for(int k=0;k<S;k++)dst[k]+=src[k];
                }
            }
            x.swap(y);
        }
        V ans(v.size());
        #pragma omp parallel for
        for(size_t i=0;i<ans.size();i++){
            int r=reps[i];
            for(int e:D) ans[i]+=weights[e]*x[(r/11)*24+mul(D[r%11],e)];
        }
        return ans;
    }
    // On a cycle the product of the entire moving path is the
    // initial transverse link s, so the gap is implicit.
    V cycle(const V &v){
        V init(N),ans(v.size()),x(N);
        #pragma omp parallel for
        for(int i=0;i<N;i++){
            int d=digit[inv(prod[i])];
            if(d>=0)init[i]=v[orbit[d*(N/11)+i/11]];
        }
        for(int u=0;u<(int)seams.size();u++){
            int s=seams[u];
            x=init;
            for(int i=0;i<w-1;i++){
                int P=power11[i], S=N/P/11;
                #pragma omp parallel for collapse(2)
                for(int p=0;p<P;p++)for(int j=0;j<S;j++){
                    int L=i?prod[p]:0, R=i==w-2?0:prod[j];
                    // prod is padded with leading D[0]s to length w-1
                    int t=mul(mul(inv(unpad[i][L]),s),inv(unpad[w-2-i][R]));
                    auto b=&x[p*11*S+j];
                    double temp[11];
                    for(int a=0;a<11;a++){
                        auto &m=mat[t][a];
                        double sum=0;
                        for(int k=0;k<m.n;k++)sum+=b[m.d[k]*S];
                        temp[a]=sum;
                    }
                    for(int a=0;a<11;a++)b[a*S]=temp[a];
                }
            }
            // Average over the orbit; conjugating s only permutes the summands.
            for(int i=0;i<N;i++)if(orbit[i]>=0)ans[orbit[i]]+=mult[u]*x[i];
        }
        for(size_t j=0;j<ans.size();j++)ans[j]/=countOrbit[j];
        return ans;
    }
    int unpad[10][24]={};
    vector<int> countOrbit;
    void run(int steps){
        for(int i=1;i<w;i++)for(int a=0;a<24;a++){
            int b=a;
            for(int j=i;j<w-1;j++)b=mul(inv(D[0]),b);
            unpad[i][a]=b;
        }
        countOrbit.assign(reps.size(),0);
        for(int r:orbit)if(r>=0)countOrbit[r]++;
        V v(reps.size(),1.);
        for(int i=1;i<=abs(steps);i++){
            auto start=omp_get_wtime();
            auto a=cyl?cycle(v):path(v);
            double lo=1.e99,hi=0;
            for(size_t j=0;j<v.size();j++){
                lo=min(lo,a[j]/v[j]);hi=max(hi,a[j]/v[j]);
            }
            double mx=*max_element(a.begin(),a.end());
            for(auto &x:a)x/=mx;
            cerr<<setprecision(14)<<i<<" "<<lo<<" "<<hi<<" root "<<pow(hi,1./(3*w))<<" min "<<*min_element(a.begin(),a.end())<<" dt "<<setprecision(3)<<omp_get_wtime()-start<<"\n";
            v.swap(a);
            if(hi-lo<1.e-11*hi)break;
        }
        if(steps<0)return;
        ofstream out;
        for(size_t i=0;i<v.size();i++){
            if(i%250000==0){
                if(out.is_open())out.close();
                out.open(string("cert/")+(cyl?"C":weighted?"W":"F")+to_string(w)+"."+to_string(i/250000));
                assert(out);
            }
            out<<llround(v[i]*scale)<<'\n';
        }
    }
};
int main(int argc,char**argv){
    assert(argc==3 || argc==6);setup();
    weighted=argc==6;
    if(weighted)scale=1e9;
    for(int g:D){
        // fixed fourth letter, involution, or order four
        int k=group[g][3]==3?0:inv(g)==g?1:2;
        weights[g]=weighted?atof(argv[3+k]):1.;
    }
    int w=atoi(argv[1]+1);assert(2<=w && w<=8);
    Finder(w,argv[1][0]=='C').run(atoi(argv[2]));
    return 0;
}
