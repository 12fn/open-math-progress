// Second computation of the three weighted width-nine moments.
// Reuse the search program's permutation tables and orbit expansion.
#define main finder_main
#include "search.cpp"
#undef main
#include <cstdint>
using U=uint64_t;
using Z=__uint128_t;
string str(Z x){
    return x<10?to_string(int(x)):str(x/10)+to_string(int(x%10));
}
vector<U> load(int w){
    Finder f(w,false);
    ifstream in("cert/W"+to_string(w)+".0");
    vector<U> entries(f.reps.size());
    for(U &a:entries){in>>a;assert(in && a>0 && a<=1000000000);}
    vector<U> out;
    for(auto i:f.orbit)out.push_back(entries[i]);
    return out;
}
int wgt(int g){
    return group[g][3]==3?5:inv(g)==g?2:1;
}
int main(){
    setup();
    auto v5=load(5),v7=load(7);
    int B=power11[7];
    vector<uint32_t> v(B*11);
    #pragma omp parallel for
    for(int i=0;i<B*11;i++){
        U a=v7[i/power11[2]], b=v7[i%power11[6]], c=v5[(i/power11[2])%power11[4]];
        U e=(a*b/c)/100;
        assert(e>0 && e<=100000000);v[i]=e;
    }
    vector<unsigned char> prod[8];
    prod[0]={0};
    for(int i=1;i<=7;i++){
        prod[i].resize(power11[i]);
        for(int k=0;k<power11[i];k++)prod[i][k]=mul(prod[i-1][k/11],D[k%11]);
    }
    vector<U> A(24*B);
    for(int iter=0;iter<3;iter++){
        // Partition by g = (first output tile)^(-1) (last input tile).
        // Hold g fixed for the whole sweep, updating one digit at a time.
        #pragma omp parallel for
        for(int g=0;g<24;g++){
            auto x=A.data()+g*B;
            for(int r=0;r<B;r++){
                int z=mul(g,inv(prod[7][r]));
                U s=0;
                for(int e:D){
                    int b=digit[mul(inv(e),z)];
                    if(b>=0)s+=U(wgt(e))*v[b*B+r];
                }
                x[r]=s;
            }
            for(int i=0;i<7;i++){
                int S=power11[6-i];
                for(int p=0;p<power11[i];p++)for(int j=0;j<S;j++){
                    int t=mul(mul(inv(prod[i][p]),g),inv(prod[6-i][j]));
                    U tmp[11]={};
                    auto base=x+11*p*S+j;
                    for(int a=0;a<11;a++){
                        auto &m=mat[t][a];
                        for(int k=0;k<m.n;k++)tmp[a]+=base[S*m.d[k]];
                    }
                    for(int a=0;a<11;a++)base[S*a]=tmp[a];
                }
            }
        }
        Z num=0,den=0;
        #pragma omp parallel for reduction(+:num,den)
        for(int r=0;r<B;r++)for(int j=0;j<11;j++){
            U s=0,old=v[r*11+j];
            int z=mul(prod[7][r],D[j]);
            for(int e:D)s+=wgt(e)*A[mul(z,e)*B+r];
            num+=Z(s)*old;
            den+=old*old;
            assert(s/54270000>0 && s/54270000<=100000000);
            v[r*11+j]=s/54270000;
        }
        cout<<str(num)<<" "<<str(den)<<endl;
    }
}
