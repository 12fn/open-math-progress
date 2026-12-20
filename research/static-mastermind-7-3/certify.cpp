#include <functional>
// Write a preorder refutation. Uses all four black counts and all three
// colour counts, represented by digits in base 8. See proof.md for the format.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct Move { unsigned code; int image[81]; };
vector<Move> moves;
unsigned table[81][3], key[8][2187], stamp[1<<21], who[1<<21], step;
int cols[7];
vector<uint32_t> proof;
void setup(){
    array<int,4> r{0,1,2,3};
    do {
        array<int,3> f{0,1,2};
        do {
            Move m{};
            for (int j=2;j>=0;--j) m.code=m.code*4+f[j];
            for (int j=3;j>=0;--j) m.code=m.code*4+r[j];
            for (int x=0;x<81;++x){
                int t=x, a[4];
                for(int& v:a){ v=t%3; t/=3; }
                for(int j=3;j>=0;--j)t=t*3+f[a[r[j]]];
                m.image[x]=t;
            }
            moves.push_back(m);
        } while(next_permutation(f.begin(),f.end()));
    } while(next_permutation(r.begin(),r.end()));
    for(int x=0;x<81;++x)for(int a=0;a<3;++a){
        int t=x;
        table[x][a]=1u<<(12+3*a);
        for(int j=0;j<4;++j,t/=3)if(t%3==a)table[x][a]|=1u<<(3*j);
    }
}
// First equal key for two assignments, encoded from the last position.
// Each octal digit is 0 (equal), or 1..6 for different colours.
unsigned collision(int d,int size){
    if(++step==0){fill_n(stamp,1<<21,0);++step;}
    int x=cols[d-1];
    for(int i=0;i<size;++i)for(int a=0;a<3;++a){
        unsigned v=key[d-1][i]+table[x][a], u=3*i+a;
        if(stamp[v]==step){
            unsigned w=0, z=who[v];
            for(int k=0;k<d;++k,z/=3,u/=3){
                int left=z%3, right=u%3;
                if(left!=right) w|=(1+2*left+right-(right>left))<<(3*k);
            }
            if(w%8==0)abort();
            return w;
        }
        key[d][u]=v;
        stamp[v]=step; who[v]=u;
    }
    return 0;
}
unsigned improve(int d){
    for(const Move& m:moves){
        int b[4];
        for(int i=0;i<d;++i)b[i]=m.image[cols[i]];
        sort(b,b+d,greater<int>());
        if(lexicographical_compare(cols,cols+d,b,b+d))return 8+16*m.code;
    }
    return 0;
}
void visit(int d,int size,int choices){
    size_t pos=proof.size();
    proof.push_back(0);
    if(d>0){
        if(unsigned w=collision(d,size/3)){proof[pos]=w;return;}
        if(d<=4)if(unsigned w=improve(d)){proof[pos]=w;return;}
        if(d==7){
            for(int x:cols)fprintf(stderr,"%d ",x);
            fprintf(stderr,"survives\n"); exit(1);
        }
    }
    for(int c=choices-1;c>=0;--c){
        cols[d]=c;
        visit(d+1,size*3,c);
    }
    if(proof.size()-pos>=(1u<<28))abort();
    proof[pos]=(proof.size()-pos)*16;
}
int main(){
    setup(); visit(0,1,81);
    for(uint32_t w:proof)for(int k=0;k<4;k++)if(putchar((w>>(8*k))&255)==EOF)return 2;
    return fflush(stdout)!=0;
}
