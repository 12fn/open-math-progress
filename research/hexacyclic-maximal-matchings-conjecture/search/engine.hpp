#pragma once
#include <algorithm>
#include <iostream>
#include <string>
using namespace std;

// Only for the short searches, at most 13 letters. The path matrices
// have row sums at most 6. All longer products use Python integers.
constexpr int N = 8;
struct M {
    long long a[N][N]{};

    M operator*(const M& b) const {
        M c;
        for(int i=0;i<N;i++)
            for(int j=0;j<N;j++)
                for(int k=0;k<N;k++) c.a[i][k] += a[i][j]*b.a[j][k];
        return c;
    }
    M operator-(const M& b) const {
        M c;
        for(int i=0;i<N;i++)
            for(int j=0;j<N;j++) c.a[i][j] = a[i][j]-b.a[i][j];
        return c;
    }
    long long lo() const {
        long long l=a[0][0];
        for(auto &r:a)
            for(auto v:r) l=min(l,v);
        return l;
    }
    long long tr() const {
        long long l=0;
        for(int i=0;i<N;i++) l+=a[i][i];
        return l;
    }
};

M A,B,C,P,I,D;
void init(){
    for(auto ptr:{&A,&B,&C,&P})
        for(auto &r:ptr->a)
            for(auto &v:r) cin>>v;
    for(int i=0;i<N;i++) I.a[i][i]=1;
    D=B*P;
}

const M& letter(char c){
    switch(c){
        case 'A': return A;
        case 'B': return B;
        case 'C': return C;
        case 'D': return D;
        default: throw "unknown letter";
    }
}

M mat(const string& w){
    M m=I;
    for(char c:w) m=m*letter(c);
    return m;
}

template<class F>
void scan(const string& alphabet, int k, F f, M x=I, string w=""){
    if(k==0) f(w,x);
    else for(char c:alphabet) scan(alphabet,k-1,f,x*letter(c),w+c);
}
