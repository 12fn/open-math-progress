// Make candidate test functions for cyclic rows. No floating point.
// This code is not needed or trusted by check_entropy.py.
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <string>
#include <fstream>
using namespace std;
using U = uint64_t;
using V = __uint128_t;

// Three limbs, low to high.
struct Wide {
    U a,b,c;
    Wide operator+(Wide y) const {
        V p=V(a)+y.a, q=V(b)+y.b+(p>>64);
        return {U(p),U(q),c+y.c+U(q>>64)};
    }
    V scaled(int n) const { // 1 <= n <= 73
        if(n>=64) return (V(b)|(V(c)<<64))>>(n-64);
        return V(a>>n)|(V(b)<<(64-n))|(V(c)<<(128-n));
    }
};
Wide product(V x,U y) {
    V p=V(U(x))*y, q=(x>>64)*y+(p>>64);
    return {U(p),U(q),U(q>>64)};
}

// Trace of a product, incoming state = preceding east bit, outgoing = east bit.
U weight(int s,int w){
    U a=1,b=0,c=0,d=1;
    for(int j=0;j<w;j++,s>>=1){
        if(s&1) { b+=2*a; d+=2*c; }
        else { a+=b; b=0; c+=d; d=0; }
    }
    return a+d;
}
string decimal(V x) {
    string s;
    do { s+=char('0'+int(x%10)); x/=10; } while(x);
    reverse(s.begin(),s.end());
    return s;
}

int main(int argc,char** argv){
    if (argc!=2) return 1;
    int w=stoi(argv[1]);
    if (w<8 || w>24) return 1;
    int size=1<<w;
    vector<int> id(size,-1),rep;
    vector<U> g;
    for(int i=0;i<size;i++) if(id[i]<0) {
        int k=rep.size();
        rep.push_back(i);
        g.push_back(weight(i,w));
        int r=0;
        for(int j=0;j<w;j++) r=2*r+((i>>j)&1);
        for(int t:{i,r})
            for(int j=0;j<w;j++,t=(t>>1)|((t&1)<<(w-1))) id[t]=k;
    }
    int m=rep.size();
    fprintf(stderr,"%d orbits\n",m);
    vector<V> v(m,V(1)<<118);
    vector<Wide> x(size),a(m);
    for(int iter=0;iter<37;iter++) {
        for(int k=0;k<m;k++) a[k]=product(v[k],g[k]);
        for(int i=0;i<size;i++) x[i]=a[id[i]];
        for(int d=1;d<size;d*=2) {
            for(int i=0;i<size;i+=2*d)
                for(int j=i;j<i+d;j++){
                    Wide p=x[j],q=x[j+d],r=p+p+q;
                    x[j]=r+p+q;
                    x[j+d]=r;
                }
        }
        if(!x[0].c) return 2;
        int shift=192-__builtin_clzll(x[0].c)-119;
        if (shift<=0 || shift>73){fprintf(stderr,"too big %d\n",shift); return 2;}
        for(int k=0;k<m;k++) v[k]=x[rep[k]].scaled(shift);
        if(iter%5==1) fprintf(stderr,"%d shift %d v0 %s\n",iter,shift,decimal(v[0]).c_str());
    }
    ofstream f;
    for(int k=0;k<m;k++) {
        if(k%100000==0){
            if(f.is_open()) f.close();
            f.open("cert/w"+to_string(w)+"-"+to_string(k/100000)+".txt");
            if(!f) return 3;
        }
        f<<decimal(v[k])<<'\n';
    }
}
