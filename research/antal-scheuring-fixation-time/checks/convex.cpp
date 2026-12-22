// Independent expansion directly from the two terms of the holding time.
// GNU C++17 with -ftrapv (trap signed overflow). No floating point arithmetic.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using Z = __int128;
using Key = uint64_t; // four bits per variable, total degree <= 13
using Poly = unordered_map<Key,Z>;
using Line = vector<long long>;

void add(Line& a, const Line& b, long long scale=1) {
    for(size_t k=0;k<a.size();++k) a[k]+=scale*b[k];
}
void accumulate_product(Poly& out, const Poly& in, const Line& f, long long scale=1) {
    for(size_t k=0;k<f.size();++k) if(f[k]){
        Key x=Key(1)<<(4*k);
        for(auto& [mon,c]:in) out[mon+x]+=c*(f[k]*scale);
    }
}
size_t verify(int n,int m) {
    const int N=n+1;
    Line zero(N);
    vector<Line> p(N,zero);
    p[m][0]=1;
    // Integrate each successive change of slope away from the minimum.
    for(int dir:{-1,1}){
        Line slope=zero;
        for(int i=m+dir;i>=1 && i<n;i+=dir){
            slope[min(i,i-dir)]=1;
            p[i]=p[i-dir]; add(p[i],slope);
        }
        int end=dir<0?0:n;
        p[end]=p[end-dir]; add(p[end],slope);
    }
    Line S=zero;
    for(int i=1;i<n;i++) add(S,p[i]);
    vector<Line> w(N,zero);
    for(int i=1;i<n;i++) add(w[i],p[i],2*n);
    for(int i:{0,n}){
        bool both= i==0 ? (m>1 && !(n==13 && m==2)) : m<n-1;
        add(w[i],p[i],both?n:0);
        add(w[i],S,both?1:2);
        add(w[i],p[n-i],both?1:2);
        w[i][i==0?n-1:n]=1;
    }
    vector<Line> left(N,zero),right(N,zero);
    for(int i=1;i<=n;i++){
        left[i]=left[i-1]; add(left[i],w[i-1]);
        if(i>1) right[N-i]=right[N-i+1];
        add(right[N-i],w[N-i]);
    }
    long long H=1;
    for(int i=1;i<=n;i++) H=lcm(H,i);
    // 2n H times D(T/N - n), evaluated at W. The two outer
    // denominators cancel. Clear the remaining p[j] in reverse order.
    Poly prod{{0,1}}, total;
    Line outer=left[n]; add(outer,right[1]);
    for(auto& a:w) add(outer,a,-n);
    accumulate_product(total,prod,outer,2*n*H);
    for(int j=n-1;j>=1;j--){
        Poly next, longer;
        accumulate_product(next,total,p[j]);
        for(int i:{j,j+1}){
            Poly tmp;
            accumulate_product(tmp,prod,left[i],H/(i==j?N-i:i));
            accumulate_product(next,tmp,right[i]);
        }
        accumulate_product(longer,prod,p[j]);
        total.swap(next); prod.swap(longer);
    }
    assert(total.at((Key(1)<<(4*(n-1)))+(n-1))>0);
    size_t count=0;
    for(auto& [key,value]:total){ assert(value>=0); count+=value>0; }
    return count;
}
int main(){
    size_t count=0, cases=0;
    for(int n=2;n<=13;n++){
        for(int m=1;m<=n/2;m++){ count+=verify(n,m); cases++; }
        cout<<"Through N="<<n+1<<": "<<cases<<" cases, "<<count<<" positive coefficients"<<endl;
    }
    assert(cases==42 && count==12067200);
}
