// cores list.txt k : order-1 systems from stdin rows, dropping the vertex with k-th smallest deletion
#include "sys.hpp"
int main(int c,char**v){int k=atoi(v[2]);for(auto&x:load(v[1])){int d[13];score(x,d);vector<int>o(x.n);iota(o.begin(),o.end(),0);stable_sort(o.begin(),o.end(),[&](int a,int b){return d[a]<d[b];});Sys y=drop(x,o[k]);cout<<str(unkey(canon(y),y.n))<<"\n";}}
