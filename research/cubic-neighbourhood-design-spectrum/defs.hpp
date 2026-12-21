#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=uint32_t;
constexpr U bit(int i){return U(1)<<i;}
constexpr U all=bit(28)-1;
using Graph=array<U,28>;
#define each(i,m) for (U rem##i=(m), i; rem##i && ((i=countr_zero(rem##i)),true);rem##i&=rem##i-1)
U adj(const Graph& g,U s){U a=0; each(i,s)a|=g[i];return a;}
Graph H(const Graph& g){
 Graph h;for(int i=0;i<28;i++)h[i]=all^(g[i]|adj(g,g[i]));return h;
}
void show(const Graph& g,FILE* f=stdout){for(U x:g)fprintf(f,"%u ",x);fprintf(f,"\n");}
