#include "sys.hpp"
int main(int c,char**v){for(auto&x:load(v[1])){int d[13];printf("%d :",score(x,d));for(int i=0;i<x.n;i++)printf(" %d",d[i]);puts("");}}
