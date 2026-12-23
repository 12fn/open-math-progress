#include "my.cpp"
int main(){ const char* B[]={"1.1","1.2","1.5","2","2.5","2.7","3","4","5","6","7.3","10"};
 for(auto c:B){ Q b=strtold(c,0); Q g=thr(b); Q g2=thr(b,37); printf("b=%s g=%s (mesh2 diff %.1e) ratio=%s\n",c,s(g),(double)(g-g2),s((b/(b+1)-g)*powl(b+1,b+3),12)); fflush(stdout);} }
