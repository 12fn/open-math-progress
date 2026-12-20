// Check the claimed rule L is a valid misere P-set using the real 0.76 moves on actual heap vectors,
// including huge multiplicities. L(0) must be false; L(x) => no option in L; !L(x), x!=0 => some option in L.
#include <bits/stdc++.h>
using namespace std; typedef array<long,13> B;
bool L(const B&x){
  long a=x[1]+x[4]+x[6]+x[9], b=x[3]+x[4]+x[8]+x[9], c=x[5], e=x[7], h=x[10], i=x[11], j=x[12];
  long d=e-j; int t1=(a+i)&1,t2=(b+c+h)&1,t3=(b+e+j)&1; int T=t1*4+t2*2+t3;
  if(b==0&&c==0&&h==0&&i==0&&(d>=0||(e==0&&j==1))) return T==4||T==5;
  if(b==0&&c==0&&h==0&&i==0) return T==0;
  if(b==0&&c==0&&h==0&&i>0) return (T==0&&(d<=-2||(e==0&&j==0&&i>=2)))||(T==5&&d>0&&e>=2);
  if(b==0&&h==0&&e==0&&j==0&&c>0&&i==1) return T==2;
  return T==0;
}
long bad=0,checked=0;
void check(B x){ checked++; bool lx=L(x); bool zero=true; for(int k=1;k<=12;k++) if(x[k]) zero=false;
  if(zero){ if(lx){bad++;} return; }
  bool found=false;
  for(int n=1;n<=12;n++){ if(!x[n])continue; x[n]--;
    for(int t=1;t<=2;t++){int rem=n-t; if(rem<0||(t==2&&rem==0))continue;
      for(int u=0;2*u<=rem;u++){int v=rem-u; if(u)x[u]++; if(v)x[v]++; bool lo=L(x); if(u)x[u]--; if(v)x[v]--;
        if(lx&&lo){ if(bad<10){printf("L->L violation:");for(int k=1;k<=12;k++)printf(" %ld",x[k]);printf(" (minus one H%d) move %d->%d+%d\n",n,n,u,v);} bad++; }
        if(lo) found=true; }}
    x[n]++; }
  if(!lx&&!found){ if(bad<10){printf("N without move to L:");for(int k=1;k<=12;k++)printf(" %ld",x[k]);printf("\n");} bad++; }
}
int main(){
  B x{}; // exhaustive 0..3 box
  for(long code=0;code<(1L<<24);code++){ for(int k=1;k<=12;k++) x[k]=(code>>(2*(k-1)))&3; check(x);} 
  printf("box 0..3^12: checked %ld bad %ld\n",checked,bad);
  mt19937_64 g(7); 
  for(long it=0;it<20000000;it++){ for(int k=1;k<=12;k++){ int mode=g()%4; x[k]= mode==0?0: mode==1? g()%3 : mode==2? g()%8 : g()%1000; } check(x);} 
  printf("after random: checked %ld bad %ld\n",checked,bad);
  // thin slice exhaustive: b=c=h=0 sizes: 1,2,6,7,11,12 with larger ranges
  long c0=checked; for(int a1=0;a1<4;a1++)for(int a2=0;a2<3;a2++)for(int a6=0;a6<3;a6++)for(int e=0;e<30;e++)for(int i=0;i<8;i++)for(int j=0;j<30;j++)for(int c=0;c<3;c++)for(int h=0;h<2;h++){B y{}; y[1]=a1;y[2]=a2;y[6]=a6;y[7]=e;y[11]=i;y[12]=j;y[5]=c;y[10]=h; check(y);} 
  printf("thin-slice: checked %ld bad %ld\n",checked-c0,bad);
}
