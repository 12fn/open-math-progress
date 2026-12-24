// Second program for Theorem C, written separately from rounds_exact.py: plain game tree, no memory, no sorting, integers only.
// Three win/lose arms, exactly one bad (arm i is bad with weight q[i]). A good arm wins with chance A/D, a bad one with B/D.
// Four rounds of two arms, results seen after each round, goal: at least 3 wins. start(S): best value if the first round plays the set S. No arguments.
#undef NDEBUG
#include <cassert>
#include <cstdio>
typedef __int128 Z; using namespace std;
const int m=3,r=2,R=4,k=3; long A,B,D,q[3]; long nodes=0;
// w[i] = weight of "arm i is bad" times the probability of what was seen, scaled by D per play
Z tree(const Z*w,int round,int wins);
Z play(const Z*w,int round,int wins,int S){ Z v=0; for(int res=S;;res=(res-1)&S){ Z y[3]; for(int i=0;i<m;i++){ y[i]=w[i]; for(int j=0;j<m;j++)if(S>>j&1){ long p=j==i?B:A; y[i]*=(res>>j&1)?p:D-p; } }
    v+=tree(y,round+1,wins+__builtin_popcount(res)); if(!res)break; } return v; }
Z tree(const Z*w,int round,int wins){ nodes++; if(round==R){ Z t=0; if(wins>=k)for(int i=0;i<m;i++)t+=w[i]; return t; }
  Z best=-1; for(int S=0;S<1<<m;S++)if(__builtin_popcount(S)==r){ Z v=play(w,round,wins,S); if(v>best)best=v; } return best; }
Z start(int S){ Z w[3]; for(int i=0;i<m;i++)w[i]=q[i]; return play(w,0,0,S); }
Z total(){ Z t=q[0]+q[1]+q[2]; for(int i=0;i<r*R;i++)t*=D; return t; }
int main(int c,char**){ if(c!=1){ fputs("usage: rounds_tree (no arguments)\n",stderr); return 64; }
  struct { long A,B,D,q[3],den,s12,s13,s23; } ex[2]={{5,2,6,{1,3,4},1119744,1114026,1114033,1113014},{6,2,7,{1,3,5},51883209,51716544,51717184,51679744}};
  int done=0; for(auto&e:ex){ A=e.A;B=e.B;D=e.D; for(int i=0;i<m;i++)q[i]=e.q[i]; Z t=total();
    assert(start(3)*e.den==(Z)e.s12*t); assert(start(5)*e.den==(Z)e.s13*t); assert(start(6)*e.den==(Z)e.s23*t); assert(e.s13>e.s12&&e.s12>e.s23); done++;
    printf("good %ld/%ld, bad %ld/%ld, bad with weights %ld, %ld, %ld: start {1,2} %ld, {1,3} %ld, {2,3} %ld, all over %ld\n",A,D,B,D,q[0],q[1],q[2],e.s12,e.s13,e.s23,e.den); }
  assert(done==2); assert(nodes==2L*3*4*(1+12+144+1728)); printf("%ld positions of the game tree\npass\n",nodes); }
