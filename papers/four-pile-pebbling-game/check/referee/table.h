// Second transcription of the formula table, written before opening ../rules.h.
// Templated: X supplies Num (linear forms or integers) and Bool (DFA or bool).
// le/lt/eq/ev plus &,|,! on Bool.  MUT selects a deliberate error (0 = none).
#pragma once
extern int MUT;
template<class N,class B> struct Tab {
  N k; 
  static B T(){return B::constant(true);} static B F(){return B::constant(false);}
  B is(N a,N b,N c,N d,N w,N x,N y,N z){return eq(a,w)&eq(b,x)&eq(c,y)&eq(d,z);}
  N n(long v){return N(v);}
  // q sorted decreasing, r in the same order
  B row(const int*q,N a,N b,N c,N d){
    int Q=q[0]*1000+q[1]*100+q[2]*10+q[3];
    B Ok=!ev(k), Ek=ev(k);
    switch(Q){
    case 0: return T();
    case 1000: return MUT==1? le(a,d): lt(a,d);
    case 1110: return le(a+b+c+n(MUT==2?3:4),d)|is(a,b,c,d,k-n(1),k-n(1),n(0),n(0))|is(a,b,c,d,k,k,n(1),n(1));
    case 1111: return le(a+b+c-d,k-n(MUT==3?2:3))|(eq(c,d)&le(a-b+c+d,k-n(3)));
    case 2110: return is(a,b,c,d,k-n(1),n(0),n(0),n(0));
    case 3111: case 4110: return is(a,b,c,d,n(0),n(0),n(0),n(0));
    case 5100: return MUT==4? F(): is(a,b,c,d,n(0),n(0),n(1),n(1));
    case 1100: {
      B H=eq(a,b)&(le(c,b)|(ev(d)&le(b+n(2),c)));
      B odd=(eq(d,a+b+n(1))&eq(c,d))
        |(le(a+b,d)&!eq(d,a+b+n(1))&le(a+n(2),b+c))
        |(lt(d,a+b)&H)
        |(lt(d,a+b)&lt(b,a)&le(a+n(2),c)&(eq(c,d)|(ev(c)&le(a,b+d))))
        |(lt(d,a+b)&lt(b,a)&le(c,a+n(1))&lt(a,d));
      B even=(lt(a,d)&(!ev(c)|le(a+b+n(3),d)|eq(c,d)))
        |(le(d,a)&H)
        |(le(d,a)&lt(b,a)&le(a+n(2),c)&(MUT==5?ev(c):!ev(c))&le(a,b+d));
      return (Ok&odd)|(Ek&even);}
    case 2000: return (le(a,c)&eq(a,b))
        |(le(a,c)&!ev(b+k)&le(c,a+d+n(1))&lt(c,b)&le(a+n(2),b))
        |(lt(c,a)&!eq(b,a+n(1))&(le(c+d,a)|le(b,a)|!ev(b+k)));
    case 2100: return lt(b+c+d,a)&(
         (le(a,k-n(2))&lt(b,d))
        |(Ok&eq(a,k-n(1))&le(c,b+d+n(1)))
        |(Ok&eq(a,k)&le(c,b+d+n(1))&lt(n(0),b)&lt(n(0),d))
        |(Ek&eq(a,k-n(1))&le(c+d,b))
        |(Ek&eq(a,k)&lt(n(0),d)&(MUT==6?le(c+d,b):lt(c+d,b))));
    case 3000: return le(a+c+n(2),b+d)|le(k+a,b+d)
        |(eq(c,k)&eq(d,n(0))&(Ok|lt(a,k)))
        |is(a,b,c,d,k-n(1),k,n(1),n(0))
        |(Ok&le(k-n(1),a)&le(a-k+n(1),d)&le(b+c+d,k)&le(b,c+d+a-k+n(1)));
    case 2200: { N u=a-b+c+d, v=a+b-c-d;
      return (lt(u,k)&lt(v,k)&lt(b,d)&eq(a,b))
        |(lt(u,k)&lt(v,k)&le(d,b)&(!eq(a+d,k-n(2))|le(c,b)))
        |(lt(u,k)&le(k,v)&eq(c,d))
        |(le(k,u)&eq(a,b)&le(a+b+c-d,k-n(3)))
        |(le(k,u)&eq(a,b)&le(d,n(1))&lt(d,b)&lt(b+d,c))
        |(le(k,u)&lt(b,a)&le(a-b+d,n(1))&le(a+n(2),c));}
    case 3100: return (le(b,a)&lt(b,d)&le(a+b+c-d,k-n(3)))
        |(le(b,n(1))&lt(b,a)&eq(c,k)&eq(d,a+b+n(1)))
        |is(a,b,c,d,n(2),n(0),k,n(1))|is(a,b,c,d,k-n(1),n(0),n(1),n(1))
        |(Ok&is(a,b,c,d,k,n(0),k,n(0)))
        |(le(a+n(2),b)&le(a+n(2),d)&le(b+c+d,k+a-n(1))&((Ok&le(c,a+b+d+n(2)))|(Ek&le(a+c+d+n(3),b))))
        |(MUT==7?F():(eq(k,n(5))&is(a,b,c,d,n(2),n(2),n(5),n(5))));
    case 4000: return (eq(a,k)&le(n(3),b)&eq(c,n(0))&eq(d,n(0)))
        |(Ok&is(a,b,c,d,k,k,n(1),n(1)))
        |(Ok&le(a+n(2),d)&le(b+c+d,k+a+n(1))&le(b,a+c+d+n(2)))
        |(MUT==8?F():(Ok&eq(b,a+n(2))&eq(c,a+n(2))&eq(d,a+n(2))));
    case 3110: return (le(n(2),a)&lt(a,k)&eq(b,n(0))&eq(c,n(0))&eq(d,n(0)))
        |(Ok&((MUT==9?F():is(a,b,c,d,k-n(1),k,k,n(0)))|is(a,b,c,d,k,n(0),n(0),n(1))))
        |(eq(k,n(5))&is(a,b,c,d,n(5),n(1),n(1),n(1)));
    case 5000: return (eq(c,n(0))&eq(d,n(0))&(eq(a,b)|le(a+n(MUT==10?3:4),b)|(eq(b,n(0))&lt(a,k))))
        |is(a,b,c,d,n(2),n(1),n(1),n(0))|is(a,b,c,d,n(3),n(1),n(1),n(1))
        |(Ok&(is(a,b,c,d,k,n(1),n(0),n(0))|is(a,b,c,d,k,n(1),n(1),n(1))));
    }
    return MUT==11&&Q==6000? is(a,b,c,d,k,k,k,n(1)) : F();
  }
  // total parity opposite to k:  (k+1)*s + R + k odd
  B par(const int*q,N a,N b,N c,N d){
    int s=q[0]+q[1]+q[2]+q[3]; N R=a+b+c+d;
    B oddk=ev(R), evk=!ev(R+n(s));
    return (!ev(k)&oddk)|(ev(k)&evk);
  }
  B paired(const int*q,N a,N b,N c,N d){
    if(q[0]!=q[1]||q[2]!=q[3]) return F(); return eq(a,b)&eq(c,d);
  }
  B S(const int*q,N a,N b,N c,N d){return par(q,a,b,c,d)&((MUT==12?F():paired(q,a,b,c,d))|row(q,a,b,c,d));}
};
