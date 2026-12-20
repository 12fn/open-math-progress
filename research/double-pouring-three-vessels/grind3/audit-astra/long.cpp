// Alternative long-phase verifier. No submitted code or interval lists.
// Stream events per choice, use minimum rank words, keep exact intercepts
// in d*n=Y*2^(k-23)+b, intersect at the FIRST exponent in each phase.
#include <iostream>
#include <algorithm>
#include <bit>
#include <numeric>
#include <cassert>
#include <vector>
#include <cstdint>
using namespace std;
using I=int64_t;
using Z=__int128;
const I S=1<<23;
I fl(Z n,I d){return I(n/d)-(n%d<0);}
int ord(I x){return countr_zero(uint64_t(x));}
struct Range{
    I lo,hi;
    Z y; I b,d;
    auto operator<=>(const Range&)const=default;
};
struct Job{
    int e,Q,mu,A,B,C,h;
    I a,N,U,top;
    vector<Range> live,out;
    void init(){
        a=I(1)<<(e-2);N=a*4;U=I(1)<<(40+e+(mu-e+12)%4);
        top=(28*U+4)/5;
        live={{5*U,top,0,0,0}};
    }
    void take(I lo,I hi,Z y,I b,I d){
        if(d && A && (A==5446?1024:4)*y==Z(A)*U*d && b==N*B*d)return;
        for(auto &r:live){
            if(r.lo>hi)break;
            if(r.hi<lo)continue;
            if(d && r.d && r.y*d==y*r.d && r.b*d!=b*r.d)continue;
            Range v=d?Range{lo,hi,y,b,d}:r;
            v.lo=max(r.lo,lo);v.hi=min(r.hi,hi);
            out.push_back(v);
        }
    }
    I J,T,H,m,d,mask,wantedMin,wantedMax,one;
    int R,P,shift;
    I floorUnit(I x){return x>>shift;}
    void finish(I y,I err,I b){
        I den=abs(d);
        if(d<0)y=-y,b=-b;
        Z center=Z(y)<<shift;
        if(!err){
            // d*n = Y*2^(k-23)+b, with k increasing by fours
            // and n = 4*a*Q mod 20*a^2.
            I target=den*N*Q-b;
            if((center-target)%5)return;
            if(ord(target)<min(shift+ord(y),2*e-2+ord(den)))return;
            I odd=den>>ord(den);
            if(gcd(y,odd)!=gcd(b,odd))return;
            if(center<=5*Z(U)*den && center+b<(5*U+N)*Z(den))return;
            if(5*center>=28*Z(U)*den && 5*(center+b)>=28*Z(U)*den)return;
        }
        Z width=Z(err)<<shift;
        Z low=center-width+min(I(0),b),high=center+width+max(I(0),b);
        if(5*low>28*Z(den)*U||high<5*Z(den)*U)return;
        I lo=fl(low,den),hi=-fl(-high,den);
        take(lo,hi,center,b,err?0:den);
    }
    // Having reached the last P ranks, all remaining changes to b
    // are exact. On changing T the endpoints move by precisely delta(T*c).
    void late(I wt,I rem,I y,I err,I b,int prev,int copies){
        if(rem%wt)return;
        if(wt==J){if(!rem)finish(y,err,b);return;}
        I cap=J-wt;
        for(int g=min(P-1,prev);g>=0;g--){
            if(g<prev && g+copies>=prev)continue;
            I step=I(1)<<g,base=(m>>g)<<g;
            I diff=I(Z(10*a)*base-Z(2*C)*T);
            I minimum=b+cap*diff, maximum=minimum+cap*10*a*step;
            if(y+err-floorUnit(-max(I(0),maximum))<wantedMin||
               y-err+floorUnit(min(I(0),minimum))>wantedMax)break;
            // For a strict increase in rank, only the midpoint can be new.
            for(I x=base;x<=base+step;x+=step){
                if(g<prev && !(x&step))continue;
                late(wt*2,(rem-wt*x)&mask,y,err,b+wt*(diff+10*a*(x-base)),
                     g,g==prev?copies+1:1);
            }
        }
    }
    // Prefix ranks below R give two exact endpoints. Larger ranks
    // between there and k-P form ONE run, of arbitrary length, carrying
    // a symmetric interval and zero residue.
    void head(I wt,I rem,I y,I b,int prev,int copies){
        if(rem%wt)return;
        if(wt==J){if(!rem)finish(y,0,b);return;}
        I cap=J-wt;
        I low=y+floorUnit(min(I(0),b)),high=y-floorUnit(-max(I(0),b));
        if(rem){
            I z=rem&-rem;
            if(z<J){
                I mesh=z/wt;
                I reach=(J-z)*(-floorUnit(-10*a*(mesh+abs(d)/10+2)));
                if(high+(z-wt)*(10*a-2*C)*S+reach<wantedMin||
                   low-(z-wt)*2*C*S-reach>wantedMax)return;
            }
        }
        for(int r=prev;r<R;r++){
            if(r>prev && r<=prev+copies)continue;
            I mesh=(10*a*S)>>r;
            I prefix=(I(C)<<r)/(5*a);
            I del=mesh*prefix-2*C*S;
            // All further endpoints lie within the actual interval
            // at rank r. This test is independent of the error chosen
            // for the compressed middle.
            if(low+cap*del>wantedMax || high+cap*(del+mesh)<wantedMin)return;
            for(int i=0;i<2;i++){
                if(r>prev && ((prefix+i)%2==0))continue;
                head(2*wt,rem,y+wt*(del+i*mesh),b,r,r==prev?copies+1:1);
            }
        }
        if(high+cap*one<wantedMin || low-cap*one>wantedMax)return;
        for(I w=wt;w<=J && rem%w==0;w*=2)
            late(w,rem,y,(w-wt)*one,b,P,0);
    }
    void choice(int shortFlag){
        if(shortFlag)take(5*U,5*U+N*Q,Z(5)*U,N*Q,1);
        for(H=1;H<=2*a;H*=2)for(J=1;J<=16*a;J*=2){
            T=U/(H*J);
            shift=ord(T)-23;
            assert(shift>=4);
            // Enumerate m_2 by its distance from 2*T*c, including boundaries.
            I twice=2*C*(T/a),span=3*a/H;
            for(I m2=(twice-span+4)/5;m2*5<=twice+span;m2++){
                d=twice-5*m2;assert(d);
                if((m2*J)%2)continue;
                P=min(e+2,e-1+ord(d));mask=(1<<P)-1;
                R=min(23,ord(T)-P);
                I w=S*J*H*d;
                wantedMin=min(5*w,fl(28*w,5));
                wantedMax=max(5*w,-fl(-28*w,5));
                one=((10*a*S)>>R)-floorUnit(-10*a*(abs(d)/10+2));
                // Inverse bank gives all fractions in (0,1] with
                // denominator dividing max(1,H/2), for integral m'.
                I step=J/min(J,max(I(1),H/2));
                I width=m2%2?0:J;
                for(I jr=-width;jr<=width;jr+=step){
                    if(!jr && width)continue;
                    m=m2/2-(jr>0);
                    I rem=(J*m2/2+jr-2*Q*(m2&mask))&mask;
                    head(1,rem,-2*S*(C+h),a*(J*d-10*jr),0,0);
                }
            }
        }
        sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
        live.swap(out);out.clear();
    }
};
int main(int argc,char** argv){
    Job job{};
    int count,groups=0,tested=0;
    while(cin>>job.e>>job.Q>>job.mu>>job.A>>job.B>>count){
        bool run=argc<2||job.e==atoi(argv[1]);
        job.init();
        while(count--){
            int flag;
            if(!(cin>>job.C>>job.h>>flag))return 2;
            if(run&&!job.live.empty()){job.choice(flag);tested++;}
        }
        if(!run)continue;
        if(!job.live.empty()){for(auto r:job.live)cerr<<r.lo-5*job.U<<".."<<r.hi-5*job.U<<" Y-5="<<(long long)(r.y-5*Z(job.U)*r.d)<<" b="<<r.b<<" d="<<r.d<<"\n";
            cerr<<"survivor "<<job.e<<" "<<job.Q<<" "<<job.mu<<" "<<job.live.size()<<endl;return 1;
        }
        groups++;
        if(groups%512==0)cout<<groups<<" groups, "<<tested<<" choices used"<<endl;
    }
    assert(cin.eof() && groups==(argc<2?12288:atoi(argv[1])==11?4096:8192));
}
