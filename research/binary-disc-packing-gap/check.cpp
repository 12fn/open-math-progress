#include <cstdlib>
// Replay a certificate from stdin. No search code or external libraries.
// C++20. All endpoints are integers divided by unit.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using Z=int64_t;
using Wide=__int128;
constexpr Z unit=Z(1)<<42, lim=Z(1)<<60;
long long leaves[256];
int leftEnd,kind=-1;
size_t pos;
void require(bool b,const char* s){
    if(!b){
        cerr<<"REJECT "<<s<<" at slab "<<leftEnd<<" type "<<kind<<" position "<<pos<<"\n";
        exit(1);
    }
}
Z down(Wide a,Z b){
    require(b>0,"denominator");
    Wide c=(a<0?a-b+1:a)/b;
    require(-lim<c && c<lim,"range");
    return Z(c);
}
Z up(Wide a,Z b){return -down(-a,b);}
struct Range{
    Z l,h;
    Range(Z x,Z y):l(x),h(y){require(-lim<x && x<=y && y<lim,"endpoints");}
    Range(int x=0):Range(Z(x)*unit,Z(x)*unit){}
};
Range pt(Z x){return {x,x};}
Range frac(int a,int b=10000){return {down(Wide(a)*unit,b),up(Wide(a)*unit,b)};}
Range operator+(Range x,Range y){return {x.l+y.l,x.h+y.h};}
Range operator-(Range x){return {-x.h,-x.l};}
Range operator-(Range x,Range y){return x+(-y);}
Range operator*(Range x,Range y){
    Wide a=Wide(x.l)*y.l,b=Wide(x.l)*y.h,c=Wide(x.h)*y.l,d=Wide(x.h)*y.h;
    return {down(min({a,b,c,d}),unit),up(max({a,b,c,d}),unit)};
}
Range operator/(Range x,int d){return {down(x.l,d),up(x.h,d)};}
Range operator/(Range x,Range y){
    require(y.l>0,"division");
    return {down(Wide(x.l)*unit,x.l<0?y.l:y.h),up(Wide(x.h)*unit,x.h<0?y.h:y.l)};
}
Range sq(Range x){return x*x;}
Z isqrt(Z a){
    require(0<=a && a<lim,"radicand");
    Wide v=Wide(a)*unit;
    Z k=Z(sqrt(double(v))); // guess only
    require(0<=k && k<lim,"guess");
    while(Wide(k)*k>v)--k;
    while(Wide(k+1)*(k+1)<=v)++k;
    return k;
}
Range root(Range x){return {isqrt(x.l),isqrt(x.h)+1};}
Range smallAtan(Range x){
    require(x.l>=-unit/2 && x.h<=unit/2,"atan domain");
    Range y=-sq(x),v;
    for(int i=43;i>=1;i-=2)v=frac(1,i)+v*y;
    return x*v+Range(-1,1); // 2^-45 < 1 unit in last place
}
const Range pi=16*smallAtan(frac(1,5))-4*smallAtan(frac(1,239));
const Range density=pi/root(12);
Range ac(Z c){
    if(c<0)return pi-ac(-c);
    if(c>=unit)return 0;
    Range t=root((1-pt(c))/(1+pt(c)));
    if(t.h<=unit/2)return 2*smallAtan(t);
    return pi/2+2*smallAtan((t-1)/(t+1));
}
Range angle(Range a,Range b,Range c){
    Range co=(sq(b)+sq(c)-sq(a))/(2*b*c);
    return {ac(co.h).l,ac(co.l).h};
}
struct Params{Range P,M,N,K,Zeta,B,C;} par;
Range radial;
const Range H[]={frac(50,100),frac(45,100),frac(42,100)};
const Range W[]={frac(13,100),frac(19,100),frac(16,100)};

// A row is slope, cap (10 means effectively uncapped), rr-gap coefficient.
// The last entry is used only on a decreasing-angle branch.
struct Row{Range slope,cap,extra;};
struct List{Row rows[4];int len=0;
    void add(Range s,Range c=10,Range e=0){require(len<4,"row"); rows[len++]={s,c,e};}
};
List pay[3][2]; // number of small neighbours, sign (0 increase, 1 decrease)
void tables(){
    for(auto &pair:pay)for(auto &l:pair)l.len=0;
    pay[0][0].add(frac(2200),frac(470));
    pay[0][1].add(frac(1850),frac(580));
    pay[0][1].add(frac(500));
    pay[1][0].add(par.P,frac(190));
    pay[1][0].add(frac(420),frac(310));
    pay[1][1].add(par.M,frac(260));
    pay[1][1].add(par.N,par.C,par.B);
    pay[1][1].add(frac(620),frac(420));
    pay[1][1].add(frac(250));
    pay[2][0].add(par.P,frac(190));
    pay[2][1].add(par.Zeta);
}
void corona(int right){
    tables();
    // Enclose both tight deficits and angles over the entire slab
    // by taking hulls after a fixed uniform subdivision.
    Range A,G,e,f;
    constexpr int steps=8192;
    for(int i=0;i<steps;i++){
        int num=leftEnd*steps+(right-leftEnd)*i;
        Range r(frac(num,10000*steps).l,frac(num+right-leftEnd,10000*steps).h);
        Range a=angle(2,1+r,1+r),g=(pi-angle(2*r,1+r,1+r))/2;
        Range u=(pi-(1-sq(r))*a)/2-density*root((2+r)*r);
        Range v=pi/2-(1-sq(r))*g-density*r*root(1+2*r);
        auto join=[i](Range &x,Range y){x=i?Range(min(x.l,y.l),max(x.h,y.h)):y;};
        join(A,a);join(G,g);join(e,u);join(f,v);
    }
    require(e.l>0 && f.l>0 && e.h<frac(116).l && (f/2).h<frac(116).l,"deficits");
    require(min(A.l,G.l)>(pi/3).h,"angles");
    require(par.Zeta.l>=frac(250).h,"tail slope");
    require(par.N.l>par.Zeta.h && par.M.l>=par.N.h,"slope order");
    require(par.B.l>=((par.N-par.Zeta)*par.K).h,"transport");
    for(int i=0;i<=10;i++)for(int j=0;j<=10-i;j+=2)for(int k=0;k<=10-i-j;k++){
        if(i+j+k<3 || (i && k && !j) || !(i+j))continue;
        Range loss=i*e+j*f/2+(i+j)*frac(1,1000000), diff=2*pi-i*A-j*G-k*pi/3;
        if(i==2 && j==2 && k==1){
            Range D=-diff;
            require(par.N.h<=frac(1850).l && loss.h<=frac(580).l,"221 large neighbours");
            require(D.l>0 && D.h<(pi/3).l && par.C.l>=loss.h &&
                    (par.N*D).l>=loss.h,"221 budget");
            // Lower bound cos(pi/3 - max D) by degree 10.
            Range t=pi/3-pt(D.h),v=1;
            for(int h=10;h>=2;h-=2)v=1-sq(t)*v/(h*(h-1));
            require((par.K*2*radial*(2*v-1)).l>=D.h,"221 geometry");
            continue;
        }
        int sign=diff.h<0;
        Range need=sign?-diff:diff;
        require(need.l>0,"angle mismatch");
        for(int h=0;h<3;h++)if((h==0?i:h==1?j:k)>0){
            List L=pay[h][sign];
            bool ok=false;
            for(int u=0;u<L.len;u++){
                Row w=L.rows[u];
                if((w.slope*need).l>=loss.h && w.cap.l>=loss.h)ok=true;
            }
            require(ok,"corona");
        }
    }
}
using Triple=array<Range,3>;
using Box=array<Range,4>;
long long countNodes;
void leaf(char code,Box box){
    Range r=box[3];
    Triple R,L,a;
    int h[3];
    for(int i=0;i<3;i++){
        R[i]=i<kind?r:Range(1);
        h[i]=kind-(i<kind);
        L[i]=(2-h[i])+h[i]*r;
        if(code=='d'){
            require(box[i].h<=H[h[i]].l,"edge on derivative box");
            box[i].l=0;
        }
        if(code=='x' && box[i].l>(2*r).h)return;
        a[i]=L[i]+box[i];
    }
    Range F=(a[0]+a[1]+a[2])*(a[0]+a[1]-a[2])*(a[1]+a[2]-a[0])*(a[2]+a[0]-a[1]);
    require(F.h>0,"Heron");
    Range T=root({max(Z(0),F.l),F.h});
    if(code=='d'){
        // All derivatives multiplied by four times area.
        for(int i=0;i<3;i++){
            int j=(i+1)%3,k=(i+2)%3;
            Triple dt;
            dt[i]=2*a[i];
            dt[j]=(sq(a[k])-sq(a[i])-sq(a[j]))/a[i];
            dt[k]=(sq(a[j])-sq(a[i])-sq(a[k]))/a[i];
            Range de=density*a[i]*(sq(a[j])+sq(a[k])-sq(a[i]))/2;
            Z charge=0;
            for(int v=0;v<3;v++){
                de=de-sq(R[v])*dt[v]/2;
                if(v>=kind)continue;
                Z maxRate=0;
                for(int sign:{0,1}){
                    const List &l=pay[h[v]][sign];
                    Range deriv=sign?-dt[v]:dt[v];
                    for(int b=0;b<l.len;b++){
                        Row w=l.rows[b];
                        Range rate=w.slope*pt(max(Z(0),deriv.h));
                        if(i==2)rate=rate+w.extra*T;
                        maxRate=max(maxRate,rate.h);
                    }
                }
                charge+=maxRate;
            }
            require(de.l>=charge,"derivative");
        }
        return;
    }
    Z maxGap=max({box[0].l,box[1].l,box[2].l});
    if(maxGap>(2*r).h)return; // empty box
    Range s(maxGap/2,r.h);
    Range edge=0;
    for(int i=0;i<3;i++){
        if(box[i].h<=H[h[i]].l)continue;
        int j=(i+1)%3,k=(i+2)%3;
        Range base=sq(a[j])+sq(a[k])-sq(a[i]);
        if(kind!=0 && kind!=3){
            base=base+(sq(R[j])+sq(R[k])-2*sq(R[i]))+
                2*s*(L[i]-2*R[i]);
            if(h[i]==1)
                base=base+(L[i]+2*s)*((R[j]-R[k])*(sq(a[j])-sq(a[k]))/sq(a[i]));
        }
        // num = 2 T d. Test impossibility even if T is close to zero.
        Range num=a[i]*base;
        Range bound=sq(L[i]+2*r)-sq(a[i]);
        if(bound.h<0)return;
        Z cap=(root(pt(bound.h))/2).h;
        Z limit=(2*T*pt(cap)).h;
        if(num.l>limit || num.h< -limit)return;
        if(code=='x')continue;
        require(T.l>0,"flat edge");
        Z val=min(cap,(num/(2*T)).h);
        if(box[i].l<=H[h[i]].h)val=max(val,Z(0));
        edge=edge+W[h[i]]*pt(val);
    }
    require(code=='v',"unproved exclusion");
    require(T.l>0,"flat triangle");
    Range gain=density*(T/4-root((R[0]+R[1]+R[2])*R[0]*R[1]*R[2]));
    Z charges=0;
    for(int i=0;i<3;i++){
        bool single=(kind==1 && i==0)||(kind==2 && i==2);
        if(i>=kind && !single)continue;
        int j=(i+1)%3,k=(i+2)%3;
        Range change=angle(a[i],a[j],a[k])-angle(L[i],L[j],L[k]);
        if(single)gain=gain+(kind==1?1:-1)*(1-sq(r))*change/2;
        if(i>=kind)continue;
        Z cost=0;
        for(int sign:{0,1}){
            const List &l=pay[h[i]][sign];
            Range arg=pt(max(Z(0),sign?-change.l:change.h));
            for(int b=0;b<l.len;b++){
                Row w=l.rows[b];
                cost=max(cost,min(w.cap.h,(arg*w.slope+w.extra*box[2]).h));
            }
        }
        charges+=cost;
    }
    require(gain.l>=edge.h+charges,"value");
}
string word;
void visit(Box x,int depth=0){
    require(depth<=96 && pos<word.size(),"missing node or depth");
    char c=word[pos++];
    countNodes++;
    if(c>='0' && c<='3'){
        int i=c-'0';
        Z mid=(x[i].l+x[i].h)/2;
        Box y=x;
        x[i].h=y[i].l=mid;
        visit(x,depth+1);visit(y,depth+1);
    }else{
        require(c=='x'||c=='v'||c=='d',"node");
        leaves[int(c)]++;
        leaf(c,x);
    }
}
// Separate diagnostics for the follow-up question. No role in the theorem.
void outer(){
    for(int x:{4445,5145}){
        int a,b,c;
        require(bool(cin>>a>>b>>c) && x==a && 0<b && b<c && c<100000,"probe header");
        Range r=frac(a);
        Range A=angle(2,1+r,1+r),G=angle(1+r,2*r,1+r);
        Range e=(pi-(1-sq(r))*A)/2-density*root((2+r)*r);
        Range f=pi/2-(1-sq(r))*G-density*r*root(1+2*r);
        Range ratio=x==4445 ? 4*e/(2*pi-4*A) : (e+2*f)/(A+4*G-2*pi);
        require(frac(b,100000).h<ratio.l && ratio.h<frac(c,100000).l,"probe bounds");
    }
    cin>>ws;
    require(cin.eof(),"probe trailing data");
    cout<<"PASS outer diagnostics"<<endl;
}
int main(int argc,char**argv){
    if(argc==2 && string(argv[1])=="--outer"){outer();return 0;}
    require(argc==1,"arguments");
    ios::sync_with_stdio(false);
    leftEnd=4532;
    int ns=0;
    while(leftEnd<4917){
        int lo,hi;
        kind=-1;pos=0;
        require(bool(cin>>lo>>hi) && lo==leftEnd && lo<hi && hi<=4917,"coverage");
        for(Range *v:{&par.P,&par.M,&par.N,&par.K,&par.Zeta,&par.B,&par.C}){
            int t;
            require(bool(cin>>t) && 0<t && t<10000,"parameter");
            *v=frac(t);
        }
        radial=Range(frac(lo).l,frac(hi).h);
        corona(hi);
        for(kind=0;kind<4;kind++){
            require(bool(cin>>word),"missing tree");
            pos=0;
            visit({Range(0,unit),Range(0,unit),Range(0,unit),radial});
            require(pos==word.size(),"trailing nodes");
        }
        cout<<"verified "<<lo<<".."<<hi<<endl;
        leftEnd=hi;ns++;
    }
    cin>>ws;
    require(cin.eof(),"trailing data");
    cout<<"PASS slabs "<<ns<<" nodes "<<countNodes;
    for(char c:string("dvx"))cout<<" "<<c<<" "<<leaves[int(c)];
    cout<<endl;
}
