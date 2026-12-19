// Alternative integer phase calculation. One loop over events for all choices.
// R=a*rho. The short optimization processes widths by dropping the largest
// available width or taking one digit at that width. The long calculation
// keeps exact terms in 1/T and a separate total radius.
#include <bits/stdc++.h>
using namespace std;
using I=long long;
using Big=__int128;
int val(I x){return x?__builtin_ctzll(x):100;}
int e,a,C,M,K,Jcut,Lmax,radius;
I U;
struct Pick {int q,mu,c,h,id;I cap=0;};
vector<Pick> picks;
vector<int> active[4],all;
set<pair<int,int>> ratios[9];
struct Ev{I m,m2,d,R;};
vector<Ev> events(int k,int l){
    I T=1LL<<k;
    set<int> rs={a,-a};
    if(e>=6&&l<=e-2)for(int s=1;s<=l;s++)
        for(auto [p,q]:ratios[s]){rs.insert(a*p/q);rs.insert(-a*p/q);}
    if(e==5&&l==2){rs.insert(a/2);rs.insert(-a/2);}
    I base=2*C*(T/a);
    vector<Ev> ret;
    for(I m2=max(0LL,base/5-2*radius-2);m2<=min(2*T,base/5+2*radius+2);m2++){
        I d=base-5*m2;
        assert(d);
        if(abs(d)>10*radius)continue;
        if(e==10&&abs(d)*(1<<l)>6*a)continue;
        if(m2%2)ret.push_back({m2/2,m2,d,0});
        else for(int r:rs){
            I m=m2/2-(r>0);
            if(m>=0&&m<T)ret.push_back({m,m2,d,r});
        }
    }
    return ret;
}
struct Bound {I slope,sum;};
struct DP{
    I m,sg;
    int extra;
    unordered_map<I,Bound> store;
    Bound best(int f,int bits,I w){
        I step=1LL<<f, low=m&-step;
        if(!bits){
            I x=sg>0?low+step:-low;
            return {x,x*((1LL<<extra)-1)};
        }
        if(!f)return {sg>0?m+1:-m,sg*(m*((1LL<<(bits+extra))-1)
                    +((w-m*((1LL<<bits)-1))&((1LL<<bits)-1))
                    +(sg>0?(1LL<<(bits+extra))-(1LL<<bits):0))};
        I key=(w*32+bits)*32+f;
        auto hit=store.find(key);
        if(hit!=store.end())return hit->second;
        Bound ans=best(f-1,bits,w);
        if(!(w%2))for(I x:{low,low+step}){
            auto [s,t]=best(f,bits-1,((w-x)&((1LL<<bits)-1))/2);
            ans.slope=max(ans.slope,s);
            ans.sum=max(ans.sum,sg*x+2*t);
        }
        return store[key]=ans;
    }
};
void shortpart(){
    for(int k=e-2;k<K;k++)for(int l=0;l<=Lmax;l++){
        int j=M-k-l;
        I T=1LL<<k,H=1LL<<l,J=1LL<<j;
        for(auto [m,m2,d,R]:events(k,l)){
            I z=d*T*H, F=2*C*T+5*z+10*R-a*d;
            if(1000*(5*F+min(3*z,0LL))>5005*10*a*T||
               1000*(5*F+max(3*z,0LL))< -5*10*a*T)continue;
            int P=min(k,e-1+val(m2));
            I last=m2*(a/2)+R;
            if(e==10)P=min(P,j+val(last)-(e-2));
            assert(P>0&&P<=j&&j+val(last)>=e-2+P);
            I sg=d>0?1:-1;
            DP dp{m,sg,j-P,{}};
            for(int id:all){
                auto &opt=picks[id];
                I b=(4*C*opt.q+opt.h)/5;
                I w=(T/a*b-2*m2*opt.q)&((1LL<<P)-1);
                // Cheap enclosing interval from first nonzero bit.
                if(w){
                    int s=val(w);
                    I E=((m>>s)+(sg>0))<<s;
                    I W=((1LL<<s)-1)*(sg>0?T:0)+(J-(1LL<<s))*E;
                    if(sg*(10*a*E-F)<=0&&sg*(10*a*W-2*T*opt.h-J*F)<=0)continue;
                }
                auto [s,t]=dp.best(k,P,w);
                assert(10*a*s<=sg*F);
                I num=10*a*t-sg*(2*T*opt.h+J*F);
                opt.cap=max(opt.cap,num/abs(d));
            }
        }
    }
}
struct Digit{
    I w,y,o,err;
    auto operator<=>(const Digit&)const=default;
};
struct Long{
    I J,T,H,z,adj,term,m2,mask,S,rad,units;
    int j,k,P;
    vector<pair<Digit,Digit>> levels;
    vector<vector<pair<int,Digit>>> moves;
    // Keep a tight enclosure from the first available rank. Independently
    // localize the tail of a word if a low-order bit still needs to be made.
    bool intersects(I low,I high,I shift1,I shift2)const{
        Big lower=Big(low)*T+min(0LL,shift1);
        Big upper=Big(high)*T+max(0LL,shift2);
        return 5*lower<=Big(max(25*z,28*z))*T && 5*upper>=Big(min(25*z,28*z))*T;
    }
    void run(int id,int r,I weight,I y,I off,I err,I w)const{
        if(w%weight)return;
        I rem=J-weight;
        const auto &[low,high]=levels[r];
        if(!intersects(y-err+rem*(low.y-low.err),y+err+rem*(high.y+high.err),
                       off+rem*low.o,off+rem*high.o))return;
        if(!rem){
            if(w)return;
            assert(e>=8||err==0);
            // Leave the exact rational and simultaneous tests to Python.
            if(!err){
                Big A=Big(off)*J*H;
                if(e==10){
                    I q=picks[id].q;
                    int bits=min(val(y)+45,val(z)+18);
                    if((A-Big(z)*1024*q)%(Big(1)<<bits) ||
                       (Big(y)*T*J*H+A-Big(z)*1024*q)%5)return;
                }
                if((y-5*z)*z_sign()<=0&& (Big(y-5*z)*U+A-Big(4*a)*z)*z_sign()<0)return;
                if((5*y-28*z)*z_sign()>=0&&(Big(5*y-28*z)*U+5*A)*z_sign()>=0)return;
            }
            cout<<id<<" "<<y<<" "<<z<<" "<<off<<" "<<J*H<<" "<<err<<"\n";
            return;
        }
        if(w){
            I limit=w&-w;
            if(limit<J){
                I bound=units*(limit/weight+radius)*(J-limit);
                if(!intersects(y-err-2*C*S*(limit-weight),y+err+(units-2*C*S)*(limit-weight),
                               off-bound,off+bound))return;
            }
        }
        for(auto &[s,d]:moves[r])
            run(id,s,weight*2,y+weight*d.y,off+weight*d.o,err+weight*d.err,(w-weight*d.w)&mask);
    }
    I z_sign()const{return z<0?-1:1;}
    void build(int mu,int ell,int power,int index,Ev event){
        auto [m,m2_,d,R]=event;
        m2=m2_;k=power;j=index;J=1LL<<j;H=1LL<<ell;T=1LL<<k;
        I num=(m2*(a/2)+R)*J;
        if(num%a)return;
        term=num/a;
        P=min(e<=5?30:e+2,e-1+val(m2));mask=(1LL<<P)-1;
        assert(k-(e-2)>=P);
        // Use units 10a*S, S=8192 even in the earlier sections.
        S=8192;units=10*a*S;z=S*d*J*H;adj=(10*R-a*d)*J*S;
        if(!intersects(S*(-20*a-2*C*J),S*(10*a-2*C)*J,-adj,-adj))return;
        int early=(e<=6||k<(e==10?26:25))?8:13;
        assert(k-early>=P);
        for(int r=0;r<early;r++){
            I b=(m>>(k-r));
            assert(b==((C<<r)/(5*a)));
            I y=units*b/(1<<r)-2*S*C;
            levels.push_back({{0,y,0,0},{0,y+(units>>r),0,0}});
        }
        I err=(units>>early)+2*((units/2*radius+T-1)/T);
        if(e<=5)err=units/128;
        Digit mid={0,0,0,err};
        levels.emplace_back(mid,mid);
        for(int f=P-1;f>=0;f--){
            I width=1LL<<f;
            auto late=[&](I x){return Digit{x&mask,0,2*S*(5*a*x-C*T),0};};
            I base=m&-width;
            levels.emplace_back(late(base),late(base+width));
        }
        moves.resize(levels.size());
        for(int r=0;r<int(levels.size());r++){
            set<Digit> used;
            for(int i=r;i<int(levels.size());i++)
                for(auto x:{levels[i].first,levels[i].second})if(used.insert(x).second)
                    moves[r].emplace_back(i,x);
        }
        for(int id:active[mu]){
            auto &opt=picks[id];
            I w=(term-2*m2*opt.q)&mask;
            run(id,0,1,-2*S*(opt.h+C),-adj,0,w);
        }
    }
};
void longpart(){
    for(int mu=0;mu<4;mu++)if(!active[mu].empty()){
        for(int j=0;j<Jcut;j++)for(int l=0;l<=Lmax;l++){
            int k=max(K,M-j-l);
            while((j+k+l)%4!=mu)k++;
            for(auto event:events(k,l))Long{}.build(mu,l,k,j,event);
        }
    }
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    ifstream file("ratios.dat");int s,p,q;
    while(file>>s>>p>>q)ratios[s].insert({p,q});
    ifstream choices("choices.dat");
    int v,mu,c,h;
    ofstream caps("caps.dat");
    int start=argc>1?atoi(argv[1]):4,stop=argc>2?atoi(argv[2]):10;
    int id=0;
    while(choices>>v>>q>>mu>>c>>h){
        picks.push_back({q,mu,c,h,id++,0});
    }
    for(e=start;e<=stop;e++){
        a=1<<(e-2);
        M=array{30,35,36,37,38,44,45}[e-4];U=1LL<<M;
        K=array{12,15,16,17,18,20,22}[e-4];
        Jcut=array{12,15,15,16,17,19,21}[e-4];
        radius=array{2,4,9,18,36,72,144}[e-4];Lmax=e-(e<=5);
        for(C=3;C<=27;C++){
            ifstream ch("choices.dat");
            int i=0;all.clear();
            for(auto& x:active)x.clear();
            while(ch>>v>>q>>mu>>c>>h){
                if(e==v&&c==C){active[mu].push_back(i);all.push_back(i);}
                i++;
            }
            if(all.empty())continue;
            shortpart();
            for(int t:all)caps<<t<<" "<<picks[t].cap<<"\n";
            caps.flush();
            cerr<<"e "<<e<<" C "<<C<<" short done "<<double(clock())/CLOCKS_PER_SEC<<endl;
            longpart();
            cout.flush();
            cerr<<"e "<<e<<" C "<<C<<" long done "<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
    }
}
