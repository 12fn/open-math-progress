// Valuations 11 and 12, long phases. Independent of the exploratory floating-point
// search. Use closed integer enclosures for the pruning and outer intersections.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using L=long long;
using Z=__int128;
#ifndef EXPONENT
#define EXPONENT 11
#endif
constexpr int exp2n=EXPONENT, base=40+exp2n;
static_assert(exp2n==11||exp2n==12);
constexpr L a=1<<(exp2n-2), N=4*a, S=1<<22, U=1LL<<base;
constexpr L sizeD=3*a, distanceBound=exp2n==11?156:310;
constexpr int maxJ=exp2n+2, maxL=exp2n-1;
constexpr L blocks=1<<maxJ;
int firstM(int mu){return base+(mu-base%4+4)%4;}
int val(L x){return countr_zero((unsigned long long)x);}
L lower(Z n,L d){return L(n/d)-(n%d<0);}
L upper(Z n,L d){return -lower(-n,d);}
struct Box {
    L lo,hi,y=0,z=0,w=0,d=0;
    auto operator<=>(const Box&)const=default;
    bool overlaps(const Box& b)const{
        if(hi<b.lo||lo>b.hi)return false;
        if(z && b.z && Z(y)*b.z==Z(b.y)*z && Z(w)*b.d!=Z(b.w)*d)return false;
        return true;
    }
};
using Boxes=vector<Box>;
void reduce(Boxes& v){
    sort(v.begin(),v.end());
    v.erase(unique(v.begin(),v.end()),v.end());
}
Boxes intersect(const Boxes& a,const Boxes& b){
    Boxes ans;
    for(const Box& x:a){
        for(const Box& y:b){
            if(y.lo>x.hi)break;
            if(!x.overlaps(y))continue;
            Box z=x.z?x:y;
            z.lo=max(x.lo,y.lo);z.hi=min(x.hi,y.hi);
            ans.push_back(z);
        }
    }
    reduce(ans);
    return ans;
}

struct Group {
    int Q,mu;
    Boxes valid{{5*U,(28*U+4)/5}},next;
    // Allowed output exceptions n=A U/4 + N B, with denominator 1024 at A=5446
    set<pair<int,int>> except;
    void accept(L y,L z,L w,L d,L err){
        if(z<0)y=-y,z=-z,w=-w,d=-d;
        if(Z(y+err-5*z)*U+max(Z(0),Z(w)*(z/d))<0 ||
           Z(5*y-5*err-28*z)*U+5*min(Z(0),Z(w)*(z/d))>0)return;
        if(!err){
            Z v=Z(w)*(z/d);
            if(y<=5*z && Z(y-5*z)*U+v<N*Z(z))return;
            if(5*y>=28*z && Z(5*y-28*z)*U+5*v>=0)return;
            L den=z/gcd(y,z);
            L den2=d/gcd(w,d);
            if((den>>val(den))!=(den2>>val(den2)))return;
            if(w%d==0 && !has_single_bit((unsigned long long)den))return;
            if(U%den==0 && w%d)return;
            Z c=v-Z(N)*Q*z;
            if(c%(Z(1)<<min(base+val(y),2*exp2n-2+val(z))))return;
            if((c+y*(1LL<<mu))%5)return;
            for(auto [A,B]:except)if(Z(A==5446?1024:4)*y==Z(A)*z && w==N*B*d)return;
        }
        L lo=lower(Z(y-err)*U,z)+min(0LL,lower(w,d));
        L hi=upper(Z(y+err)*U,z)+max(0LL,upper(w,d));
        if(hi<5*U||5*lo>28*U)return;
        if(err)next.push_back({lo,hi});
        else next.push_back({lo,hi,y,z,w,d});
    }
};
struct Digit{
    L y,w,e,r;
    auto operator<=>(const Digit&)const=default;
};
struct Level{
    L lo,hi;
    Digit ends[2];
    int count;
    bool repeated[2];
};
struct Event{
    L J,T,C,d,m2,fixed,start,mask,z,low,high,cost[maxJ+1];
    vector<Level> levels;
    void add(Digit x,Digit y){
        Level l{};
        l.ends[0]=x;l.ends[1]=y;l.count=(x==y?1:2);
        l.lo=x.y-x.e+min(0LL,lower(Z(x.w)*S,T));
        l.hi=y.y+y.e+max(0LL,upper(Z(y.w)*S,T));
        if(!levels.empty()){
            auto& b=levels.back();
            for(int i=0;i<l.count;++i)
                l.repeated[i]=l.ends[i]==b.ends[0]||l.ends[i]==b.ends[1];
        }
        levels.push_back(l);
    }
    void visit(Group& g,int first,L wt,L rem,L y,L w,L e)const{
        if(rem%wt)return;
        if(wt==J){
            if(!rem)g.accept(y,z,w,d,e);
            return;
        }
        L total=J-wt;
        L b=y-e+min(0LL,lower(Z(w)*S,T)),t=y+e+max(0LL,upper(Z(w)*S,T));
        if(rem){
            L x=rem&-rem;
            if(x<J){
                L slack=(J-x)*cost[val(x/wt)];
                if(t+(x-wt)*(10*a-2*C)*S+slack<low ||
                   b-(x-wt)*2*C*S-slack>high)return;
            }
        }
        for(int p=first;p<int(levels.size());p++){
            auto& l=levels[p];
            if(t+total*l.hi<low||b+total*l.lo>high)break;
            for(int i=0;i<l.count;i++){
                if(p!=first && l.repeated[i])continue;
                auto& x=l.ends[i];
                visit(g,p,wt*2,(rem-wt*x.r)&mask,y+wt*x.y,w+wt*x.w,e+wt*x.e);
            }
        }
    }
    void init(int j,int l,int mu,int c,int diff,L m_2,L rho,bool plus){
        C=c; d=diff; J=1<<j;m2=m_2;
        int k=firstM(mu)-j-l;
        T=1LL<<k;
        L m=m2/2-int(plus);
        fixed=J*m2/2+rho;
        start=a*(d*J-10*rho);
        z=S*d*J*(1<<l);
        low=lower(min(25*z,28*z),5);high=upper(max(25*z,28*z),5);
        int P=min(maxJ,exp2n-1+val(d)),R=min(22,k-P);
        mask=(1<<P)-1;
        for(int i=0;i<=maxJ;i++)cost[i]=upper(10*a*S*((1<<i)+distanceBound),T);
        for(int r=0;r<R;r++){
            int f=k-r;
            L x=(m>>f);
            if(x!=(C<<r)/(5*a))throw runtime_error("prefix");
            L b=(10*a*S)>>r;
            add({b*x-2*C*S,0,0,0},{b*(x+1)-2*C*S,0,0,0});
        }
        Digit wide{0,0,(10*a*S>>R)+upper(10*a*S*distanceBound,T),0};
        add(wide,wide);
        for(int f=P-1;f>=0;f--){
            L x=(m>>f)<<f;
            auto late=[&](L b){ return Digit{0,L(Z(10*a)*b-Z(2*C)*T),0,b&mask}; };
            add(late(x),late(x+(1<<f)));
        }
        for(int p=int(levels.size())-2;p>=0;p--){
            levels[p].lo=min(levels[p].lo,levels[p+1].lo);
            levels[p].hi=max(levels[p].hi,levels[p+1].hi);
        }
    }
};
set<pair<int,int>> ratios[maxL+1];
vector<Event> build(int C,int mu){
    vector<Event> result;
    for(int l=0;l<=maxL;l++)for(int j=0;j<=maxJ;j++){
        L J=1<<j,H=1<<l,T=1LL<<(firstM(mu)-j-l);
        for(L d=-(sizeD/H);d<=sizeD/H;d++){
            L twice=2*C*(T/a)-d;
            if(!d||twice%5)continue;
            L m2=twice/5;
            auto test=[&](L rho){
                if((J*m2)%2)return;
                // Root real bound with an unknown odd q. Different valuations
                // force the valuation of the residue before selecting h.
                int s=1+val(m2),v=val(J*m2/2+rho);
                L early=J;
                if(s!=v && min(s,v)<j)early=1<<min(s,v);
                L err=upper(Z(10*a)*J*(blocks+distanceBound)+a*J*(abs(d)+10),T);
                if(5*abs(d)*H*J>10*a*early+5*a+2*C+err)return;
                result.emplace_back();
                result.back().init(j,l,mu,C,d,m2,rho,rho>0);
            };
            if(m2%2)test(0);
            else for(auto [b,t]:ratios[l])if(J%t==0){
                test(J*b/t);test(-J*b/t);
            }
        }
    }
    return result;
}
int main(){
    ios::sync_with_stdio(false);
    cin.exceptions(ios::failbit|ios::badbit);
    int n;
    cin>>n;
    for(int i=0;i<=maxL;i++)ratios[i].insert({1,1});
    while(n--){
        int l,b,t;cin>>l>>b>>t;
        for(int i=l;i<=maxL;i++)ratios[i].insert({b,t});
    }
    cin>>n;
    vector<Group> groups(n);
    using Item=pair<int,int>;
    map<pair<int,int>,vector<Item>> by;
    for(int i=0;i<n;i++){
        int ne,nc;
        auto& g=groups[i];
        cin>>g.Q>>g.mu>>ne>>nc;
        for(int r=0;r<ne;r++){
            int A,B;cin>>A>>B;g.except.emplace(A,B);
        }
        for(int r=0;r<nc;r++){
            int C,h,shortCase;
            cin>>C>>h>>shortCase;
            by[{C,g.mu}].emplace_back(i,h);
            if(shortCase && !g.except.count({20,g.Q}))by[{C,g.mu}].back().first=-i-1;
        }
    }
    for(auto& [key,items]:by){
        auto [C,mu]=key;
        auto events=build(C,mu);
        for(auto [id,h]:items){
            auto& g=groups[id<0?-id-1:id];
            if(g.valid.empty())continue;
            if(id<0)g.next.push_back({5*U,5*U+N*g.Q,5,1,N*g.Q,1});
            for(auto& e:events){
                L rem=(e.fixed-2*(e.m2&e.mask)*g.Q)&e.mask;
                e.visit(g,0,1,rem,-2*S*(C+h),e.start,0);
            }
            reduce(g.next);
            g.valid=intersect(g.valid,g.next);
            g.next.clear();
        }
    }
    for(auto& g:groups)if(!g.valid.empty()){
        cerr<<"survivors "<<g.Q<<" "<<g.mu<<" "<<g.valid.size()<<"\n";
        for(auto& b:g.valid)cerr<<b.lo<<" "<<b.hi<<" "<<b.y<<" "<<b.z<<" "<<b.w<<" "<<b.d<<"\n";
    }
    for(auto& g:groups)if(!g.valid.empty())return 1;
    cout<<"Long phases verified in "<<n<<" groups\n";
}
