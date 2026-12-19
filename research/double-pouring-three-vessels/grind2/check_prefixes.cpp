// Section 18. The long-phase recursion from check_powers.py for a=256.
// Input consists of test records with rank lists followed by (Q,h) choices.
// For each choice return all (y,z,o-bias,E,T,H,J) at surviving leaves.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using L=long long;
using Z=__int128;
constexpr L scale=8192, units=1280*scale, radius=144;
using Answer=array<L,7>;

struct Digit {
    L center,offset,error,residue;
    auto operator<=>(const Digit&) const=default;
};

struct Test {
    int C;
    L J,T,H,m2,z,bias,term,mask;
    Z lo,hi;
    vector<vector<Digit>> ranks;
    struct Step { int rank,previous; Digit digit; };
    vector<Step> moves;

    void read(int c){
        C=c;
        int j,P,n;
        cin>>j>>T>>H>>m2>>P>>z>>bias>>term>>n;
        J=1LL<<j;
        mask=(1LL<<P)-1;
        lo=min(25*z,28*z)*Z(T);
        hi=max(25*z,28*z)*Z(T);
        ranks.resize(n);
        for(int r=0;r<n;r++){
            int count;
            cin>>count;
            ranks[r].resize(count);
            for(auto& d:ranks[r]){
                cin>>d.center>>d.offset>>d.error>>d.residue;
                int previous=-1;
                for(const auto& step:moves)if(step.digit==d)previous=step.rank;
                moves.push_back({r,previous,d});
            }
        }
    }

    void visit(int i,int first,L y,L off,L error,L res,set<Answer>& result) const {
        L weight=1LL<<i;
        if(res%weight)return;
        L left=J-weight,early=left,cost=0;
        if(res){
            int s=countr_zero((unsigned)res);
            early=min(J,1LL<<s)-weight;
            cost=(left-early)*((1LL<<(s-i))+radius)*units;
        }
        // Use both endpoints of 1/T, then the enclosing interval at first.
        Z bot=Z(y-error-scale*C*early)*T+min(0LL,off-bias-cost);
        Z top=Z(y+error+(units-scale*C)*early)*T+max(0LL,off-bias+cost);
        if(5*bot>hi||5*top<lo)return;
        if(!left){
            if(!res)result.insert({y,z,off-bias,error,T,H,J});
            return;
        }
        if(first){
            const auto &b=ranks[first].front(),&t=ranks[first].back();
            bot=Z(y-error+(b.center-b.error)*left)*T+min(0LL,off-bias+b.offset*left);
            top=Z(y+error+(t.center+t.error)*left)*T+max(0LL,off-bias+t.offset*left);
            if(5*bot>hi||5*top<lo)return;
        }
        // The least allowed rank with this digit includes all continuations.
        for(const auto& [r,previous,d]:moves)if(r>=first&&previous<first)
            visit(i+1,r,y+weight*d.center,off+weight*d.offset,error+weight*d.error,
                  (res-weight*d.residue)&mask,result);
    }
};

int main(){
    ios::sync_with_stdio(false);
    cin.exceptions(ios::badbit|ios::failbit);
    int c,n,choices;
    cin>>c>>n>>choices;
    vector<Test> tests(n);
    for(auto& t:tests)t.read(c);
    for(int i=0;i<choices;i++){
        L q,h;
        cin>>q>>h;
        set<Answer> result;
        for(const auto& t:tests)
            t.visit(0,0,scale*(-h-c),0,0,(t.term-2*t.m2*q)&t.mask,result);
        cout<<result.size()<<'\n';
        for(const auto& row:result){
            for(auto x:row)cout<<x<<" ";
            cout<<'\n';
        }
    }
}
