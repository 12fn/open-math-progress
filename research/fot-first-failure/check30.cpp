// Verify the covering-number obstruction, using only lower bounds on individual rows.
// Compile with g++ -std=c++20 -O3, run on the unmodified stdout of check30.py.
#include <iostream>
#include <bit>
#include <cassert>
#include <cstdint>
#include <algorithm>
#ifdef NDEBUG
#error "Assertions required"
#endif
using namespace std;
using U=uint64_t;
constexpr U A=(U(1)<<27)-1,B=A<<27,C=511ULL<<54;
int kind[27];
U L[27];
uint64_t visited=0, terminals=0;

// Minimum possible local loss, over completions of the partial choice
// with y already included and z excluded (restricted to this row).
int bound(int i,U y,U z){
    int a=popcount(y), b=9-popcount(z);
    int best=a; // count the row as not covered
    if(b>=5)best=min(best,max(a,5)-4);
    if(a<=4 && b>=4){
        if(kind[i]==0)return 0;
        if(kind[i]==1){
            for(U color:{A,B})
                if(!(y&~color) && !(z&color))return 0;
        }
    }
    return best;
}
void check(U chosen,U banned,U rows,int spent){
    visited++;
    if(popcount(chosen)>29 || popcount(banned)>=62)return;
    int total=spent+popcount(chosen&C);
    if(total>8)return;
    if(!rows){
        terminals++;
        int colors=int(bool(chosen&A))+int(bool(chosen&B))+int(bool(chosen&C));
        assert(total>4*(colors-1));
        return;
    }
    int which=-1, priority=10000, its_min=0;
    for(U r=rows;r;r&=r-1){
        int i=countr_zero(r);
        U y=L[i]&chosen,z=L[i]&banned;
        int w=bound(i,y,z);
        total+=w;
        if(total>8)return;
        int f=9-popcount(y|z);
        int key=10*f+9-popcount(y)-25*(kind[i]>0)-7*(kind[i]==2);
        if(key<priority){priority=key;which=i;its_min=w;}
    }
    U free=L[which]&~(chosen|banned);
    // Every subset of the remaining labels of this row, including empty.
    for(U add=free;;add=(add-1)&free){
        U y=add|(L[which]&chosen);
        int k=popcount(y);
        bool covered=k>=5 || (k==4 && (kind[which]==0 ||
                      (kind[which]==1 && (!(y&~A)||!(y&~B)))));
        int cost=k-4*int(covered);
        if(total-its_min+cost+popcount(add&C)<=8)
            check(chosen|add,banned|(free^add),rows^(U(1)<<which),spent+cost);
        if(!add)break;
    }
}
int main(){
    U labels=0;
    for(int i=0;i<27;i++){
        cin>>kind[i];assert(0<=kind[i]&&kind[i]<=2);
        for(int k=0;k<9;k++){int x=-1;cin>>x;assert(0<=x&&x<63);L[i]|=U(1)<<x;}
        assert(popcount(L[i]&A)==4 && popcount(L[i]&B)==4 && popcount(L[i]&C)==1);
        labels|=L[i];
    }
    assert(cin && labels==(A|B|C));
    check(0,0,(U(1)<<27)-1,0);
    cout<<"verified "<<visited<<" nodes, "<<terminals<<" terminal tests\n";
}
