// Larger run of the spill recurrence. The 25th total fits in 106 bits.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using Count = unsigned __int128;
using Mask = uint32_t;
void decimal(Count a) {
    if (a>=10) decimal(a/10);
    putchar('0'+a%10);
}
constexpr int N=25;
Mask drop_last(Mask a) {
    return a^(1u<<(31-__builtin_clz(a)));
}
int main(){
    vector<int> id(1<<N,-1);
    vector<Mask> states{0};
    vector<Count> data{1};
    Count total=1;
    for(int s=1;s<=N;s++){
        const int gaps=2*s-1, keep=N-s, old=min(s-1,keep+1);
        const int excess=max(0,old+1-keep);
        vector<Mask> newer;
        int r=min(s,keep);
        // Number of ballot paths ending with s zeros and r ones
        long long capacity=1;
        for(int i=1;i<=r;i++)capacity=capacity*(s+i)/i;
        capacity=capacity*(s-r+1)/(s+1);
        newer.reserve(capacity);
        vector<Count> values(capacity*(s+1));
        for(size_t i=0;i<states.size();i++){
            Mask w=states[i];
            auto transfer=[&](Mask to,int lucky,int mult){
                assert(to<id.size());
                int &off=id[to];
                if(off<0){
                    off=newer.size()*(s+1);
                    assert(newer.size()<size_t(capacity));
                    newer.push_back(to);
                }
                Count *out=values.data()+off+lucky, *in=data.data()+i*s;
                if(mult==1) for(int j=0;j<s;j++) out[j]+=in[j];
                else for(int j=0;j<s;j++) out[j]+=in[j]*mult;
            };
            Mask start=1;
            for(int j=0;j<gaps;){
                Mask lo=w&(start-1);
                if(lo==w && excess==2){
                    transfer(w&(w-1),0,gaps-j);
                    break;
                }
                Mask merged=lo|(3*start)|((w-lo)<<2);
                Mask x=merged&(merged-1);
                for(int h=0;h<excess;h++)x=drop_last(x);
                int mult=1;
                // Adjacent gaps separated by an old spill give identical
                // merged masks, unless they differ on luck.
                if(lo) while((w&start)!=0){start<<=1;mult++;}
                transfer(x,lo==0,mult);
                j+=mult;
                start<<=1;
            }
        }
        vector<Count> sum(s+1);
        for(Mask w:newer){
            for(int j=1;j<=s;j++)sum[j]+=values[id[w]+j];
            id[w]=-1;
        }
        states.swap(newer);
        data.swap(values);
        total*=gaps;
        Count check=0;
        printf("%d",s);
        for(int j=1;j<=s;j++){
            putchar(' '); decimal(sum[j]);
            check+=sum[j];
        }
        assert(total==check);
        puts("");fflush(stdout);
    }
}
