// Independent permutation search. Score only at the changes of regime.
// A zero score forces the correct counts for every prefix.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Row = array<int,9>;
mt19937 gen(531780);
int main() {
    for (int m : {8,9}) for(int attempt=0;;attempt++) {
        if(attempt==30) return 1;
        int r=m/2;
        int radix[5]={1}, freq[5][2][512]={};
        for (int j=1;j<=r;j++) radix[j]=radix[j-1]*(m-j+1)/j;
        int n=(radix[r]+1)/2;
        vector<Row> p(n);
        int loss=0;
        auto change=[&](int i,int s) {
            int a=0,b=0;
            for (int j=1; j<=r;j++) {
                a |= 1<<p[i][j-1]; b |= 1<<p[i][m-j];
                for(int h=0;h<=radix[j]%2;h++) if(i<radix[j]/2+h) {
                    for(int z:{a,b}) {
                        int &c=freq[j][h][z];
                        loss += (c>0); c+=s; loss -= (c>0);
                    }
                }
            }
        };
        for(int j=1;j<=r;j++) for(int h=0;h<=radix[j]%2;h++)
            loss+=min(radix[j],2*(radix[j]/2+h));
        for (int i=0;i<n;i++) {
            iota(p[i].begin(),p[i].end(),0);
            shuffle(p[i].begin(),p[i].begin()+m,gen);
            change(i,1);
        }
        int best=loss;
        auto opt=p;
        for(int step=1;loss && step<=3000000;step++) {
            int i=gen()%n,x=gen()%m,y=gen()%m;
            int old=loss;
            auto move=[&]() {
                change(i,-1);
                swap(p[i][x],p[i][y]);
                change(i,1);
            };
            move();
            if(loss>old && (loss-old>1 || gen()%150)) move();
            if(loss<best) { best=loss; opt=p; }
            if(step%25000==0 && best>0) {
                for(int k=0;k<n;k++) { change(k,-1); p[k]=opt[k]; change(k,1); }
            }
        }
        cerr<<m<<" residual "<<best<<"\n";
        if(best) continue;
        for (auto &row:opt) { for(int j=0;j<m;j++) cout<<row[j]; cout<<'\n'; }
        break;
    }
}
