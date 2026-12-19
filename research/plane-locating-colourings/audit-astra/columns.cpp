// Conjugate partitions, columns left to right. Input is ONLY certificate data.
// For each column and height, remember the best preceding height to recover
// an optimizing profile and check that it attains the output.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>
using namespace std;
using Z = int64_t;
constexpr Z INF = Z(1)<<58;
void evaluate(int q,int k, const vector<Z>& weights){
    int n=q*(q+1)+1, width=min(n,1<<(k-2));
    vector<int> hit(width+1);
    for (int j=1;j<=q+1;j++)
        for (int s=1;s<=width;s++){
            int num=s*(2*j*(q+1)+1-s), den=j*(j+1);
            if(num>0) hit[s]=max(hit[s],(num+den-1)/den);
        }
    vector<vector<Z>> score(k);
    for (int i=0;i<k;i++){
        for(int m=0;m<(1<<k);m++){
            if(m & (1<<(k-1-i))) continue;
            Z val=0;
            for(int b=0;b<k;b++) if(m>>b&1) val+=weights[b];
            score[i].push_back(val);
        }
        sort(score[i].rbegin(),score[i].rend());
        if(i) for(int j=0;j<(1<<(k-1));j++) assert(score[i-1][j]>=score[i][j]);
    }
    const int step=n+1, layer=(k+1)*step;
    vector<Z> cost(layer,INF),suffix(step);
    vector<uint8_t> arg(step),parent((width+1)*layer);
    cost[k*step]=0;   // fictitious column of full height with area zero
    Z optimum=INF;
    int bestwidth=0, bestheight=0;
    for (int s=1;s<=width;s++){
        vector<Z> charge(1,0);
        for(int i=0;i<k;i++)
            charge.push_back(charge.back()+weights[i]*(hit[s]-hit[s-1])-score[i][s-1]);
        fill(suffix.begin(),suffix.end(),INF);
        // New positive height h may follow any g>=h. A zero terminates
        // the diagram, so take the min over all possible last columns.
        for(int h=k;h>=1;--h){
            Z *row=cost.data()+h*step;
            for (int a=0;a<=n;a++){
                if(row[a]<suffix[a]) {
                    suffix[a]=row[a];
                    arg[a]=h;
                }
                row[a]=INF;
            }
            for (int a=(s-1)*h;a+h<=n;a++) if(suffix[a]<INF){
                row[a+h]=suffix[a]+charge[h];
                parent[s*layer+h*step+a+h]=arg[a];
            }
            if(row[n]<optimum) {
                optimum=row[n];
                bestheight=h;
                bestwidth=s;
            }
        }
    }
    assert(optimum!=INF);
    int h=bestheight, area=n;
    vector<int> z(k);
    for(int s=bestwidth;s>0;--s){
        for(int i=0;i<h;i++) ++z[i];
        int prev=parent[s*layer+h*step+area];
        assert(prev>=h && prev<=k);
        area-=h;
        h=prev;
    }
    assert(area==0 && h==k);
    Z exact=0;
    for (int i=0;i<k;i++)
        exact+=weights[i]*hit[z[i]]-accumulate(score[i].begin(),score[i].begin()+z[i],Z(0));
    assert(exact==optimum);
    cout<<q<<" "<<k<<" "<<optimum<<"  ";
    for(int v:z) cout<<" "<<v;
    cout<<endl;
}
int main(){
    string line;
    while(getline(cin,line)){
        istringstream in(line);
        int q=0,k=0;
        in>>q>>k;
        assert(q>=2 && q<=79 && k>=3 && k<=13);
        vector<Z> w(k);
        for(Z &a:w){in>>a; assert(in && a>=0 && a<=100000);}
        string trailing;
        assert(!(in>>trailing) && is_sorted(w.rbegin(),w.rend()));
        evaluate(q,k,w);
    }
}
