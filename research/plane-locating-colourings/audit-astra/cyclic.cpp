// Exhaust 4 labels on cyclic difference-set designs. No use of the global
// signature bound. q=2 visits every proper assignment, q=3 discards repeated
// line distance vectors and impossible lines before testing the point codes.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
struct Test {
    int q,n,dist[26][26],color[26]{},choices[13]{},seen[256]{};
    vector<vector<int>> blocks;
    long long points=0,complete=0,solutions=0;
    long long proper[5]{};
    explicit Test(int order, vector<int> base):q(order),n(order*order+order+1),blocks(n){
        for(int v=0;v<2*n;v++) for(int w=0;w<2*n;w++) dist[v][w]=(v==w ? 0:100);
        for(int b=0;b<n;b++) for(int i:base){
            int p=(b+i)%n;
            blocks[b].push_back(p);
            dist[p][b+n]=dist[b+n][p]=1;
        }
        for(int s=0;s<2*n;s++) for(int v=0;v<2*n;v++) for(int w=0;w<2*n;w++)
            dist[v][w]=min(dist[v][w],dist[v][s]+dist[s][w]);
        for(int v=0;v<n;v++) for(int w=0;w<v;w++){
            int c=0;
            for(int b=n;b<2*n;b++) c+=(dist[v][b]==1 && dist[w][b]==1);
            assert(c==1);
        }
    }
    // The code for a class not used is constant 4. For a line being
    // assigned before all other lines, the final 2 vs 3 distinction
    // depends only on the final set of line colors, shared by all lines.
    int line_key(int b,int a) const {return 16*a+choices[b];}
    void lines(int b){
        if (b==n){
            ++complete;
            int mask=0;
            for(int v=0;v<2*n;v++) mask |= 1<<color[v];
            proper[__builtin_popcount(mask)]++;
            bool used[625]{};
            for(int v=0;v<2*n;v++){
                int d[4]={4,4,4,4};
                for(int u=0;u<2*n;u++)
                    d[color[u]]=min(d[color[u]],dist[v][u]);
                int r=0;
                for(int j:d) r=5*r+j;
                if (used[r]) return;
                used[r]=true;
            }
            ++solutions;
            return;
        }
        for(int t=choices[b];t;t&=t-1){
            int a=__builtin_ctz(t);
            int id=line_key(b,a);
            if(q==3 && seen[id]) continue;
            ++seen[id];
            color[n+b]=a;
            lines(b+1);
            --seen[id];
        }
    }
    void run(){
        for(int a=0;a<(1<<(2*n));++a){
            for(int i=0;i<n;i++) color[i]=(a>>(2*i))&3;
            bool valid=true;
            for(int b=0;b<n;b++){
                int t=15;
                for(int p:blocks[b]) t &= ~(1<<color[p]);
                if(!t){valid=false; break;}
                choices[b]=t;
            }
            if(valid){++points; lines(0);}
        }
        cout<<"q="<<q<<" extendible point maps="<<points<<" complete leaves="<<complete
            <<" by #labels(2,3,4)="<<proper[2]<<","<<proper[3]<<","<<proper[4]
            <<" locating="<<solutions<<endl;
        assert(!solutions);
    }
};
int main(){Test(2,{0,1,3}).run(); Test(3,{0,1,3,9}).run();}
