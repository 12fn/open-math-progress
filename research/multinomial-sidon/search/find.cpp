// Heuristics for finding lower witnesses and proposing prefix sizes.
// All mathematical results are checked separately. The simplified modes
// here preserve the seeds and random draws of the exploratory runs.
#include <bits/stdc++.h>
using namespace std;
using Set = vector<int>;
struct Edge { int k, x[4]; };

int main(int argc, char** argv) {
    if (argc<3) {
        cerr<<"usage: find MODE iterations [min_prefix initial_witness]\n";
        return 2;
    }
    string mode=argv[1];
    bool simple=mode=="simple", islands=mode=="islands", hints=mode=="hints";
    assert(simple || islands || hints || mode=="warm");
    int n,m;
    cin>>n>>m;
    vector<string> v(n);
    for(auto &s:v) cin>>s;
    vector<Edge> edges(m);
    vector<vector<int>> adj(n);
    for(int i=0;i<m;i++) {
        auto &e=edges[i];
        cin>>e.k;
        for(int j=0;j<e.k;j++) {
            cin>>e.x[j];
            adj[e.x[j]].push_back(i);
        }
    }
    Set flag(n), best(n), result(n);
    vector<int> c(m),bad(n);
    int record=0, high=0;
    vector<Set> pool;
    mt19937 gen(islands?871:n);
    struct Elite { Set w; int size; };
    vector<Elite> elite;
    auto parent = [&]() -> const Set& {
        if(elite.empty()) return best;
        int id=gen()%elite.size();
        for(int j=gen()%6;j>0;j--) {
            int k=gen()%elite.size();
            if(elite[k].size>elite[id].size) id=k;
        }
        return elite[id].w;
    };
    if(hints) {
        assert(argc==5);
        ifstream seed(argv[4]);
        string s;
        while(seed>>s) {
            int i=find(v.begin(),v.end(),s)-v.begin();
            assert(i<n && !best[i]);
            best[i]=1;
            record++;
        }
        pool.push_back(best);
    }
    int top=n, bottom=hints?atoi(argv[3]):n;
    for(;n>=bottom;--n) {
        int goal=record;
        if(n<top) {
            record-=best[n];
            best[n]=0;
            for(auto &w:pool) w[n]=0;
        }
        for(int it=0;it<atoi(argv[2]);it++) {
            if(n<top && record>=goal && it>10) break;
            if(islands && it%2000==0) {
                elite.clear();
                fill(best.begin(),best.end(),0);
                record=0;
            }
            fill(c.begin(),c.end(),0);
            fill(flag.begin(),flag.end(),0);
            fill(bad.begin(),bad.end(),0);
            int size=0;
            // bad[i] counts edges at i all of whose other members are in.
            auto flip=[&](int i) {
                int d=flag[i]?-1:1;
                flag[i]+=d;
                size+=d;
                for(int j:adj[i]) {
                    auto &e=edges[j];
                    c[j]+=d;
                    int r=e.k-c[j]-(d<0);
                    if(r>1) continue;
                    for(int h=0;h<e.k;h++) {
                        int a=e.x[h];
                        if(a!=i && flag[a]==1-r) bad[a]+=d;
                    }
                }
            };
            int length=n,left=0;
            double temp=5.6;
            if(simple) {
                if(it%4 && record) for(int i=0;i<n;i++) if(best[i]) flip(i);
                temp=it%4?3.6:5.7;
            } else if(islands && it%12 && record) {
                auto &first=parent();
                if(gen()%10) {
                    length=min<int>(n,18+gen()%(n*2/3));
                    left=gen()%(n-length+1);
                    if(gen()%4==0) left=gen()%2?0:n-length;
                }
                int cut=gen()%(length+1)+left;
                auto &other=gen()%4==0?first:parent();
                int stop=left+length;
                if(gen()%2) cut=left;
                if(gen()%2) stop=n;
                for(int i=0;i<n;i++) if((i<cut||i>=stop?first:other)[i]) flip(i);
                temp=1.5+gen()%37*.1;
            } else if(!islands && it%16 && record) {
                auto &first=gen()%5?best:pool[gen()%pool.size()];
                if(gen()%6) {
                    length=min<int>(n,30+gen()%(n*3/4));
                    left=gen()%(n-length+1);
                }
                int cut=gen()%(length+1)+left;
                auto &other=gen()%2?first:pool[gen()%pool.size()];
                for(int i=0;i<n;i++) if((i<cut||i>=left+length?first:other)[i]) flip(i);
                temp=1.0+gen()%46*.1;
            }
            // Reward one vertex by 10 and penalize one conflict by 12.
            for(int k=0;k<130;k++) {
                unsigned p[200];
                for(int j=0;j<200;j++)
                    p[j]=(unsigned)(4294967295.*exp(-j/(.15+temp*(130-k)/130.)));
                for(int t=0;t<(simple?4:3)*length;t++) {
                    int i=left+((uint64_t(gen())*length)>>32);
                    int cost=(flag[i]?1:-1)*(10-12*bad[i]);
                    if(cost<=0 || (cost<200 && gen()<p[cost])) flip(i);
                }
            }
            for(int i=0;i<n;i++) if(flag[i] && bad[i]) flip(i);
            for(int i=0;i<n;i++) if(!flag[i] && !bad[i]) flip(i);
            if(islands && size>=record-2) {
                bool add=true;
                if(size>=159) for(auto &e:elite) if(e.w==flag) add=false;
                if(add) {
                    if(elite.size()<200) elite.push_back({flag,size});
                    else {
                        int pos=gen()%elite.size();
                        for(int i=0;i<3;i++) {
                            int j=gen()%elite.size();
                            if(elite[j].size<elite[pos].size) pos=j;
                        }
                        if(size>=elite[pos].size || gen()%16==0) elite[pos]={flag,size};
                    }
                }
            } else if(!islands && !simple && size>=record-1) {
                if(pool.size()<80) pool.push_back(flag);
                else pool[gen()%pool.size()]=flag;
            }
            if(size>=record) { record=size; best=flag; }
            if(size>high) { high=size; result=flag; }
            if(islands && high>=160) break;
        }
        if(hints) {
            cout<<n<<" "<<record<<" ";
            for(int i=0;i<n;i++) cout<<best[i];
            cout<<endl;
        }
    }
    if(!hints) {
        for(int i=0;i<top;i++) if(result[i]) cout<<v[i]<<' ';
        cout<<'\n';
    }
}
