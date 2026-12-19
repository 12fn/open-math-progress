// Additional replay using only the audit solver's sum-collision / cover code.
// core.hpp is generated from cover.cpp by omitting its command-line main.
#include "core.hpp"
#include <omp.h>
#include <sstream>

int main(int argc, char** argv) {
    ensure(argc==3);
    ifstream list(argv[1]), table(argv[2]);
    vector<U> a;
    for(U x;list>>x;) a.push_back(x);
    ensure(list.eof() && !a.empty() && a.size()<1000);
    int N=int(a.size());
    auto f=collisions(a);
    // No reduction or exchange here: every prefix must retain its actual indices.
    Solver base(N,f);
    vector<int> work;
    for(int m=1;m<=N;m++) {
        int r;
        ensure(bool(table>>r));
        int cost=m-r;
        ensure(cost==base.dp[m-1] || cost==base.dp[m-1]+1);
        base.dp[m]=cost;
        if(cost>base.dp[m-1]) work.push_back(m);
    }
    string extra;
    ensure(!(table>>extra) && table.eof());
    // Each nontrivial implication needs to exclude keeping m-1 with
    // only dp[m-1] deletions. branch(m-1,...) can read at most dp[m-1].
    vector<U> per(N+1);
    auto start=Clock::now();
    cout<<"table "<<argv[2]<<" universe "<<N<<" edges "<<f.size()<<" increases "<<work.size()<<endl;
    #pragma omp parallel
    {
        Solver s=base;
        #pragma omp for schedule(dynamic,1)
        for(int i=0;i<(int)work.size();i++) {
            int m=work[i],x=m-1;
            s.nodes=0;
            auto t=Clock::now();
            bool found=s.branch(x,s.dp[x],bit(x),s.rule[x].apply(0));
            ensure(!found);
            per[m]=s.nodes;
            #pragma omp critical
            cout<<"m "<<m<<" cost "<<s.dp[m]<<" nodes "<<s.nodes
                <<" sec "<<chrono::duration<double>(Clock::now()-t).count()
                <<" total "<<chrono::duration<double>(Clock::now()-start).count()<<endl;
        }
    }
    U total=0;
    for(int m=1;m<=N;m++) {
        ensure((per[m]>0)==(base.dp[m]>base.dp[m-1]));
        total+=per[m];
    }
    cout<<"PROVED input "<<argv[1]<<" min_delete_at_least "<<base.dp[N]<<" max_keep_at_most "<<N-base.dp[N]
        <<" nodes "<<total<<endl;
}
