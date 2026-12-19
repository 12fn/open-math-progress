// Optional parallel driver for check_upper.cpp, single-block certificates.
// Each k is checked with all its smaller bounds as hypotheses.
// Acceptance requires all k, so strong induction proves all of the bounds.
#define SIDON_CHECKER_LIBRARY
#include "check_upper.cpp"
#include <atomic>
#include <future>
#include <cstdlib>

int main(int argc,char **argv) try {
    require(argc==4, "usage: check_parallel n U certificate");
    int n=stoi(argv[1]), upper=stoi(argv[2]);
    const auto v=universe(n);
    const int N=v.size();
    ifstream file(argv[3]);
    vector<int> b{0};
    for (int i=1;i<=N;++i) {
        int r;
        require(bool(file>>r),"missing or invalid entry");
        int prev=int(b.size())-1;
        require(r==prev || r==prev+1,"bad prefix increment");
        if (r>prev) b.push_back(i);
    }
    string extra;
    require(!(file>>extra) && file.eof(),"trailing data");
    require(int(b.size())-1==upper,"wrong final entry");
    b.push_back(N+1);

    const int jobs=getenv("SIDON_JOBS") ? stoi(getenv("SIDON_JOBS")) : 4;
    require(1<=jobs && jobs<=4, "SIDON_JOBS must be 1 to 4");
    atomic<int> next{1};
    vector<future<int>> workers;
    for (int w=0;w<jobs;++w)
        workers.emplace_back(async(launch::async,[&] {
            Verifier local(v);
            int passed=0;
            for (;;) {
                int k=next.fetch_add(1);
                if (k>upper+1) return passed;
                local.bound.assign(b.cbegin(),b.cbegin()+k);
                try { local.step(b[k]); }
                catch (...) {
                    // Only stop issuing steps when the whole check will fail.
                    next.store(upper+2);
                    throw;
                }
                ++passed;
            }
        }));
    int count=0;
    for (auto &worker:workers) count+=worker.get();
    require(count==upper+1,"incomplete replay");
    cout<<"OK n="<<n<<" universe="<<N<<" upper="<<upper<<" steps="<<count<<endl;
} catch (const exception &e) {
    cerr<<"REJECT: "<<e.what()<<endl; return 1;
}
