// Standalone C++17 verifier. No code or tables imported from the generator.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Cache = array<int,5>;  // three dedicated slots, two physical companion slots
using Costs = array<int,4>;
constexpr int N=503762;
void require(bool p, const char* reason, int row=-1) {
    if(!p) {
        cerr << "REJECT " << reason;
        if(row>=0) cerr << " at record " << row+1;
        cerr << '\n';
        exit(1);
    }
}
int hole(Cache c) {
    for(int p=0;p<6;p++)
        if(find(c.begin(),c.end(),p)==c.end()) return p;
    abort();
}
// The coordinate convention of the certificate, pages 0,1 of type 0, etc.
int indexOf(Cache c) {
    return 8*(hole(c)/2) + 4*(c[2]%2) + 2*(c[1]%2) + c[0]%2;
}
int hamming(Cache a,Cache b) {
    int r=0;
    for(int i=0;i<5;i++) r+=a[i]!=b[i];
    return r;
}
struct Edges {int d; array<int,3> succ;};
int main(int argc,char**argv) {
    require(argc==2,"expected certificate path");
    ifstream in(argv[1]);
    vector<string> word(N);
    vector<Costs> H(N);
    unordered_map<string,int> lookup;
    for(int i=0;i<N;i++) {
        string &x=word[i];
        require(bool(in>>x) && x.size()==24 && x.find_first_not_of("012345")==string::npos &&
                x.find('0')!=string::npos,"invalid vector",i);
        require(lookup.emplace(x,i).second,"duplicate vector",i);
        for(int& h:H[i]) require(bool(in>>h) && h>=0 && h<10000,"potential range",i);
    }
    in>>ws;
    require(in.eof() && !in.bad(),"extra data or read error");
    require(word[0]==string(24,'0') && H[0]==Costs{},"initial state");

    // Generate all placements by permuting the pages, with the hole last.
    array<int,6> z={0,1,2,3,4,5};
    Cache cfg[24];
    int seen[24]={};
    do {
        if(z[0]/2!=0 || z[1]/2!=1 || z[2]/2!=2 || z[3]>z[4]) continue;
        Cache c; copy_n(z.begin(),5,c.begin());
        int k=indexOf(c);
        cfg[k]=c; seen[k]++;
    } while(next_permutation(z.begin(),z.end()));
    for(int k:seen) require(k==1,"placement indexing");
    int cost[24][24];
    for(int i=0;i<24;i++) for(int j=0;j<24;j++) {
        Cache c=cfg[j]; swap(c[3],c[4]);
        cost[i][j]=min(hamming(cfg[i],cfg[j]),hamming(cfg[i],c));
    }
    // For each eviction, enumerate all page names carrying the resulting
    // online cache back to the reference placement, ignoring shared order.
    const Cache start={0,2,4,3,5};
    using Map=array<int,24>;
    vector<Map> maps[3];
    for(int a=0;a<3;a++) {
        Cache after=start; after[array<int,3>{0,3,4}[a]]=1;
        do {
            bool valid=z[hole(after)]==1;
            for(int i=0;i<3;i++)
                valid &= z[2*i]/2==z[2*i+1]/2 && z[after[i]]%2==0;
            if(!valid) continue;
            Map perm;
            for(int i=0;i<24;i++) {
                Cache c=cfg[i],b;
                for(int u=0;u<3;u++) b[z[c[u]]/2]=z[c[u]];
                b[3]=z[c[3]]; b[4]=z[c[4]];
                perm[i]=indexOf(b);
            }
            maps[a].push_back(perm);
        } while(next_permutation(z.begin(),z.end()));
        require(maps[a].size()==2,"relabelings");
    }
    vector<Edges> graph(N);
    const Costs num={87,9,19,5}, den={20,2,4,1};
    int reached=1;
    for(int i=0;i<N;i++) {
        require(i<reached,"unreachable entry",i);
        const string& x=word[i];
        int work[24];
        int value=0, excess=0;
        for(int s=0;s<5;s++) {
            int best=99;
            for(int j=0;j<24;j++) {
                int r=hole(cfg[j]);
                if(s<3 ? r==start[s] : r/2==start[s]/2)
                    best=min(best,x[j]-'0');
            }
            require(best<=(s<3 ? 2 : 1),"slot range",i);
            value+=best;
            excess+=(best==2);
        }
        require(H[i][3]==max(0,value-1),"slot formula",i);
        for(int q=0;q<4;q++) {
            int one=num[q]-den[q]*(6-value+excess);
            int two=2*num[q]-den[q]*(11-value);
            require(H[i][q]==max({0,one,two}),"two-increment formula",i);
        }
        for(int j=0;j<24;j++) {
            work[j]=99;
            for(int k=0;k<24;k++) if(hole(cfg[k])!=1)
                work[j]=min(work[j],int(x[k]-'0')+cost[k][j]);
        }
        int d=graph[i].d=*min_element(work,work+24);
        for(int a=0;a<3;a++) {
            string successor(24,'~');
            for(const Map& m:maps[a]) {
                string y(24,'?');
                for(int j=0;j<24;j++) y[m[j]]=char('0'+work[j]-d);
                successor=min(successor,y);
            }
            auto it=lookup.find(successor);
            require(it!=lookup.end(),"not closed",i);
            int j=graph[i].succ[a]=it->second;
            require(j<=reached,"discovery order",i);
            if(j==reached) reached++;
            for(int q=0;q<4;q++)
                require(H[i][q]+den[q]>=H[j][q]+num[q]*d,"edge inequality",i);
        }
    }
    // Witness that the zero coordinates alone do not determine the least H.
    for(int j=0;j<24;j++)
        require((word[347][j]=='0')==(word[362][j]=='0'),"zero supports");
    require(H[347][3]==2 && H[362][3]==3,"zero-support witness");
    // Additional reproducibility check of the reported pass counts.
    for(int q=0;q<4;q++) {
        vector<int> h(N,0);
        for(int pass=1;pass<=6;pass++) {
            bool changed=false;
            for(int i=N-1;i>=0;i--) {
                int before=h[i], want=before;
                for(int j:graph[i].succ)
                    want=max(want,h[j]+num[q]*graph[i].d-den[q]);
                require(want<=H[i][q],"pass exceeded potential",i);
                h[i]=want;
                changed |= want!=before;
            }
            require(changed==(pass<6),"pass count");
        }
        for(int i=0;i<N;i++) require(h[i]==H[i][q],"different potential",i);
    }
    cout << "PASS " << reached << " states, " << 3*reached
         << " edges, 4 ratios, 6 passes each, slot formula verified\n";
}
