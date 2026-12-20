// Standalone audit. No use of the search program, ray masks, or board bit encodings.
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
using namespace std;

void require(bool b, const string &reason) {
    if (!b) { cerr << "rejected: " << reason << '\n'; exit(1); }
}
using Profile = array<int,5>;
using Table = map<Profile,long long>;

struct Line {
    int first = 7, last = -1;
    void put(int r) { if(r<first) first=r; if(r>last) last=r; }
    int seen(int r) const { return (first<r)+(last>r); }
};

struct Walk {
    Line sum[13], diff[13];
    int row[25], col[25], n=0;
    bool occupied[25];
    Table counts;

    void visit(int i) {
        if (i==n) {
            Profile h{};
            for (int j=0; j<n; ++j) if (!occupied[j]) {
                int r=row[j], c=col[j];
                ++h[sum[r+c].seen(r) + diff[r-c+6].seen(r)];
            }
            ++counts[h];
            return;
        }
        occupied[i]=false;
        visit(i+1);
        occupied[i]=true;
        int r=row[i], c=col[i];
        Line &a=sum[r+c], &b=diff[r-c+6];
        Line oldA=a, oldB=b;
        a.put(r); b.put(r);
        visit(i+1);
        a=oldA; b=oldB;
    }

    void audit(int p, istream &cert) {
        for (int c=0; c<7; ++c) for (int r=0; r<7; ++r) if ((r+c)%2==p) {
            row[n]=r; col[n]=c;
            ++n;
        }
        require(n==25-p,"class size");
        visit(0);
        long long total=0;
        for (const auto &entry : counts) {
            const auto &h=entry.first;
            ostringstream expected;
            expected << p;
            int k=n;
            for (int x : h) { expected << ' ' << x; k-=x; }
            expected << ' ' << entry.second;
            string line;
            require(getline(cert,line) && line==expected.str(),
                    "census mismatch, expected " + expected.str());
            total+=entry.second;
            // Also verify the small inequalities used for a shorter lower bound.
            int w=h[3]+2*h[4];
            constexpr int bound[2][11]={{0,0,0,1,2,4,6,9,12,16,19},
                                        {0,0,0,1,2,4,8,10,12,16,18}};
            if(k<=10) require(w<=bound[p][k],"weight bound");
            if(k<=3) require(h[0]+h[1]>=15,"low attacks");
            if(p==0 && k==10 && w==19) require(h[0]==0 && h[4]>=7,"even exception");
            if(p==1 && k==4 && w==2 && h[4]==0) require(h[0]!=7,"odd exception");
        }
        require(total==(1LL<<n),"total multiplicity");
        cout << "parity " << p << ": " << counts.size() << " profiles of " << total << " subsets\n";
    }
};

void witness(istream &cert) {
    string b[7], extra;
    int k=0;
    for (string &s:b) {
        require(getline(cert,s) && s.size()==7 && s.find_first_not_of(".B")==string::npos,"board format");
        for (char x:s) k+=x=='B';
    }
    require(!getline(cert,extra) && cert.eof() && !cert.bad(),"trailing data or I/O error");
    require(k==19,"bishop count");
    Profile h{};
    for(int r=0;r<7;r++) {
        for(int c=0;c<7;c++) {
            if(b[r][c]=='B') { cout << 'B'; continue; }
            int a=0;
            for(int dr : {-1,1}) for(int dc : {-1,1}) {
                for(int i=r+dr,j=c+dc; i>=0 && i<7 && j>=0 && j<7; i+=dr,j+=dc)
                    if(b[i][j]=='B') { ++a; break; }
            }
            ++h[a];
            cout << a;
        }
        cout << '\n';
    }
    require(h==Profile{6,6,6,6,6},"unbalanced witness");
}

int main(int argc,char **argv) {
    require(argc==2,"usage: verify CERTIFICATE");
    ifstream cert(argv[1]);
    require(cert.good(),"cannot open certificate");
    Walk even, odd;
    even.audit(0,cert);
    odd.audit(1,cert);
    witness(cert);
    // Cartesian product, no dictionary lookup for complements.
    long long pairs[10]{}, boards[10]{};
    for (const auto &a : even.counts) for (const auto &b : odd.counts) {
        int t=a.first[0]+b.first[0];
        bool balanced=true;
        for(int i=1;i<=4;i++) if(a.first[i]+b.first[i]!=t) balanced=false;
        if(balanced && t>=6) {
            require(t<=9,"frequency out of range");
            ++pairs[t];
            boards[t]+=a.second*b.second;
        }
    }
    for(int t=9;t>=6;--t) {
        cout << "t=" << t << " pairs=" << pairs[t] << " boards=" << boards[t] << '\n';
        require(pairs[t]==(t==6?56:0) && boards[t]==(t==6?904616:0),"claimed result");
    }
    cout << "accepted\n";
}
