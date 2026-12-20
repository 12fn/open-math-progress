// Standalone producer. Assign mirror pairs to reach each high lag.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Run {
    int n, end;
    int a[100]{}, b[100]{};
    unsigned long long visits[100]{};
    vector<string> solutions;
    int qb(int i) const {
        if (i==0 || i==n) return end;
        return (n%2 || i%2) ? -end : end;
    }
    int qa(int i) const { return i==0 ? ((n%2)?end:-end) : -qb(i); }
    string word(int* v, int len) {
        string s;
        for(int i=0;i<len;++i) s.push_back(v[i]==1?'+':'-');
        return s;
    }
    // Interior levels of the even tree. Separate off the four fresh terms
    // in the *paired* sum and tabulate just their possible completions.
    struct Option { int x,y,u,v; };
    vector<Option> options[9];
    void build_table() {
        for(int x:{-1,1}) for(int y:{-1,1})
        for(int u:{-1,1}) for(int v:{-1,1})
            options[4+x-y-u+v].push_back({x,y,u,v});
    }
    void interior(int t) {
        int h=t/2;
        int r=(h%2 ? -1 : 1);
        for(int j=2;j<h;++j) r+=(j%2?-1:1)*b[j]*b[t-j];
        for(int j=2;j<h-1;++j) r-=(j%2?-1:1)*a[j]*a[t-2-j];
        if (r < -4 || r > 4) return;
        for(auto [x,y,u,v]:options[r+4]) {
            b[t-1]=x; b[n-t+1]=-end*x;
            b[t]=y; b[n-t]=end*y;
            a[t-3]=u*a[1]; a[n-t+1]=end*a[t-3];
            a[t-2]=v; a[n-t]=-end*v;
            visit(t+2);
        }
    }
    // At step t impose lag n-t. For even n, skip odd lags.
    void visit(int t) {
        ++visits[t];
        if (t==n) {
            solutions.push_back(word(a,n-1)+" "+word(b,n+1)); return;
        }
#ifndef LITERAL
        if(n%2==0 && t>=6 && 2*t<=n) { interior(t); return; }
#endif
        int stride=n%2?1:2;
        int *left[4],*right[4],sign[4],cnt=0;
        for(int i=max(2,t-stride+1);i<=t;++i){
            if(i<=n-i) {
                left[cnt]=b+i; right[cnt]=b+n-i; sign[cnt++]=qb(i);
            }
            if(i>=3 && i-2<=n-i){
                left[cnt]=a+i-2; right[cnt]=a+n-i; sign[cnt++]=qa(i-2);
            }
        }
        if(n==4) { // a[1] never enters an even positive lag
            left[cnt]=right[cnt]=a+1; sign[cnt++]=1;
        }
        for(int mask=0;mask<(1<<cnt);++mask) {
            for(int j=0;j<cnt;++j) {
                *left[j]=(mask>>j&1)?-1:1;
                *right[j]=sign[j]*(*left[j]);
            }
            int sum=0;
            for(int j=0;j<=t;j++) sum+=b[j]*b[n-t+j];
            for(int j=0;j<=t-2;j++) sum+=a[j]*a[n-t+j];
            if(sum==0) visit(t+stride);
        }
    }
    void execute(int length) {
        build_table();
        n=length/2;
        cout<<"M "<<length<<'\n';
        for(end=-1;end<=1;end+=2) {
            if(n%2==0 && qb(n/2)!=1) continue;
            fill_n(visits,100,0);
            a[0]=b[0]=b[1]=1;
            b[n]=end; b[n-1]=qb(1); a[n-2]=qa(0);
            visit(2);
            cout<<"tree "<<end;
            for(int t=2;t<=n;t+=n%2?1:2) cout<<' '<<visits[t];
            cout<<'\n';
        }
        sort(solutions.begin(),solutions.end());
        cout<<"solutions "<<solutions.size()<<'\n';
        for(auto& s:solutions) cout<<s<<'\n';
    }
};
int main(int argc,char** argv) {
    for(int i=1;i<argc;++i) {
        int M=atoi(argv[i]);
        if(M<6 || M>180 || M%2) return 1;
        Run{}.execute(M);
        cout.flush();
    }
}
