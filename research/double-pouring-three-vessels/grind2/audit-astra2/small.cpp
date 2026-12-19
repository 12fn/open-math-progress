// Search to a zero directly. Enumerate partitions in increasing order of
// their least part and propagate reachability layers on the entire graph.
#include <bits/stdc++.h>
using namespace std;
using State=array<int,3>;
State move_pair(State s,int i){
    int j=(i+1)%3;
    if(s[i]>s[j])swap(i,j);
    s[j]-=s[i]; s[i]*=2;
    sort(s.begin(),s.end());
    return s;
}
bool reaches(State s,int budget){
    if(!s[0])return true;
    if(!budget)return false;
    if(s[0]==s[1]||s[1]==s[2])return true;
    if(budget==1)return false;
    for(int i=0;i<3;i++)if(reaches(move_pair(s,i),budget-1))return true;
    return false;
}
bool safe(int M,int n,int a,int b){
    State s={a,b,n-a-b};sort(s.begin(),s.end());assert(s[0]>0);
    return !reaches(s,M+1);
}
void graph(){
    long long total=0;
    int maxsum[9]={};
    for(int n=1;n<=640;n++){
        vector<int> index;
        vector<State> part;
        for(int a=0;3*a<=n;a++){
            index.push_back(int(part.size())-a);
            for(int b=a;2*b<=n-a;b++)part.push_back({a,b,n-a-b});
        }
        vector<State> edges(part.size());
        vector<bool> z(part.size());
        for(size_t i=0;i<part.size();i++){
            z[i]=!part[i][0];
            for(int r=0;r<3;r++){
                auto t=move_pair(part[i],r);
                int l=index[t[0]]+t[1];
                assert(t==part.at(l));
                edges[i][r]=l;
            }
        }
        for(int N=1;N<=8;N++){
            auto next=z;
            for(size_t i=0;i<part.size();i++)for(int j:edges[i])if(z[j])next[i]=true;
            z.swap(next);
            bool all=find(z.begin(),z.end(),false)==z.end();
            if(all)maxsum[N]=n;
            assert(n!=(5<<(N-1))||all);
        }
        total+=part.size();
    }
    for(int N=1;N<=8;N++)assert(maxsum[N]==(5<<(N-1)));
    cout<<"Full sums 1..640, "<<total<<" unordered states, maxima in this range correct for N=1..8\n";
}
int main(){
    graph();
    ifstream input("../small.txt");
    int count=0,prop=0,hand=0,band=0,miss=0;
    for(int m=0;m<=11;m++){
        int u=1<<m,local=0;
        set<int> residual;
        for(int j=1;j<=m;j++){
            int k=m-j;
            if(k%4!=2)continue;
            for(int d=1;(d<<(k+1))<6*u;d++)residual.insert((d<<(k+1))+(1<<j));
        }
        for(int n=5*u+1;5*n<28*u;n++){
            band++;
            bool fail=!safe(m,n,1,2*n/5);
            assert(fail==bool(residual.count(n)));
            if(fail){
                int r,a,b;assert(input>>r>>a>>b);assert(n==r&&safe(m,n,a,b));local++;
            }else if(m>=3&&n%16==8){
                miss++;assert(m==4&&n==88&&safe(m,n,1,35));
            }
            if(m>=5&&n%24==0){
                int b=2*n/5,r=(n/3-u/2)%3==1?2:1;
                while(b%3!=r)b--;
                assert(safe(m,n,3,b)&&fail);hand++;
            }
            if(m>=3&&4*n>21*u&&(n-2*u)%3==0&&n%5&&(n-u)%5){
                int b=n/3;while((3*b-n)%5)b--;
                assert(safe(m,n,5,b));prop++;
            }
        }
        count+=local;
        cout<<"M "<<m<<" residual "<<local<<"\n";
    }
    string extra;assert(!(input>>extra));assert(count==307&&miss==1);
    cout<<"band "<<band<<" residual "<<count<<" 88 passed, Prop 3 "<<prop<<" multiples of 24 "<<hand<<"\n";
}
