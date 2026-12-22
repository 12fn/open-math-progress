// Independent exhaustive verifier for subdivisions of one cubic order.
#include <bits/stdc++.h>
using namespace std;
void need(bool b){if(!b)throw runtime_error("invalid input or counterexample");}
int k,m,limit,n;
using W=uint32_t;
W g[24];
long long total[24],pass2[24],exact[24];
bool highrank(){
 W basis[24]={};
 int loss=0;
 for(int i=0;i<n;i++){
    W x=g[i];
    while(x){
        int j=__builtin_ctz(x);
        if(!basis[j]){basis[j]=x;break;}
        x^=basis[j];
    }
    if(!x&&++loss>=2)return false;
 }
 return true;
}
// rank over F3 via disjoint bit masks for 1,-1. Ignore row/column skip.
bool invertible3(int skip){
 W P[24]={},M[24];
 for(int i=0;i<n;i++)if(i!=skip){
    W a=g[i]&~(1u<<skip),b=0;
    while(true){
        if(!(a|b))return false;
        W low=(a|b)&-(a|b);
        int j=__builtin_ctz(low);
        if(!P[j]){
            if(low&b)swap(a,b);
            P[j]=a;M[j]=b;break;
        }
        W c=M[j],d=P[j];if(low&b)swap(c,d);
        W zero=~(a|b),other=~(c|d);
        W pos=(a&other)|(zero&c)|(b&d);
        b=(b&other)|(zero&d)|(a&c);
        a=pos;
    }
 }
 return true;
}
bool nonsingular(int skip){
 // Strip pendant row-column pairs before dense exact elimination.
 W mask=(1u<<n)-1;
 if(skip>=0)mask^=1u<<skip;
 for(W todo=mask;todo;){
    int i=__builtin_ctz(todo);todo&=todo-1;
    W x=g[i]&mask;
    if(!x)return false;
    if((x&(x-1))==0){
       mask^=x|(1u<<i);
       todo=(todo|g[__builtin_ctz(x)])&mask;
    }
 }
 long long A[24][24];
 int r=0;
 for(int i=0;i<n;i++)if(mask>>i&1){
    int c=0;
    for(int j=0;j<n;j++)if(mask>>j&1)A[r][c++]=(g[i]>>j)&1;
    r++;
 }
 long long q=1;
 for(int i=0;i<r;i++){
    int t=i;
    while(t<r&&!A[t][i])t++;
    if(t==r)return false;
    if(i!=t)for(int j=i;j<r;j++)swap(A[i][j],A[t][j]);
    for(int u=i+1;u<r;u++)for(int v=i+1;v<r;v++)
        A[u][v]=(A[u][v]*A[i][i]-A[u][i]*A[i][v])/q;
    q=A[i][i];
 }
 return true;
}
int L[33],R[33],s[33];
void test(){
 total[n]++;
 if(highrank())return;
 pass2[n]++;
 for(int i=0;i<3;i++)if(invertible3(i))return;
 exact[n]++;
 if(nonsingular(n-1)||!nonsingular(-1))return;
 for(int i=0;i<n;i++)if(nonsingular(i))return;
 for(int i=0;i<n;i++)cerr<<g[i]<<" ";
 cerr<<endl;
 need(false);
}
void edge(int i,int j){g[i]^=1u<<j;g[j]^=1u<<i;}
void rec(int i,int used){
 if(i==m){n=used;if(n%2)test();return;}
 bool same=i&&L[i]==L[i-1]&&R[i]==R[i-1];
 int start=same?max(1,s[i-1]):0;
 int a=L[i],b=R[i];
 int left=limit-used;
 // If i ends a parallel class, removing 4 internal vertices is safe
 // whenever the replacement is not parallel to an unsubdivided edge.
 int cap=same?4:3;
 for(int j=0;j<=min(cap,left);j++){
    int end=j?used+j-1:a;
    if(j>=start){
        s[i]=j;edge(end,b);rec(i+1,used+j);edge(end,b);
    }
    if(j<min(cap,left))edge(end,used+j);
 }
 for(int j=0;j<min(cap,left);j++)edge(j?used+j-1:a,used+j);
}
int main(int argc,char**argv){
 need(argc==3);k=stoi(argv[1]);limit=stoi(argv[2]);m=k*3/2;
 need(k>=2&&k%2==0&&k<limit&&limit<=21);
 string line;
 while(getline(cin,line)){
    need(line.size()==2*m);
    vector<pair<int,int>> es;
    for(int i=0;i<m;i++){
        int a=line[2*i]-65,b=line[2*i+1]-65;
        need(0<=a&&a<b&&b<k);es.push_back({a,b});
    }
    sort(es.begin(),es.end());
    for(int i=0;i<m;i++)tie(L[i],R[i])=es[i];
    rec(0,k);
 }
 need(cin.eof());
 for(int i=k+1;i<=limit;i+=2)cout<<k<<" "<<i<<" "<<total[i]<<" "<<pass2[i]<<" "<<exact[i]<<endl;
}
