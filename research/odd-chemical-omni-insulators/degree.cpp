// Standalone checker for the order-independent trivalent vertex bound.
// Each input line is a cubic kernel certified separately by mass.py.
#include <bits/stdc++.h>
using namespace std;
void need(bool ok){if(!ok)throw runtime_error("bad input or surviving configuration");}
int k,m,a[18],b[18];
using Matrix=int[24][24];
long long masks,compressed,full;
bool invertible(const Matrix &A,int n,int skip){
    long long t[24][24];
    int h=0;
    for(int i=0;i<n;i++)if(i!=skip){
        int v=0;
        for(int j=0;j<n;j++)if(j!=skip)t[h][v++]=A[i][j];
        ++h;
    }
    long long d=1;
    for(int i=0;i<h;i++){
        int u=i;
        while(u<h&&!t[u][i])++u;
        if(u==h)return false;
        if(u!=i)for(int j=i;j<h;j++)swap(t[i][j],t[u][j]);
        long long p=t[i][i];
        for(int x=i+1;x<h;x++)for(int y=i+1;y<h;y++)
            t[x][y]=(t[x][y]*p-t[x][i]*t[i][y])/d;
        d=p;
    }
    return true;
}
void link(Matrix &M,int u,int v,int w){M[u][v]+=w;M[v][u]+=w;}
struct Union{
 int c[12];
 Union(){iota(c,c+k,0);}
 bool join(int x,int y){
    int i=c[x],j=c[y];
    if(i==j)return false;
    for(int u=0;u<k;u++)if(c[u]==j)c[u]=i;
    return true;
 }
};
void inspect(int mask){
    int r=__builtin_popcount(mask),d=k-r;
    if(d<3||r%2==0)return;
    ++masks;
    Union blocks;
    int extra[12]={},cyc=0;
    for(int j=0;j<m;j++)if(mask>>j&1){
        if(!blocks.join(a[j],b[j]))cyc|=1<<j;
    }
    for(int j=0;j<m;j++)if(cyc>>j&1)
        if(++extra[blocks.c[a[j]]]>1)return;
    int id[12],s=0;
    for(int i=0;i<k;i++)if(blocks.c[i]==i)id[i]=extra[i]?-1:s++;
    need(s==d);
    for(int i=0;i<k;i++)id[i]=id[blocks.c[i]];
    int freeEdges[18],nf=0;
    Union trees=blocks;
    Matrix C={};
    for(int j=0;j<m;j++)if(!(mask>>j&1)){
        if(!trees.join(a[j],b[j]))freeEdges[nf++]=j;
        int x=id[a[j]],y=id[b[j]];
        if(x>=0&&y>=0)link(C,x,y,1);
    }
    // C mod 2 is common to all sign assignments.
    unsigned bas[12]={};
    int rank=0;
    for(int i=0;i<d;i++){
        unsigned row=0;
        for(int j=0;j<d;j++)row|=(C[i][j]&1)<<j;
        while(row){
            int j=__builtin_ctz(row);
            if(!bas[j]){bas[j]=row;rank++;break;}
            row^=bas[j];
        }
    }
    if(rank>d-3)return;
    int neg=0;
    for(int u=0;u<(1<<nf);u++){
        if(u){
            int j=freeEdges[__builtin_ctz(u)];
            neg^=1<<j;
            int x=id[a[j]],y=id[b[j]];
            if(x>=0&&y>=0)link(C,x,y,neg>>j&1?-2:2);
        }
        ++compressed;
        if(invertible(C,d,0)||!invertible(C,d,-1))continue;
        bool bad=false;
        for(int i=1;i<d;i++)if(invertible(C,d,i)){bad=true;break;}
        if(bad)continue;
        ++full;
        Matrix A={};int n=k;
        for(int j=0;j<m;j++){
            if(mask>>j&1){
                link(A,a[j],n,1);
                link(A,b[j],n,cyc>>j&1?1:-1);
                n++;
            }else link(A,a[j],b[j],neg>>j&1?-1:1);
        }
        for(int i=k;i<n;i++)if(invertible(A,n,i)){bad=true;break;}
        if(!bad){
            cerr<<k<<" "<<mask<<" "<<neg<<endl;
            need(false);
        }
    }
}
int main(int argc,char**argv){
    need(argc==2);
    k=stoi(argv[1]);need(k>=2&&k<=12&&k%2==0);m=k*3/2;
    string line;
    while(getline(cin,line)){
        need(line.size()==2*m);
        for(int i=0;i<m;i++){
            a[i]=line[2*i]-65;b[i]=line[2*i+1]-65;
            need(0<=a[i]&&a[i]<b[i]&&b[i]<k);
        }
        for(int u=1;u<(1<<m);u++)inspect(u);
    }
    need(cin.eof());
    cout<<k<<" "<<masks<<" "<<compressed<<" "<<full<<endl;
}
