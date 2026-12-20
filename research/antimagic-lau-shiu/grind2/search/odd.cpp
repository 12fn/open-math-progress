#include <algorithm>
#include <cmath>
#include <iostream>
#include <vector>
#include <random>
#include <numeric>
using namespace std;
using V=vector<int>;
mt19937 gen;
int r(int x){return gen()%x;}
int b,m,a,k,L,n,g,q,p,tw,M,divi;
V mac, val, target, err, from1,to1, partner,which;
vector<V> blocks;
int row(int i){
    int l=i%p;
    return (i/p)*M+(l<b?l:((l-b)%(2*b)));
}
int other(int i){
    int l=i%p;
    return (i/p)*M+(l<b?b+l:2*b+(l-b)/(2*b));
}
int diff(int i,int j){
    int u=from1[i],v=from1[j],s=to1[i],t=to1[j];
    int delta=val[i]-val[j];
    int d=-abs(err[u])-abs(err[v])-abs(err[s])-abs(err[t]);
    err[u]+=delta;err[v]-=delta;err[s]+=delta;err[t]-=delta;
    d+=abs(err[u])+abs(err[v])+abs(err[s])+abs(err[t]);
    // if an incidence is shared its residual does not change.
    swap(val[i],val[j]);
    return d;
}
#include "mid.inc"
int search(bool micro,int lim){
    int nn=micro?q:p;
    from1=to1=partner=which=val=V(nn,-1);
    target=V(M*(micro?a:1));
    int H=b*(2*b-m-1)/2;
    int z=b/divi, zhi=b%divi;
    int csum=2*z+1;
    for(int i=0;i<(micro?a:1);++i){
        int c=z+(i<zhi*a/divi);
        int w=tw?(i%2?-1:1):0;
        int U=b-(m+1)/2-(csum-c);
        int V0=(m-b)/divi+csum - b+(m+1)/2;
        for(int h=0;h<M;h++){
            target[i*M+h]=micro?(h<b?2*U:(h<2*b?2*V0:-2*c+(h==2*b?2*w*n:0))):(h<b?H:(h<2*b?-H:0));
        }
    }
    blocks=vector<V>(micro?b:1);
    for(int i=0;i<nn;++i){
        from1[i]=row(i);to1[i]=other(i);
        int rank=micro?mac[i%p]+b/2:0;
        which[i]=rank;
        blocks[rank].push_back(i);
    }
    if(micro){if(!partition())return 999;}else for(const V& B:blocks){
        for(int i:B)val[i]=i/(2*m+1)-b/2;
        shuffle(val.begin(),val.end(),gen);
    }
    err=target;
    for(int i=0;i<nn;i++){err[from1[i]]-=val[i];err[to1[i]]-=val[i];}
    if(micro){
        for(int cc=0;cc<a;cc++){
            int d=1;
            for(int i=0;i<800 && d;i++){
                d=local(cc,lim);
                if(i%12==11)cerr<<"("<<d<<")";
            }
            if(d)return 1000*cc+d;
            cerr<<".";
        }
        return 0;
    }
    int cost=0;for(int e:err)cost+=abs(e);
    int best=cost;
    double temp=10;
    for(int l=0;l<lim && cost;++l){
        int i=r(nn);
        if(r(4))for(int j=0;j<10&&!err[from1[i]]&&!err[to1[i]];j++)i=r(nn);
        V& B=blocks[which[i]];
        int j=B[r(B.size())];
        if(i==j||val[i]==val[j])continue;
        int dc=diff(i,j);
        temp=max(.09,1.3*pow(.025,l*1./lim));
        if(dc>0 && gen()>=4294967296.*exp(-dc/temp))diff(i,j);
        else cost+=dc;
        best=min(best,cost);
    }
    if(cost<20&&cost>0){
        for(int t=0;t<120000&&cost;t++){
            int i=r(p),j;
            if(r(3))for(int k=0;k<12&&!err[from1[i]]&&!err[to1[i]];k++)i=r(p);
            int c=from1[i];
            if(r(2))j=r(p);
            else if(i>=b&&r(2))j=i-(i-b)%(2*b)+r(2*b);
            else{
                if(i<b&&r(2))c+=b;
                j=r(4)?b+c+2*b*r(m):c%b;
            }
            if(i==j||val[i]==val[j])continue;
            int dc=diff(i,j);
            if(dc>0)diff(i,j);else cost+=dc;
            best=min(best,cost);
        }
    }
    return best;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    int seed=atoi(argv[1]),attempts=atoi(argv[2]),steps=atoi(argv[3]);
    while(cin>>b>>m>>a>>tw){
        if(b<3||b>25||!(b%2)||m<=b||m>=4*b||!(m%2)||tw<0||tw>1)return 2;
        divi=(m-b)&-(m-b);
        if(a!=divi)return 2;
        gen.seed(seed+b+100*m+10000*a+1000000*tw);
        p=b*(2*m+1);q=a*p;n=a*(2*m+1);M=2*b+m;
        cerr<<endl<<b<<","<<m<<","<<a<<","<<tw<<":";
        for(int rep=0;rep<attempts;rep++){
            int d=search(false,300000);
            if(d){cerr<<" m"<<d;continue;}
            mac=val;
            d=search(true,steps);
            cerr<<" "<<d;
            if(d==0){
                cout<<b<<" "<<m<<" "<<a<<" "<<tw;
                for(int x:mac)cout<<" "<<x;
                for(int x:val)cout<<" "<<x;
                cout<<endl;break;
            }
        }
    }
}
