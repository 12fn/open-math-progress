#include <algorithm>
#include <cmath>
#include <iostream>
#include <vector>
#include <random>
#include <numeric>
using namespace std;
using V=vector<int>;
int a,b,m,n,q,f,H,L,C;
mt19937 gen;
inline int r(int x){return gen()%x;}
inline double U(){return (gen()+0.5)/4294967296.;}
bool split(V &w){
    V error,group(q),who(q+1);
    int start=0;
    for(int i=0;i<a;++i){
        int x=(i<f?H:L),y=H+L-x;
        int p=(b*(C+y)-m*x)/2;
        error.insert(error.end(),{-p,p-b*y,p-b*C});
        for(int j=0;j<n;++j)group[start++]=3*i+(j<b?0:1+(j-b>=m*b));
    }
    shuffle(w.begin(),w.end(),gen);
    for(int i=0;i<q;i++){
        error[group[i]]+=w[i];
        who[w[i]]=i;
    }
    long long cost=0;
    for(int x:error)cost+=abs(x);
    for(int k=0;cost>0 && k<3000*q;++k){
        int i=r(q),j=r(q);
        if(k>100*q && r(2)){
            int d=-error[group[i]];
            if(d&& w[i]+d>0&&w[i]+d<=q)j=who[w[i]+d];
            else j=who[1+(w[i]-1+q+1-2*r(2))%q];
        }
        int s=group[i],t=group[j];
        if(s==t)continue;
        int d=w[j]-w[i];
        int dc=abs(error[s]+d)+abs(error[t]-d)-abs(error[s])-abs(error[t]);
        if(dc>0)continue;
        if(dc==0 && abs(error[s]+d)+abs(error[t]-d)==0)continue;
        error[s]+=d;error[t]-=d;cost+=dc;
        swap(who[w[i]],who[w[j]]);
        swap(w[i],w[j]);
    }
    return !cost;
}
bool balance(V &w,int c,int limit){
    int l=2*b*m;
    V e(2*b+m),p(q+1,-1);
    int X=c<f?H:L;
    fill(e.begin()+2*b,e.end(),-X);
    for(int i=0;i<2*b;++i)e[i]=w[i%b]-(i<b?H+L-X:C);
    int *A=&w[b];
    for(int i=0;i<l;++i){
        p[A[i]]=i;
        e[i/m]+=A[i];e[2*b+i%m]+=A[i];
    }
    int cost=0;
    for(int x:e)cost+=abs(x);
    int best=cost;
    V win=w;
    for(int k=0;k<limit && cost;++k){
        int i=r(l),j=r(l),t=r(12);
        if(t<4)j=i/m*m+r(m);
        else if(t<8)j=i%m+r(2*b)*m;
        else if(t<11){
            int d=r(2)?-e[i/m]:-e[2*b+i%m];
            if(!d)d=r(2)?1:-1;
            if(A[i]+d>=1&&A[i]+d<=q&&p[A[i]+d]>=0)j=p[A[i]+d];
        }
        if(i==j||i/(b*m)!=j/(b*m))continue;
        int s=i/m,t1=j/m,u=2*b+i%m,v=2*b+j%m;
        int d=A[j]-A[i];
        int dc=0;
        if(s!=t1)dc+=abs(e[s]+d)+abs(e[t1]-d)-abs(e[s])-abs(e[t1]);
        if(u!=v)dc+=abs(e[u]+d)+abs(e[v]-d)-abs(e[u])-abs(e[v]);
        if(dc>0){
            double phase=(k%(limit/5))*5./limit;
            double T=(q*.065*pow(.01,phase)+.2);
            if(dc>14*T||exp(-dc/T)<U())continue;
        }
        cost+=dc;
        e[s]+=d;e[t1]-=d;e[u]+=d;e[v]-=d;
        swap(p[A[i]],p[A[j]]);
        swap(A[i],A[j]);
        if(cost<best){
            best=cost;win=w;
        }
    }
    w=win;
    return !best;
}
#include "deep.inc"
#include "subset.inc"
#include "exact.inc"
#include "triples.inc"
int main(int argc,char**argv){
    int tries=argc>1?atoi(argv[1]):20;
    while(cin>>a>>b>>m>>f>>H>>L>>C){
        if(a<2||a>128||b<3||b>25||m<2||m>99||f<=0||f>=a)return 2;
        n=b*(2*m+1);q=a*n;
        if(q>160000||H<1||H>14000000||L<1||L>14000000||C<1||C>18500000)return 2;
        if(b<17&&q>60000)return 2;
        for(int x:{H,L}){
            int y=H+L-x;
            long long P=1LL*b*(C+y)-1LL*m*x;
            if(P%2||P<2*b||P>2LL*b*q)return 2;
            for(int w:{y,C})if(b*w-P/2<b*m||b*w-P/2>1LL*b*m*q)return 2;
        }
        gen.seed(123456*a+789*b+m);
        V w(q);iota(w.begin(),w.end(),1);
        int count=0;
        for(int it=0;it<tries;++it){
            if(!split(w))continue;
            count++;
            bool ok=true;
            for(int i=0;i<a;++i){
                V z(w.begin()+n*i,w.begin()+n*(i+1));
                bool done=false;
                if (b==3&&m==4)done=Exact().run(z,i);
                if (b==3&&m==11)for(int h=0;h<(a>96?48:1)&&!done;h++){
                    copy(w.begin()+n*i,w.begin()+n*(i+1),z.begin());
                    done=Trip().run(z,i);
                }
                for(int rep=0;rep<8&&!done;++rep){
                    copy(w.begin()+n*i,w.begin()+n*(i+1),z.begin());
                    if(b>=17)done=balance(z,i,35*n)||subset_rows(z,i);
                    else done=balance(z,i,400*n)||adjust(z,i,4000);
                }
                if(!done){ok=false; break;}
                copy(z.begin(),z.end(),w.begin()+n*i);
            }
            if(ok){
                cout<<a<<' '<<b<<' '<<m;
                for(int x:w)cout<<' '<<x;
                cout<<endl;break;
            }
        }
        cerr<<a<<' '<<b<<' '<<m<<" split "<<count<<endl;
    }
}
