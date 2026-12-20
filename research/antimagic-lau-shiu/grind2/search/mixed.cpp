#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
mt19937 rng;
int r(int m){return rng()%m;}
int a,b,m,L,n,f,x,d,t,H,tw,lo,hi,u0,v0,wx,p,q,M;
int U(int c){return H+x+(c<f?0:d);}
int X(int c){return x+(c<f?d:0);}
int W(){return -H-t-2*x-d;}
int edge1(int i){int l=i%p;return i/p*M+(l<b?l:(l-b)%(2*b));}
int edge2(int i){int l=i%p;return i/p*M+(l<b?b+l:2*b+(l-b)/(2*b));}
int atom(int i){int l=i%p;return (i/p)*3+(l<b?0:1+((l-b)/b)%2);}
int fix(int i){return tw&&i%p<3*b&&i%b<2;}
V G,R,goal,T,C,par,fr,to,cls;
vector<V>B;
bool split(){
    V e(a*3),free(q);
    vector<V> pos(L);
    for(int c=0;c<a;++c){
        int path=(b*(U(c)+W())-m*X(c)+b*(L-1))/2;
        e[3*c]=path;
        e[3*c+1]=b*U(c)+(m+1)*b*(L-1)/2-path;
        e[3*c+2]=b*W()+(m+1)*b*(L-1)/2-path;
    }
    for(int i=0;i<q;++i){free[i]=i/n;}
    shuffle(free.begin(),free.end(),rng);
    V pidx(q),idx(L);
    for(int i=0;i<q;i++){
        G[i]=free[i];
        pidx[i]=pos[G[i]].size();
        pos[G[i]].push_back(i);
    }
    auto exch=[&](int i,int j){
        if(G[i]==G[j])return;
        swap(pos[G[i]][pidx[i]],pos[G[j]][pidx[j]]);
        swap(pidx[i],pidx[j]);swap(G[i],G[j]);
    };
    if(tw)for(int i=0;i<q;i++)if(fix(i)&&!(i/p%2)){
        int j=i+p;
        int s=cls[i],z=s%3?b*m:b;
        int k=max(0,min(L-1,(e[s]+e[s+3])/(2*z)+(r(5)-2)));
        if(! (s%3))k=max(0,min(L-1,e[s]/z+r(3)-1));
        V can;
        for(int h=0;h<L&&can.size()<2;++h){
            can.clear();int v=(k+h)%L;
            for(int j:pos[v])if(!fix(j))can.push_back(j);
        }
        if(can.size()<2)return false;
        exch(i,can[0]);exch(j,can[1]);
    }
    int cost=0;
    for(int i=0;i<q;i++)e[cls[i]]-=G[i];
    for(int x:e)cost+=abs(x);
    for(int step=0;step<500*q&&cost;++step){
        int i=r(q),j=r(q);
        if(r(3)&&abs(e[cls[i]])<L){
            int k=G[i]+(e[cls[i]]?e[cls[i]]:(r(2)?1:-1));
            if(k>=0&&k<L)j=pos[k][r(n)];
        }
        int a=cls[i],b=cls[j];
        if(fix(i)||fix(j)||a==b)continue;
        int d=G[j]-G[i];
        int dc=abs(e[a]-d)+abs(e[b]+d)-abs(e[a])-abs(e[b]);
        if(dc>0)continue;
        cost+=dc;e[a]-=d;e[b]+=d;
        exch(i,j);
    }
    return !cost;
}
int calc(int i,int j){
    int a=fr[i],b=to[i],c=fr[j],d=to[j];
    int dc=-abs(C[a])-abs(C[b])-abs(C[c])-abs(C[d]);
    int z=R[i]-R[j];
    C[a]+=z;C[b]+=z;C[c]-=z;C[d]-=z;
    swap(R[i],R[j]);
    return dc+abs(C[a])+abs(C[b])+abs(C[c])+abs(C[d]);
}
int place(){
    R=G;C=goal;
    for(int i=0;i<q;i++){C[fr[i]]-=R[i];C[to[i]]-=R[i];}
    for(int c=0;c<a;++c){
        int cost=0;for(int k=c*M;k<(c+1)*M;k++)cost+=abs(C[k]);
        int best=cost;
        for(int step=0;step<1800*p&&cost;++step){
            int i=c*p+b+r(p-b);
            if(r(4))for(int j=0;j<10&&!C[to[i]]&&!C[fr[i]];++j)i=c*p+b+r(p-b);
            int j=c*p+b+r(p-b);
            if(r(2)){
                if(r(2))j=i%b+c*p+b+2*b*r(m)+b*((i%p-b)/b%2);
                else j=i-i%b+r(b);
            }
            if(cls[i]!=cls[j]||fix(i)||fix(j)||R[i]==R[j])continue;
            int dc=calc(i,j);
            double temp=step<300*p?.3+L*.08*pow(.002,step/(300.*p)):.23+.44*pow((step%2000)/2000.,2);
            if(dc>0&&rng()>=4294967296.*exp(-dc/temp))calc(i,j);
            else cost+=dc;
            best=min(best,cost);
        }
        if(cost)return best;
    }
    G=R;
    return 0;
}
#include "hrd.inc"
int smallstep(int limit){
    B=vector<V>(L);par=V(q,-1);
    V at(q);
    for(int i=0;i<q;i++)B[G[i]].push_back(i);
    for(const V& g:B){
        V used(n);
        for(int i:g)if(fix(i)&&!(i/p%2)){
            int s=n/2+i%b*(n%2),v=r(n-s),k=0;
            while(used[v]||used[v+s]){v=r(n-s);if(++k>100)return 999;}
            used[v]=used[v+s]=1;
            par[i]=i+p;par[i+p]=i;
            R[i]=2*(v+(i%p>=b?s:0))+1-n;
            R[i+p]=2*(v+(i%p>=b?0:s))+1-n;
        }
        V remain;
        for(int j=0;j<n;j++)if(!used[j])remain.push_back(2*j+1-n);
        shuffle(remain.begin(),remain.end(),rng);
        for(int i:g)if(!fix(i)){R[i]=remain.back();remain.pop_back();}
    }
    if(!divide())return 998;
    C=T;
    for(int i=0;i<q;i++){C[fr[i]]-=R[i];C[to[i]]-=R[i];}
    for(int c=0;c<a;c++){
        int w=1;
        for(int h=0;h<10&&w;++h)w=local(c,limit);
        if(w)return w+c*1000;
    }
    return 0;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    rng.seed(atoi(argv[1]));
    int tries=atoi(argv[2]),steps=atoi(argv[3]);
    while(cin>>b>>m>>a>>L>>f>>x>>d>>t>>lo>>hi>>tw){
        if(a<2||a>64||a%2||b<3||b>41||m<=b||m>=4*b||L<2||L>2000||f<1||f>=a||tw<0||tw>1)return 2;
        if(abs((long long)x)+abs((long long)d)+abs((long long)t)+abs((long long)lo)+abs((long long)hi)>10000)return 2;
        p=b*(2*m+1);q=p*a;M=2*b+m;n=q/L;
        if(q%L||n<2||q>160000)return 2;
        int l0=(2*b-m-1)/2*(m<2*b?-1:1);
        H=L*l0;
        int V0=-l0-((m-b)*(f*hi+(a-f)*lo)/(a*b))-hi-lo;
        fr=to=cls=G=R=V(q);
        for(int i=0;i<q;i++){fr[i]=edge1(i);to[i]=edge2(i);cls[i]=atom(i);}
        goal=T=V(a*M);
        for(int i=0;i<a*M;i++){
            int c=i/M,k=i%M;
            goal[i]=k<b?U(c)+(m+1)*(L-1)/2:k<2*b?W()+(m+1)*(L-1)/2:X(c)+b*(L-1);
            T[i]=2*(k<b?l0+(c<f?lo:hi):k<2*b?V0:(c<f?hi:lo)+(k==2*b?tw*n*(1-2*(c%2)):0));
        }
        cerr<<"\n"<<b<<" "<<m<<" "<<a<<" "<<L<<" "<<tw<<":";
        for(int h=0;h<tries;h++){
            if(!split()){cerr<<" s";continue;}
            int w=place();
            if(w){cerr<<" p"<<w;continue;}
            int v=smallstep(steps);
            cerr<<" "<<v;
            if(v)continue;
            cout<<b<<' '<<m<<' '<<a<<' '<<L<<' '<<f<<' '<<x<<' '<<d<<' '<<t<<' '<<lo<<' '<<hi<<' '<<tw;
            for(int k:G)cout<<' '<<k;
            for(int k:R)cout<<' '<<k;
            cout<<endl;
            break;
        }
    }
}
