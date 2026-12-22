#include "dp.h"
struct T{vector<int>par{-1},dir{2};int add(int p,int d=2){par.push_back(p);dir.push_back(d);return par.size()-1;}int c(){return dp(par.size(),par,dir);}int m(){vector<int>f(par.size(),2);return dp(par.size(),par,f);}};
int mAny(int n,const vector<int>&g){for(int k=1;k<=n;k++){vector<int>b;function<bool(int)>f=[&](int v){if(v==n)return (int)b.size()==k&&msolve(n,g.data(),b);for(size_t i=0;i<b.size();i++)if(!(b[i]&g[v])){b[i]|=1<<v;if(f(v+1))return true;b[i]&=~(1<<v);}if((int)b.size()<k){b.push_back(1<<v);if(f(v+1))return true;b.pop_back();}return false;};if(f(0))return k;}return -1;}
int main(){long bad=0,cnt=0;
 // Problem 9 trees
 for(int j=1;j<=12;j++)for(int a=1;a<=5;a++)for(int b=1;b<=5;b++){T L,H;vector<int>S;auto inS=[&](int x){return x==4*j||x%4==1;};
   for(int x=1;x<=4*j;x++){int y=x-1;int d; if(inS(x)&&inS(y))d=0;else if(inS(x))d=0;else if(inS(y))d=1;else{auto adj=[&](int z){return (z>0&&inS(z-1))||(z<4*j&&inS(z+1));};d=adj(y)?0:1;if(!adj(y)&&!adj(x))bad+=1000;} L.add(x-1,d);H.add(x-1,1);}
   for(int i=0;i<a;i++)L.add(0,0),H.add(0,0);for(int i=0;i<b;i++)L.add(4*j,1),H.add(4*j,1);cnt++;if(L.c()!=j+3||L.m()!=j+3)bad++;if(H.c()!=4*j+3)bad++;}
 printf("P9 family: %ld cases, bad %ld\n",cnt,bad);
 // max over orientations j=1, small a,b
 for(int a=1;a<=3;a++)for(int b=1;b<=3;b++){T G;for(int x=1;x<=4;x++)G.add(x-1);for(int i=0;i<a;i++)G.add(0);for(int i=0;i<b;i++)G.add(4);int n=G.par.size(),mx=0;for(int o=0;o<1<<(n-1);o++){for(int i=1;i<n;i++)G.dir[i]=o>>(i-1)&1;mx=max(mx,G.c());}printf(" a%d b%d M=%d (claim 7..8)",a,b,mx);}puts("");
 {T G;for(int x=1;x<=8;x++)G.add(x-1);for(int i=0;i<2;i++)G.add(0),G.add(8);int n=G.par.size(),mx=0;for(int o=0;o<1<<(n-1);o++){for(int i=1;i<n;i++)G.dir[i]=o>>(i-1)&1;mx=max(mx,G.c());}printf(" j=2 a=b=2 M=%d (claim 11..12)\n",mx);}
 // comparison trees p,q
 for(int t=1;t<=5;t++){T G;G.add(0);for(int i=0;i<t;i++){int u=G.add(0);G.add(u);G.add(1);}int n=G.par.size(),mx=0,mn=99;for(int o=0;o<1<<(n-1);o++){for(int i=1;i<n;i++)G.dir[i]=o>>(i-1)&1;int c=G.c();mx=max(mx,c);mn=min(mn,c);}printf("comparison t=%d m=%d(<=4) M=%d (claim %d..%d)\n",t,mn,mx,t,t+5);}
 // path formula via free recurrence
 int pb=0;for(int n=4;n<=60;n++){T G;for(int i=1;i<n;i++)G.add(i-1);int k=n/4,w=k+2+(n%4>=2);if(n==6)w=3;if(G.m()!=w)pb++;}printf("path formula bad %d\n",pb);
 for(int n=3;n<=13;n++){vector<int>g(n);for(int i=0;i<n;i++){g[i]|=1<<(i+1)%n;g[(i+1)%n]|=1<<i;}printf("C%d:%d ",n,mAny(n,g));}puts("");
 // triple family, every tree core order<=8, s=0..3, free min by recurrence; host uniform orientation restricted
 long tb=0,tc=0;vector<vector<int>>L={{-1}};for(int k=1;k<=8;k++){for(auto&t:L)for(int root=0;root<k;root++)for(int s=0;s<=3;s++){T G;G.par=t;G.dir.assign(k,2);for(int i=0;i<k;i++){int y=G.add(i);G.add(y);}for(int i=0;i<s;i++)G.add(root);
    int w=k+1+(s>0);tc++;if(G.m()!=w)tb++; int n=G.par.size();vector<int>dep(n);for(int i=1;i<n;i++)dep[i]=dep[G.par[i]]^1;for(int i=1;i<n;i++)G.dir[i]=dep[i]==dep[root];/*parent->child iff parent opposite root side*/for(int i=1;i<n;i++)G.dir[i]=dep[i]==dep[root]?0:1; if(G.c()!=w)tb++;}
   map<string,vector<int>>M;for(auto&t:L)for(int p=0;p<k;p++){auto q=t;q.push_back(p);M.emplace(code(q),q);}L.clear();for(auto&x:M)L.push_back(x.second);}
 printf("triple family tree cores: %ld cases bad %ld\n",tc,tb);
 // all labelled connected bipartite cores k<=4
 long cb=0,cc=0;for(int k=1;k<=4;k++){int m=k*(k-1)/2;for(int e=0;e<1<<m;e++)for(int s=0;s<=2;s++){int n=3*k+s;if(n>13)continue;vector<int>g(n);auto E=[&](int u,int v){g[u]|=1<<v;g[v]|=1<<u;};int id=0;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if(e>>id++&1)E(i,j);for(int i=0;i<k;i++)E(i,k+i),E(k+i,2*k+i);for(int i=0;i<s;i++)E(0,3*k+i);
   vector<int>col(n,-1);col[0]=0;bool ok=true;for(int r=0;r<n;r++)for(int u=0;u<n;u++)if(col[u]>=0)for(int v=0;v<n;v++)if(g[u]>>v&1){if(col[v]<0)col[v]=1-col[u];else if(col[v]==col[u])ok=false;}for(int x:col)if(x<0)ok=false;if(!ok)continue;cc++;if(mAny(n,g)!=k+1+(s>0))cb++;
   vector<int>h(n);for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(col[u]!=col[v])h[u]|=1<<v;if(mAny(n,h)!=2)cb++;}}printf("triple family all bipartite cores k<=4: %ld bad %ld\n",cc,cb);
 // caterpillars: free min depends only on support; fixed only on directions present
 long kb=0,kc=0;mt19937 R(1);for(int sp=1;sp<=9;sp++)for(int S=0;S<1<<sp;S++){int v0=-1;for(int r=0;r<4;r++){T G;for(int i=1;i<sp;i++)G.add(i-1);for(int i=0;i<sp;i++)if(S>>i&1){int q=r?1+R()%4:1;while(q--)G.add(i);}int v=G.m();if(v0<0)v0=v;kc++;if(v!=v0)kb++;}
   for(int r=0;r<4;r++){T A,B;for(int i=1;i<sp;i++){int d=R()&1;A.add(i-1,d);B.add(i-1,d);}for(int i=0;i<sp;i++)for(int d=0;d<2;d++)if(R()&1){A.add(i,d);int q=1+R()%3;while(q--)B.add(i,d);}kc++;if(A.c()!=B.c())kb++;}}printf("caterpillar support test %ld bad %ld\n",kc,kb);
 // two-valued: how many of the caterpillars are iota+1, iota+2
}
