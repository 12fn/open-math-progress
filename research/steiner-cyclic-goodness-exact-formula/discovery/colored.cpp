#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <numeric>
#include <map>
#include <cassert>
using namespace std;
using T = array<int,3>;
using Q = array<int,4>;
constexpr int P=300, MX=20000;
struct Search{
    int t,r,v,k,lo,hi,rad,u,X,Y,mode;
    int left[MX]={}, need[MX]={},own[MX];
    vector<int> active,avail,js;
    vector<T> core,ans;
    vector<int> amt;
    vector<T> opt[MX];
    vector<T> hh;
    int cap;
    T row(int j){
        int l=(j+u+mode%2)%(2*u+1),m=3*u-j-l;
        int x=X+(mode/2==2?m:j),y=Y+(mode/2==1?m:l);
        return {x,y,x+y};
    }
    bool ok(T a){
        return left[a[0]]>int(a[0]==a[1]) && left[a[1]]&&left[a[2]];
    }
    bool rec(int num,int b){
        if(num==0)return true;
        if(num>b*3||--cap<0)return false;
        int pick=-1,least=10000;
        for(int i:active) if(need[i]){
            int n=0;for(T a:opt[i]) if(ok(a))n++;
            if(!n)return false;
            if(n<least)pick=i,least=n;
        }
        assert(pick>=0);
        for(int cost=0;cost<=min(2,b-num/3);cost++){
          for(T a:opt[pick])if(ok(a)){
            int req=(need[a[0]]==0)+(need[a[1]]<=int(a[0]==a[1]))+(need[a[2]]==0);
            if(req!=cost)continue;
            int newids[3],e=0;
            for(int x:a){
                if(!need[x]){
                    int id=own[x];
                    newids[e++]=id;
                    assert(amt[id]>0);--amt[id];
                    for(int i:core[id])if(need[i]++==0)active.push_back(i);
                }
                --need[x];--left[x];
            }
            if(rec(num+3*e-3,b-1)){
                ans.push_back(a);
                return true;
            }
            for(int x:a)++need[x],++left[x];
            while(e){
                int id=newids[--e];++amt[id];
                for(int j=2;j>=0;j--)if(--need[core[id][j]]==0)active.pop_back();
            }
            if(cap<=0)return false;
          }
        }
        return false;
    }
    bool run(int R,int H,int D,int U,int A,int B,int M,int rad_,int budget,int lim,int d2){
        r=R;t=4*P+H;v=18*t+r;k=(5*v+19)/18;lo=t+1;hi=v/2-2*t;
        u=t+U;X=lo+A;Y=k-X-u+B;mode=M;rad=rad_;cap=budget;
        for(int i=lo;i<=hi;i++)need[i]=3,own[i]=-1;
        hh.clear();active.clear();core.clear();js.clear();amt.clear();ans.clear();
        if(r==9&&H%2){
            int x=4*t+D,z=hi-d2,y=v-x-z;
            int y2=x+(3*t+3)/2;
            hh={{x,y,z},{lo,y2,y2+lo}};
        }else{
            int S=(r==9?(21*t+12)/2:12*t+12);
            int y=(r==9?5*t:6*t)+D;
            hh={{lo,y,y+lo},{lo,S-y,S-y+lo}};
        }
        for(auto [x,y,z]:hh){
            if(y<k||max(y,z)>hi||min(y,z)<k)return false;
            for(int i:{x,y,z})if(--need[i]<0)return false;
        }
        for(int j=0;j<=2*u;j++){
            T a=row(j);auto [x,y,z]=a;
            int c=(own[x]<0&&own[y]<0&&own[z]<0&&x>=lo && x<y&& y<k&&z>=k&&z<=hi)?min({need[x],need[y],need[z]}):0;
            if(c!=3||min(j%P,P-j%P)<=rad){
                if(c>0)for(int i:a)own[i]=core.size();
                core.push_back(a);js.push_back(j);amt.push_back(c);
            }
            if(c)for(int i:a)need[i]-=c;
        }
        int num=0;
        for(int i=lo;i<=hi;i++)num+=need[i];
        if(num>lim*3)return false;
        assert(num%3==0);
        avail.clear();
        for(int i=lo;i<=hi;i++){
            if(need[i])active.push_back(i);
            left[i]=need[i];
        }
        for(int j=0;j<(int)amt.size();j++)if(amt[j])for(int i:core[j])left[i]+=amt[j];
        for(int i=lo;i<=hi;i++)if(left[i]){
            opt[i].clear();avail.push_back(i);
        }
        for(int x:avail)if(x<k)for(int y:avail)if(x<=y&&y<k&&x+y>=k&&x+y<=hi&&left[x+y]){
            T a{x,y,x+y};
            if(!need[x]&&a==core[own[x]])continue;
            for(int i:a)opt[i].push_back(a);
        }
        if(!rec(num,lim))return false;
        cout<<r<<" "<<H<<" "<<D<<" "<<d2<<" "<<U<<" "<<A<<" "<<B<<" "<<M<<" "<<rad<<" :";
        for(int j=0;j<(int)amt.size();j++)if(amt[j]!=3)cout<<" "<<js[j]<<" "<<3-amt[j];
        cout<<" :";
        for(auto a:hh)for(int i:a)cout<<" "<<i;
        sort(ans.begin(),ans.end());
        for(auto a:ans)for(int i:a)cout<<" "<<i;
        cout<<endl;
        return true;
    }
};
Search s;
int main(int argc,char**argv){
    int r=atoi(argv[1]),h=atoi(argv[2]),lim=atoi(argv[3]),budget=atoi(argv[4]);
    for(int rad=1;rad<=atoi(argv[5]);rad++){
        for(int l=0;l<=3;l++)
        for(int U:{0,1,-1})for(int A:{0,1,-1,2,-2})for(int B:{0,1,-1,2,-2}){
          if(abs(U)+abs(A)+abs(B)!=l)continue;
          for(int D=1;D<=(r==9&&h%2?4:6);D++)
          for(int d2=0;d2<=(r==9&&h%2?(D-1)/2:0);d2++)
          for(int M=0;M<6;M++){
            s.run(r,h,D,U,A,B,M,rad,budget,lim,d2);
          }
        }
    }
}
