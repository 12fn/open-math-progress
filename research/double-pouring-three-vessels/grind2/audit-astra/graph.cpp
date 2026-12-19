// Direct moves on unordered integer partitions. Does not use a tracked form.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using ll=long long;
using State=array<int,3>;
ll nodes=0, queries=0;
map<string,ll> stats;
int n,M,U;
// A direct mapped transposition cache. Eviction only causes recomputation.
// Key (sum, two smallest contents) fits in 60 bits for these experiments.
struct Entry{uint64_t id; int depth;};
Entry cacheTable[1<<19];
bool hit(State v,int d){
    if(v[1]<v[0]) swap(v[0],v[1]);
    if(v[2]<v[1]) {swap(v[1],v[2]); if(v[1]<v[0]) swap(v[0],v[1]);}
    auto [a,b,c]=v;
    if(a==0||a==b||b==c) return true;
    if(!d)return false;
    uint64_t id=(uint64_t(n)<<40)+(uint64_t(a)<<20)+b;
    auto &entry=cacheTable[(id*11400714819323198485ULL)>>45];
    if(entry.id==id&&entry.depth>=d)return false;
    ++nodes;
    for(int i=0;i<2;i++)for(int k=i+1;k<3;k++){
        State w=v; w[k]-=w[i]; w[i]+=w[i];
        if(hit(w,d-1))return true;
    }
    entry={id,d};return false;
}
bool works(int a,int b){
    ++queries;assert(a>0&&b>0&&a+b<n&&n<(1<<20));
    return !hit({a,b,n-a-b},M);
}
void verify(int a,int b,string name,bool expected=true){
    if(works(a,b)!=expected){
        cerr<<"FAILED "<<name<<" M "<<M<<" n "<<n<<" a,b "<<a<<" "<<b<<endl; exit(1);
    }
    ++stats[name];
}
// Traverse inverse edges from triples containing zero. Test the actual diameter.
void diameter(int s){
    int stride=s/2+1;
    vector<unsigned char> dist((s/3+1)*stride,255);
    vector<int> queue;
    auto add=[&](State w,int d){
        sort(w.begin(),w.end());int index=w[0]*stride+w[1];
        if(dist[index]==255){queue.push_back(index);dist[index]=d;}
    };
    for(int t=0;t<=s/2;t++)add({0,t,s-t},0);
    for(size_t i=0;i<queue.size();i++){
        int idx=queue[i],a=idx/stride,b=idx%stride;
        State w={a,b,s-a-b};
        for(int r=0;r<3;r++) if(!(w[r]&1))for(int t=0;t<3;t++)if(t!=r){
            State u=w;u[r]/=2;u[t]+=u[r];add(u,dist[idx]+1);
        }
    }
    int count=0;for(int a=0;3*a<=s;a++)count+=(s-a)/2-a+1;
    assert((int)queue.size()==count);
    int D=dist[queue.back()];
    assert(5LL*(1LL<<(D-1))>=s);
    if(s%5==0&&has_single_bit(unsigned(s/5))){
        assert(5*(1<<(D-1))==s);
        cout<<"diameter "<<s<<" "<<D<<" states "<<count<<endl;
    }
    stats["partitions"]+=count;
}
int main(int argc,char**argv){
  if(argc>1 && string(argv[1])=="diam"){
    for(int s=3;s<=1100;s++)diameter(s);
    for(int s=1280;s<=20480;s*=2)diameter(s);
  }else if(argc>1&&string(argv[1])=="samples"){
    for(auto name:{"extra.dat","selected.dat"}){
        ifstream in(name);int a,b;
        while(in>>M>>n>>a>>b) verify(a,b,name);
        assert(in.eof()&&stats[name]>0);
    }
    cout<<"additional queries "<<queries<<" nodes expanded "<<nodes<<endl;
  }else{
    int stop=argc>1?stoi(argv[1]):14;assert(stop>=11&&stop<=16);
    ifstream table("../small.txt");int sn,a,b;
    for(M=0;M<=stop;M++){
      U=1<<M;
      for(n=5*U+1;n<=((M<=12)?10*U:((28*U-1)/5+1));n++){
        bool res=false;
        for(int i=1;i<=M;i++)if((M-i)%4==2){
            int d=n-(1<<i);res|=(d<6*U&&d%(2<<(M-i))==0);
        }
        verify(1,2*n/5,"P",!res);
        verify(1,5*n/14,"A",5*n>=28*U);
        if(5*n>=28*U)continue;
        if(M<12&&res){
            if(!(table>>sn>>a>>b)||sn!=n)return 2;
            verify(a,b,"small");
        }
        int q=n>>countr_zero(unsigned(n));
        if(n%3==0){
            b=2*n/5;
            int rem=(n/3-U/2)%3==1?2:1;
            while(b%3!=rem)--b;
            verify(3,b,"p3");
            if(n%24==0&&M>=5)stats["multiples24"]++;
        }
        if(M>=3&&4*n>21*U&&(n-2*U)%3==0&&n%5&&(n-U)%5){
            b=n/3;while((3*b-n)%5)--b;
            verify(5,b,"Prop3");
        }
        if(M>=12&&n%16==8&&q%5){
            int h[]={0,3,-9,-1,-3};
            bool exc=((M%2)&&(n==5*U+8||n==11*U/2+8))||(!(M%4)&&n==21*U/4+8);
            b=(12*q+h[q%5])/5;
            if(!exc)verify(2,b,"e3");
            else stats[works(2,b)?"e3-exc-safe":"e3-exc-unsafe"]++;
        }
        // All proper prime divisors through M=12, try nonzero classes until safe.
        if(M<=12){
            int temp=q;
            for(int p=3;p<=temp&&p<q;p+=2)if(temp%p==0){
                while(temp%p==0)temp/=p;
                int t=bit_width(unsigned(p))-1,R=4*((t+3)/4);
                int top= p==3?2*n/5:3*p<=5*(1<<t)?n/3:((6LL<<R)-1)*n/(15LL<<R);
                int good=0;
                for(b=top;b>top-p;b--)if(b%p&&works(p,b)){good++; break;}
                if(!good){cerr<<"divisor failure "<<p<<" "<<n<<endl;return 1;}
                stats["divisors"]++;
            }
        }
      }
      cout<<"through M "<<M<<" queries "<<queries<<" nodes expanded "<<nodes<<endl;
    }
    assert(!(table>>sn)&&table.eof()&&stats["small"]==307);
  }
  for(auto [k,v]:stats)cout<<k<<" "<<v<<endl;
}
