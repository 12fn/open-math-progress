// Standalone enumeration for the fixed 76-column prefix of near19.txt.
// C++17. Run from the directory containing near19.txt.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Tuple = array<int,5>;
using Mask = uint64_t;
using Matrix = array<array<int,94>,95>;
using Part = array<Tuple,3>;
void require(bool condition) { if (!condition) throw runtime_error("certificate failed"); }
Tuple turn(Tuple v) {return {7*v[0]%19,7*v[3]%19,7*v[1]%19,7*v[2]%19,0};}
int deficit[5][5][19], capacity[95];
set<Tuple> old;
void prefix(const Matrix &w) {
    old.clear();
    set<Tuple> blocks;
    for(int a=0;a<76;a++){
        for(int r=0;r<19;r++){
            vector<int> b;
            for(int i=0;i<95;i++)if(w[i][a]==r)b.push_back(i);
            require(b.size()==5);
            Tuple v;copy(b.begin(),b.end(),v.begin());
            require(blocks.insert(v).second);
            bool trans=true;
            for(int j=0;j<5;j++)if(v[j]/19!=j)trans=false;
            if(trans){
                for(int j=0;j<5;j++)v[j]=(v[j]+95-v[4]%19)%19;
                old.insert(v);
            }
        }
    }
    for(int i=0;i<95;i++)capacity[i]=5-count(w[i].begin(),w[i].begin()+76,0);
    for(int j=0;j<5;j++)for(int k=0;k<5;k++)for(int d=0;d<19;d++){
        if(j==k&&!d)continue;
        for(int x=0;x<19;x++){
            int z=4;
            for(int a=0;a<76;a++)z-=w[19*j+x][a]==w[19*k+(x+d)%19][a];
            require(z>=0 && (j!=k||z==0));
            if(x==0)deficit[j][k][d]=z;
            require(z==deficit[j][k][d]);
        }
    }
    for(int z:capacity)require(z>=0);
}
struct Option { Mask bits; Part part; bool fixed; };
vector<Option> bucket[6];
Mask need;
int source[3]={4,0,2};
void insertPart(int index,Part p,bool fixed){
    Mask bits=0;
    for(Tuple v:p){
        if(old.count(v))return;
        for(int i=0;i<3;i++){
            int d=(v[1]+19-v[source[i]])%19;
            if(!d)continue;
            Mask bit=Mask(1)<<(18*i+d-1);
            if(!(need&bit)||(bits&bit))return;
            bits|=bit;
        }
    }
    bucket[index].push_back({bits,p,fixed});
}
void options(){
    for(int i=0;i<3;i++)for(int d=1;d<=18;d++){
        int z=deficit[source[i]][1][d];
        require(z==0||z==1);
        if(z)need|=Mask(1)<<(18*i+d-1);
    }
    vector<int> rep={0};
    require(deficit[4][0][0]==3);
    for(int x=1;x<19;x++){
        int z=deficit[4][0][x];
        require(z==0||z==1);
        require(z==deficit[4][0][7*x%19]);
        if(z && x<7*x%19 && x<11*x%19)rep.push_back(x);
    }
    require(rep.size()==6);
    vector<Tuple> single;
    for(int i=0;i<6;i++)
      for(int a=0;a<19;a++)for(int b=0;b<19;b++)for(int c=0;c<19;c++){
        Tuple v={rep[i],a,b,c,0}, w=turn(v), u=turn(w);
        require(turn(u)==v);
        if(w==v){require(i==0);single.push_back(v);}
        else if(i|| (v<w && v<u))insertPart(i,{v,w,u},false);
      }
    for(unsigned a=0;a<single.size();a++)for(unsigned b=0;b<a;b++)for(unsigned c=0;c<b;c++)
        insertPart(0,{single[a],single[b],single[c]},true);
}
array<Part,6> chosen;
int totals[2];
int cells[18][19][5];
// Select any one block per extra class for the first row.
bool fillrow(int k){
    if(k==18)return true;
    for(auto &b:cells[k]){
        bool fits=true;
        for(int x:b)if(!capacity[x])fits=false;
        if(!fits)continue;
        for(int x:b)--capacity[x];
        if(fillrow(k+1))return true;
        for(int x:b)++capacity[x];
    }
    return false;
}
void checkFull(bool fixed){
    int j=0,seen[5][5][19]={};
    for(auto &p:chosen)for(auto &v:p){
        for(int a=0;a<5;a++)for(int b=0;b<5;b++)
            ++seen[a][b][(v[b]+19-v[a])%19];
        for(int t=0;t<19;t++)for(int a=0;a<5;a++)cells[j][t][a]=19*a+(v[a]+t)%19;
        j++;
    }
    for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(a!=b)
        for(int d=0;d<19;d++)if(seen[a][b][d]!=deficit[a][b][d])return;
#ifdef WRITE_LIST
    for (auto &p:chosen) for(auto &v:p) for(int x:v) cout<<x<<' ';
    cout<<'\n';
#endif
    ++totals[fixed];
    require(!fillrow(0));
}
vector<const Option*> available[6][6];
void cover(int k,Mask missing,bool fixed){
    for(auto x:available[k][k]){
        Mask left=missing^x->bits;
        if(__builtin_popcountll(left)>9*(5-k))continue;
        chosen[k]=x->part;
        if(k==5){if(!left)checkFull(fixed);continue;}
        bool possible=true;
        for(int j=k+1;j<6;j++){
            auto &v=available[k+1][j];v.clear();
            for(auto p:available[k][j])if(!(p->bits & x->bits))v.push_back(p);
            if(v.empty()){possible=false;break;}
        }
        if(possible)cover(k+1,left,k?fixed:x->fixed);
    }
}
int main(){
    Matrix W;
    ifstream in("near19.txt");
    for(auto &r:W)for(auto &x:r)require(bool(in>>x)&&x>=0&&x<19);
    auto bad=W;bad[0][0]=(bad[0][0]+1)%19;
    bool rejected=false;
    try{prefix(bad);}catch(const runtime_error&){rejected=true;}
    require(rejected);
    cerr<<"rejected damaged prefix"<<endl;
    prefix(W);
    options();
    for(int j=0;j<6;j++){
        for(auto &x:bucket[j])available[0][j].push_back(&x);
        cerr<<bucket[j].size()<<" ";
    }
    cerr<<endl;
    cover(0,need,false);
    require(totals[0]==178 && totals[1]==43);
    cerr<<"resolutions with six orbits of three = "<<totals[0]<<" and with three singletons = "<<totals[1]<<endl;
    cerr<<"no row placement for any of these completions"<<endl;
}
