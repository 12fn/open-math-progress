// Alternate upper-bound verification. Only reads the short representative
// list, not the coverage matrices, the planar catalogue or the lift data.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
void require(bool ok){
    if(!ok){cerr<<"single projection verification failed\n";exit(1);}
}
using Point=array<int,3>;
using Root=array<Point,21>;
using Key=array<int,8>;
int div7(int a,int b){
    require(b%7!=0);
    for(int i=0;i<7;i++) if((b*i-a)%7==0)return i;
    exit(1);
}
Point canon(Point p){
    for(int &v:p)v=(v%7+7)%7;
    for(int a:p)if(a){
        for(int &v:p)v=div7(v,a);
        return p;
    }
    require(false);return {};
}
Point add(Point a,Point b,int k,int l){
    for(int i=0;i<3;i++)a[i]=(k*a[i]+l*b[i])%7;
    return a;
}
Root read(){
    string s;
    require(bool(cin>>s));
    Root R{};
    int t=0,j=1;
    R[0]={0,0,1};
    for(char a:s){
        if(a=='.'){require(++t<=7);continue;}
        require('0'<=a&&a<='6'&&j<21);
        R[j++]=t==7?Point{0,1,a-'0'}:Point{1,t,a-'0'};
    }
    require(j==21&&set<Point>(R.begin(),R.end()).size()==21);
    require(R[1][0]==1&&R[1][1]==0&&R[2][0]==1&&R[2][1]==0&&R[20][0]==0);
    return R;
}
// Collect two-axis normalizations. For each O and each ordered pair
// of four-secants at O, use all coordinate changes inside their frame
// giving height triples 012 or 013 on both axes.
set<Key> covered;
void expand(const Root &s){
    for(Point o:s){
        vector<Point> axes;
        set<Point> used{o};
        for(Point p:s)if(!used.count(p)){
            int size=1;
            for(int i=0;i<7;i++){
                Point b=canon(add(p,o,1,i));
                used.insert(b);
                if(find(s.begin(),s.end(),b)!=s.end())size++;
            }
            if(size==4)axes.push_back(p);
        }
        for(Point p:axes)for(Point q:axes)if(p!=q){
            // Explicit lookup of the coordinates in the basis p,q,o.
            Point loc[7][7][7]{};
            for(int a=0;a<7;a++)for(int b=0;b<7;b++)for(int c=0;c<7;c++){
                if(!a&&!b&&!c)continue;
                Point v=canon(add(add(p,q,a,b),o,1,c));
                loc[v[0]][v[1]][v[2]]=canon({a,b,c});
            }
            vector<Point> coords;
            for(Point v:s) if(v!=o)coords.push_back(loc[v[0]][v[1]][v[2]]);
            auto changes=[&](int i){
                vector<pair<int,int>> out;
                for(int A=1;A<=6;A++) for(int B=0;B<=6;B++){
                    int m=0;
                    for(auto z:coords)if(z[i]&&!z[1-i])m|=1<<((A*z[2]+B)%7);
                    if(m==7||m==11)out.emplace_back(A,B);
                }
                return out;
            };
            auto xs=changes(0),ys=changes(1);
            for(auto [a,b]:xs)for(auto [c,d]:ys){
                Key k{};
                // (u,v,w) -> (u/a, v/c, w+(b/a)u+(d/c)v)
                for(auto z:coords){
                    int u=div7(z[0],a),v=div7(z[1],c),w=(z[2]+b*u+d*v)%7;
                    k[u?div7(v,u):7]|=1<<div7(w,u?u:v);
                }
                covered.insert(k);
            }
        }
    }
}
using Bits=uint64_t;
Bits inc[7][128];
vector<int> opts[4];
Key current;
void extend(int i,int left,Bits s1,Bits s2,Bits s3,Bits s4){
    if(i==7){
        require(left==0&&covered.count(current));
        return;
    }
    for(int n=max(0,left-3*(6-i));n<=min(3,left);n++)for(int m:opts[n]){
        Bits a=inc[i][m];
        if(a&s4)continue;
        current[i]=m;
        extend(i+1,left-n,s1|a,s2|(s1&a),s3|(s2&a),s4|(s3&a));
    }
}
void completeness(){
    // Check the elementary affine triple normalization for this field.
    for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++){
        bool found=false;
        for(int d=1;d<=6;d++)for(int e=0;e<7;e++){
            int m=0;
            for(int x:{a,b,c}) m|=1<<((d*x+e)%7);
            found|=(m==7||m==11);
        }
        require(found);
    }
    for(int m=0;m<128;m++){
        int n=__builtin_popcount(unsigned(m));
        if(n>3)continue;
        opts[n].push_back(m);
        for(int i=1;i<=6;i++)
            for(int a=0;a<7;a++)for(int b=0;b<7;b++)
                if((m>>((a+i*b)%7))&1)inc[i][m]|=Bits(1)<<(a+7*b);
    }
    for(int r:{7,11}) for(int s:{7,11}){
        current[0]=r;current[7]=s;
        Bits x=0,y=0;
        for(int a=0;a<7;a++)for(int b=0;b<7;b++){
            if(r>>a&1)x|=Bits(1)<<(a+7*b);
            if(s>>b&1)y|=Bits(1)<<(a+7*b);
        }
        extend(1,14,x|y,x&y,0,0);
    }
}

// A literal i*7+h places height h on the i-th projected point.
// Each byte stores the forbidden heights of one point.
struct Ban{
    Bits w[3]{};
    void put(int i,int h){w[i/8]|=Bits(1)<<(8*(i%8)+h);}
    int allowed(int i)const{return 127&~(w[i/8]>>(8*(i%8)));}
    void merge(const Ban &m){for(int i=0;i<3;i++)w[i]|=m.w[i];}
};
struct Height {
    Ban span[147][147],graph[343];
    int through[147][49]{},hits[343]{},selected[21]{};
    explicit Height(const Root &s){
        // Every graph plane h=L(v) through a given literal.
        for(int i=0;i<21;i++){
            int count[7]{};
            for(int l=0;l<343;l++){
                auto [a,b,c]=s[i];
                int h=(a*(l/49)+b*(l/7%7)+c*(l%7))%7;
                graph[l].put(i,h);
                require(count[h]<49);
                through[7*i+h][count[h]++]=l;
            }
        }
        // Every possible third point collinear with a selected pair.
        for(int i=0;i<21;i++)for(int j=0;j<21;j++)if(i!=j)
            for(int a=1;a<7;a++)for(int b=1;b<7;b++){
                Point v=add(s[i],s[j],a,b);
                for(int k=0;k<21;k++)if(v==s[k])
                    for(int x=0;x<7;x++)for(int y=0;y<7;y++)
                        span[7*i+x][7*j+y].put(k,(a*x+b*y)%7);
            }
    }
    bool go(int d,unsigned todo,Ban ban){
        if(!todo)return true;
        int i=-1,best=8;
        for(unsigned t=todo;t;t&=t-1){
            int j=__builtin_ctz(t);
            int sz=__builtin_popcount(unsigned(ban.allowed(j)));
            if(sz==0)return false;
            if(sz<best)i=j,best=sz;
        }
        unsigned options=ban.allowed(i);
        for(;options;options&=options-1){
            int p=i*7+__builtin_ctz(options);
            Ban more=ban;
            for(int k=0;k<d;k++) more.merge(span[p][selected[k]]);
            for(int l:through[p])if(++hits[l]==5)more.merge(graph[l]);
            selected[d]=p;
            if(go(d+1,todo^(1u<<i),more))return true;
            for(int l:through[p])--hits[l];
        }
        return false;
    }
    void exclude(){
        Ban b;
        // O, the first 0-group point, and an infinity point have height
        // zero. The second 0-group point has height one.
        for(int h=0;h<7;h++){
            if(h!=0)for(int i:{0,1,20})b.put(i,h);
            if(h!=1)b.put(2,h);
        }
        require(!go(0,(1u<<21)-1,b));
    }
};
int main(){
    int n,m;
    require(bool(cin>>n>>m)&&n>0&&n<=1000);
    vector<Root> reps;
    for(int i=0;i<n;i++){reps.push_back(read());expand(reps.back());}
    completeness();
    cout<<"independent planar coverage OK"<<endl;
    for(const auto &r:reps) Height(r).exclude();
    cout<<"direct height exclusion OK"<<endl;
}
