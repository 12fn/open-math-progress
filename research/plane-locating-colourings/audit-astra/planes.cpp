// Standalone constructive stress test. Single-threaded. No input certificates.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
using Bits=uint64_t;
using V=vector<int>;
using Col=array<V,2>;
using Words=array<vector<Bits>,2>;
int lg(int a){int m=0; while ((1<<m)<a) ++m; return m;}
int rootlog(int n){int a=0;while(2*a*a<lg(n)) ++a;return a;}
bool prime(int a){for(int i=2;i*i<=a;i++)if(a%i==0)return false;return a>1;}
struct Plane {
    int p,d,q,s,n; bool twist;
    vector<V> plus,projection;
    V neg;
    mt19937_64 random;
    Plane(int p_,int d_,int q_,bool tw):p(p_),d(d_),q(q_),s(q*q),n(s+q+1),
        twist(tw),plus(q,V(q)),projection(q,V(q)),neg(q),random(260924+q*7+tw) {
        // For extensions use an orbit of length q-1 under multiplication
        // by X, trying monic relations X^d = a until the orbit covers all.
        for(int x=0;x<q;x++)for(int y=0;y<q;y++){
            int z=0;
            for(int u=1;u<q;u*=p) z+=u*((x/u%p+y/u%p)%p);
            plus[x][y]=z;
            if(!z) neg[x]=y;
        }
        V log(q),exp(q-1);
        bool ok=false;
        for(int a=1;a<q && !ok;a++){
            V table(p);
            for(int i=1;i<p;i++) table[i]=plus[table[i-1]][a];
            fill(log.begin(),log.end(),-1);
            int x=1,j=0;
            while(x && log[x]<0 && j<q-1){
                log[x]=j;
                exp[j++]=x;
                x=plus[x*p%q][table[x*p/q]];
            }
            ok=(j==q-1 && x==1);
        }
        assert(ok);
        int r=1;
        for(int i=0;i<d/2;i++)r*=p;
        if(tw)assert(p!=2 && r*r==q);
        for(int m=1;m<q;m++)for(int x=1;x<q;x++){
            int power=(tw && log[m]%2 ? r:1);
            projection[m][x]=exp[(log[m]+power*log[x])%(q-1)];
        }
        // Differences of any two distinct maps x -> projection[m][x]
        // must be permutations to give unique affine intersections.
        if(tw || d>1){
            for(int a=1;a<q;a++)for(int b=0;b<a;b++){
                V used(q);
                for(int x=0;x<q;x++){
                    int z=plus[projection[a][x]][neg[projection[b][x]]];
                    assert(!used[z]);used[z]=1;
                }
            }
        }
    }
    // side 0 points, side 1 lines. Write the ideal elements last.
    template<class F> void neighbors(int side,int v,F fn) const {
        if(v==n-1) {for(int a=s;a<n;a++)fn(a);return;}
        if(v>=s){for(int a=0;a<q;a++)fn((v-s)*q+a);fn(n-1);return;}
        int i=v/q,j=v%q;
        if(side==0)for(int m=0;m<q;m++)fn(m*q+plus[j][neg[projection[m][i]]]);
        else for(int x=0;x<q;x++)fn(x*q+plus[j][projection[i][x]]);
        fn(s+i);
    }
    int through(int side,int x,int y) const{
        assert(x!=y);
        V a,b;
        neighbors(side,x,[&](int z){a.push_back(z);});
        neighbors(side,y,[&](int z){b.push_back(z);});
        V both;
        set_intersection(a.begin(),a.end(),b.begin(),b.end(),back_inserter(both));
        assert(both.size()==1);
        return both.front();
    }
    void pappus(){
        // Exhibit noncollinear cross intersections using x=0 and x=1.
        for(int trial=0;trial<100;trial++){
            V a(q),b(q); iota(a.begin(),a.end(),0);iota(b.begin(),b.end(),q);
            shuffle(a.begin(),a.end(),random);shuffle(b.begin(),b.end(),random);
            V c;
            for(int i=0;i<3;i++){
                int j=(i+1)%3;
                c.push_back(through(1,through(0,a[i],b[j]),through(0,a[j],b[i])));
            }
            if(through(0,c[0],c[1])!=through(0,c[0],c[2])){
                cout<<"Pappus failure q="<<q<<" (direct indices)";
                for(auto t:{a,b,c})cout<<" ["<<t[0]<<","<<t[1]<<","<<t[2]<<"]";
                cout<<endl;return;
            }
        }
        assert(false);
    }
    Col blank(){return {V(n,-1),V(n,-1)};}
    Words read(const Col& c,int t) const{
        Words w={vector<Bits>(n),vector<Bits>(n)};
        for(int b:{0,1})for(int x=0;x<n;x++){
            int z=c[b][x];
            if(z>=0 && z<t)neighbors(b,x,[&](int y){w[1-b][y]|=Bits(1)<<z;});
        }
        return w;
    }
    // Check directly on all incidences, independent of any predicted word.
    // For disjoint palettes, store local label numbers, compare within side.
    void verify(const Col& c,int k,bool disjoint=false) const{
        assert(k<=64);
        for(auto &row:c)for(int i:row)assert(i>=0 && i<k);
        vector<pair<int,Bits>> keys;
        vector<Bits> p(n);
        for(int l=0;l<n;l++){
            Bits m=0,linebit=Bits(1)<<c[1][l];
            neighbors(1,l,[&](int x){p[x]|=linebit;m|=Bits(1)<<c[0][x];});
            assert(disjoint || !(m&linebit));
            keys.emplace_back(c[1][l],m);
        }
        for(int x=0;x<n;x++)keys.emplace_back(c[0][x]+(disjoint?k:0),p[x]);
        sort(keys.begin(),keys.end());
        assert(adjacent_find(keys.begin(),keys.end())==keys.end());
    }
    int single(){
        int m=lg(q+1),t=4*m+1;
        assert(2*(t+m+2)<=q);
        Col c=blank();
        int attempts=0;
        for(;;){
            assert(attempts<200); attempts++;
            for(int b:{0,1}){
                for(int i=0;i<t;i++){
                    int sum=0;
                    for(int j=0;j<q;j++){
                        bool bit=random()&1;sum+=bit;
                        c[b][i*q+j]=bit?i:t+m;
                    }
                    if(!sum)fill_n(c[b].begin()+i*q,q,i);
                }
                for(int i=t;i<=q;i++)for(int j=0;j<q;j++)
                    c[b][i*q+j]=(j<m && ((i-t)>>j&1)) ? t+j:t+m;
                c[b][n-1]=t+m+1;
            }
            Words w=read(c,t+m+2);
            bool ok=true;
            for(auto& a:w){
                sort(a.begin(),a.end());
                if(adjacent_find(a.begin(),a.end())!=a.end())ok=false;
            }
            if(ok)break;
        }
        verify(c,t+m+2,true);
        return attempts;
    }
    int double_pencil(){
        int t=3*lg(q+1)+1,h=lg(q-t),k=t+2*h+6;
        assert(2*k<=q+1);
        for(int trial=1;trial<200;trial++){
            Col c=blank();
            for(int i=0;i<t;i++){
                int v=0;
                for(int y=0;y<q;y++){
                    int b=plus[y][neg[projection[i][i]]];
                    if(random()&1){c[0][i*q+y]=i;++v;}
                    else c[1][i*q+b]=i;
                }
                if(v==0 || v==q)abort();
            }
            auto w=read(c,t);
            bool good=true;
            for(int b:{0,1}){
                int first=t+2*h+2+2*b;
                c[b][n-1]=t+2*h+b;
                fill(c[b].begin()+s,c[b].end()-1,first);
                for(int i=t;i<q;i++)for(int j=0;j<h;j++)if((i-t)>>j&1)
                    c[b][i*q+j]=t+b*h+j;
                vector<pair<int,Bits>> lists;
                for(int x=0;x<s;x++){
                    if(x<t*q)lists.emplace_back(x/q,w[b][x]);
                    else if(c[b][x]!=-1)lists.emplace_back(c[b][x],w[b][x]);
                }
                sort(lists.begin(),lists.end());
                if(adjacent_find(lists.begin(),lists.end())!=lists.end())good=false;
                vector<pair<Bits,int>> bucket;
                for(int x=0;x<s;x++)bucket.emplace_back(w[b][x],x);
                sort(bucket.begin(),bucket.end());
                int copies=0,left=0;
                for(int x=0;x<s;x++){
                    if(!x || bucket[x].first!=bucket[x-1].first)copies=left=0;
                    if(++copies>2)good=false;
                    int &a=c[b][bucket[x].second];
                    if(a==-1)a=first+left++;
                }
            }
            if(good){verify(c,k);return trial;}
        }
        abort();
    }
    void run(){
        if(twist)pappus();
        int a=single(),b=q>=81?double_pencil():0;
        cout<<q<<" "<<(twist?"twisted":"field")<<" "<<a<<" "<<b<<endl;
    }
};
#ifndef PLANES_LIBRARY
int main(int argc,char **argv){
    int low=argc>1?atoi(argv[1]):76,high=argc>2?atoi(argv[2]):512;
    assert(low>=76 && high<=1024);
    for(int q=low;q<=high;q++)for(int p=2;p<=q;p++)if(q%p==0 && prime(p)){
        int x=q,d=0;
        while(x%p==0)x/=p,++d;
        if(x==1){
            Plane(p,d,q,false).run();
            if(p>2 && d%2==0)Plane(p,d,q,true).run();
        }
        break;
    }
}
#endif
