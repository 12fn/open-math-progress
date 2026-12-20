// Whole-row transfer. Each state is a trie with one level per column,
// all possible four-bit columns on its arcs. No dependency on the probes.
#include <array>
#include <vector>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <ctime>
#include <cassert>
using namespace std;
using U=uint64_t;
using Word=unsigned;
using Arcs=array<int,16>;
struct Trie {
    struct Node {Arcs next;};
    vector<Node> nodes;

    int id;
    Trie():nodes(2),id(1){}
    void init(int n){
        nodes.resize(2);id=1;
        for(int j=0;j<n;j++){Arcs a{};a[0]=id;id=nodes.size();nodes.push_back({a});}
    }
    void compact(){
        vector<int> live(nodes.size());
        live[id]=1;
        for(int i=int(nodes.size())-1;i>1;i--)if(live[i])
            for(int a:nodes[i].next)live[a]=1;
        live[0]=0;live[1]=1;
        int k=2;
        for(int i=2;i<int(nodes.size());i++)if(live[i]){
            live[i]=k;
            for(int j=0;j<16;j++)nodes[k].next[j]=live[nodes[i].next[j]];
            k++;
        }
        nodes.resize(k);id=live[id];
    }
    U count(){
        vector<U> n(nodes.size());n[1]=1;
        for(int i=2;i<int(nodes.size());i++)for(int b:nodes[i].next)n[i]+=n[b];
        return n[id];
    }
};
static Word hashpair(Word a, Word b){
    U f=a*0xc47257c762756ab3ULL+b*0x9e3779b97f4a7c15ULL;
    return f>>32;
}
struct Transfer {
    bool mirror=false;
    struct Record {Word a,b;int value;};
    static constexpr int power=24;
    static constexpr int capacity=1<<power;
    vector<Record> memo;
    vector<int> table;
    Trie old,now;
    bool full[64];
    vector<Word> options[64][2];
    int W;
    int intern(Arcs a){
        U h=0;
        for(int i=0;i<16;i++)h=h*2654435761U+a[i];
        if(a==Arcs{})return 0;
        int k=(h^(h>>29))&(capacity-1);
        while(table[k]){
            if(now.nodes[table[k]].next==a)return table[k];
            k=(k+1)&(capacity-1);
        }
        if(now.nodes.size()>=capacity*4/5){fprintf(stderr,"size limit\n");exit(3);}
        table[k]=now.nodes.size();
        now.nodes.push_back({a});
        return table[k];
    }
    int combine(int i,int j){
        if(!i||i==j)return j;
        if(!j)return i;
        if(i>j)swap(i,j);
        Word a=i+capacity,b=j;
        Record &r=memo[hashpair(a,b)&(memo.size()-1)];
        if(r.a==a&&r.b==b)return r.value;
        assert(i>1);
        Arcs u=now.nodes[i].next,v=now.nodes[j].next;
        for(int h=0;h<16;h++)u[h]=combine(u[h],v[h]);
        int z=intern(u);
        r={a,b,z};return z;
    }
    int extend(int x,int id,Word carry){
        if(!id)return 0;
        if(x==W){assert(id==1&&!carry);return 1;}
        Record &r=memo[hashpair(id,carry)&(memo.size()-1)];
        if(r.a==Word(id)&&r.b==carry)return r.value;
        Arcs out{};
        const auto &in=old.nodes[id].next;
        for(int i=0;i<16;i++)if(in[i]&&!(carry&i)){
            Word u=i|carry;
            if((u&1)&&!full[x])abort();
            for(Word t:options[x][int(full[x])-(u&1)])if(!(t&u)){
                auto z=t|u;
                int a=extend(x+1,in[i],z>>5);
                int m=(z>>1)&15;
                out[m]=combine(out[m],a);
            }
        }
        int z=intern(out);
        r={Word(id),carry,z};return z;
    }
    void step(int y,int w,int W_,bool rev){
        W=W_;
        auto inside=[&](int x,int j){
            if(x<0||x>=W||j<0||j>=W)return false;
            return (mirror?W-1-x:x)<w||(rev?W-1-j:j)<w;
        };
        for(int x=0;x<W;x++){
            full[x]=inside(x,y);
            vector<Word> possible{0};
            // min x and min scan row at (x,y) for the bounding box.
            for(int vertical:{0,1})for(int side:{0,1})for(int offset:{1,3}){
                Word tile=0;bool ok=true;
                for(int k=0;k<=5;k++){
                    int i=k==5?offset:k,j=k==5?1-side:side;
                    if(vertical)swap(i,j);
                    if(!inside(x+i,y+j)){ok=false;break;}
                    tile|=1u<<(5*i+j);
                }
                if(ok)for(int i=int(possible.size())-1;i>=0;i--)
                    if(!(possible[i]&tile))possible.push_back(possible[i]|tile);
            }
            for(auto &v:options[x])v.clear();
            for(Word t:possible)options[x][t&1].push_back(t);
        }
        table.assign(capacity,0);memo.assign(capacity/2,Record{});
        now.nodes.resize(2);
        now.id=extend(0,old.id,0);
        fprintf(stderr,"row %d %d %zu -> ",int(rev),y,now.nodes.size());
        now.compact();
        swap(now,old);
        fprintf(stderr,"%zu %.2f\n",old.nodes.size(),double(clock())/CLOCKS_PER_SEC);
    }
};
// Join the two tries a column at a time.
struct Bridge {
    const Trie &top,&bottom;
    struct Fail {int a=0,b=0; U pending=0;};
    vector<Fail> failures;
    vector<__uint128_t> start[64][15];
    int H,W;
    U all,high[16];
    U count=0;
    Bridge(const Trie &a,const Trie &b,int width,int height):top(a),bottom(b),
        failures(1<<24),H(height),W(width),all((1u<<H)-1){
        for(int i=0;i<16;i++){
            high[i]=0;
            for(int k=0;k<4;k++)if((i>>k)&1)high[i]|=1u<<(H-1-k);
        }
        // All copies contained in the gap. Root at the branch junction.
        for(int x=0;x<W;x++)for(int y=0;y<H;y++)
        for(int step:{1,-1})for(int turn:{1,-1})for(bool swapxy:{true,false}){
            int first=W,pos[6];
            for(int k=0;k<=5;k++){
                int dx=k==5?0:step*(k-1),dy=k==5?turn:0;
                if(swapxy)swap(dx,dy);
                int i=x+dx,j=y+dy;
                if(i<0||i>=W||j<0||j>=H){first=-1;break;}
                pos[k]=i*H+j;
                first=min(first,i);
            }
            if(first<0)continue;
            __uint128_t mask=0;
            for(int i:pos){
                if(i-first*H>=128)abort();
                mask|=__uint128_t(1)<<(i-first*H);
            }
            start[first][__builtin_ctzll(U(mask))].push_back(mask);
        }
    }
    bool fill(int x,int a,int b,__uint128_t m){
        U need=all&~m;
        if(!need)return join(x+1,a,b,m>>H);
        for(auto t:start[x][__builtin_ctzll(need)])
            if(!(t&m)&&fill(x,a,b,m|t))return true;
        return false;
    }
    bool join(int x,int a,int b,U m){
        if(x==W)return a==1&&b==1&&!m;
        if(!a||!b)return false;
        if(a==1||b==1)abort();
        auto &f=failures[(hashpair(a,b)^hashpair(m,m>>32))&(failures.size()-1)];
        if(f.a==a&&f.b==b&&f.pending==m)return false;
        ++count;
        if(count%100000000==0)fprintf(stderr,"joining %lu %.2f\n",count,double(clock())/CLOCKS_PER_SEC);
        const Arcs &t=top.nodes[a].next,&r=bottom.nodes[b].next;
        for(int i=0;i<16;i++)if(t[i]&&!(m&high[i])){
            U taken=m|high[i];
            for(int j=0;j<16;j++)if(r[j]&&!(taken&j)&&fill(x,t[i],r[j],taken|j))
                return true;
        }
        f={a,b,m};
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    int w=atoi(argv[1]),W=atoi(argv[2]),d=atoi(argv[3]),h=atoi(argv[4]);
    int b=W-d-h;
    if(w<=0||w>=W||W>=64||h<4||h>15||d<W-w||b<0)return 2;
    Trie result[2];
    for(int s:{1,0}){
        Transfer a;
        a.mirror=true;
        a.old.init(W);
        int depth=s?d:b;
        for(int y=0;y<depth;y++){
            a.step(y,w,W,s);
            printf("%lu ",a.old.count());fflush(stdout);
            if(!a.old.id){puts("NO");return 0;}
        }
        swap(a.old,result[s]);
    }
    Bridge q(result[1],result[0],W,h);
    bool ok=q.join(0,result[1].id,result[0].id,0);
    fprintf(stderr,"join %lu %.3f\n",q.count,double(clock())/CLOCKS_PER_SEC);
    puts(ok?"YES":"NO");
}
