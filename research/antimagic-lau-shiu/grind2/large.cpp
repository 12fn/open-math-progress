// Constructive version of Section 4. Pipe the binary output into streamcheck.
// C++17 on a little-endian host with 32-bit int and __int128.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using I = int64_t;
using V = vector<int>;
using S = vector<I>;
using W = __int128;
static_assert(sizeof(int)==4);

void need(bool ok,const char* message) {
    if (!ok) throw runtime_error(message);
}
int evenCeil(I v, int scale) { return int(2*((v+2*scale-1)/(2*scale))); }
V sequence(int n) { V x(n); iota(x.begin(),x.end(),0); return x; }
V ordered(const S& change) {
    V up,down,ans;
    for(int i=0;i<int(change.size());i++) (change[i]>0?up:down).push_back(i);
    I sum=0;
    while (!up.empty() || !down.empty()) {
        auto &v=(sum>0||up.empty())?down:up;
        need(!v.empty(),"inconsistent margins");
        ans.push_back(v.back());
        sum+=change[v.back()];
        v.pop_back();
    }
    need(!sum,"nonzero total change");
    return ans;
}
struct Move { int left,right,dist; };
struct Reservation {
    int first,second,active;
    bool full;
    vector<unsigned char> keep;
    vector<Move> moves;
    Reservation(int i,int j,int g,bool f):first(i),second(j),active(g),full(f){}
};

struct Construction {
    int a,b,m,N,q,D,L,C,rounds,P;
    bool top,complement,extra;
    I zNum,K,gamma,third,Nz,NF;
    S type,U,path;
    int high;
    vector<V> block;
    V side[2],toV;
    vector<S> margins;
    S score[2];
    array<V,3> members;
    V which;
    vector<Reservation> pairs[2];
    V inPair;
    int original(int j,int r) const { return j*N+1+r; }
    bool present(int j,int r) const { return block[j][r]==original(j,r); }
    I twiceCentre(int j) const {return I(2*j+1)*N+1;}
    Construction(int aa,int bb,int mm):a(aa),b(bb),m(mm) {
        need(a>=2&&a<=100000&&a%2==0&&b>=3&&b<=10000&&b%2&&m>b&&m%2
             &&m<=4*b-1&&3*m+4>=4*b,"bad parameters");
        need(I(a)*b*(2*m+1)<=350000000,"edge count exceeds implementation limit");
        N=a*b;q=N*(2*m+1);D=(m-b)&-(m-b);
        top=m==4*b-1;complement=m<2*b;
        extra=top&&a>=6;
        need(a%D==0&&b>=(top&&a==4?2900:900)&&(!top||a>=4),"outside Section 4");
        L=top?(a==4?128:32):8;C=top?L+2:14;
        rounds=3*C/2;P=3*rounds+31;
    }
    void targets() {
        // Section 4.1. X and z are represented with denominator D.
        K=I(2*m+2)*N+1;
        gamma=complement?I(m+1-2*b)*(q+1):0;
        zNum=top?(I(a==4?17:4)+(4*a+b-1)/b)*D+1:1;
        Nz=I(N/D)*zNum;
        I X=I(b)*(K*D-zNum);
        I aX=(a/D)*X;
        high=top?1:int(aX%a);
        need(high>0&&high<a,"type counts");
        I diff=1;
        if(top) {
            I bound=I(b)*a*(20*zNum+(extra?22:21)*D),den=I(20)*D*(a-2);
            I start=(bound+den-1)/den;
            diff=start+(aX-start%a)%a;
        }
        I low=(aX-high*diff)/a;
        type.assign(a,low);
        fill(type.begin(),type.begin()+high,low+diff);
        I T2=2*low+diff;
        U.resize(a);path.resize(a);
        third=N+1+I(m+b)*K+I(m-b)*zNum/D-gamma-T2;
        NF=0;
        for(int c=0;c<a;c++) {
            U[c]=gamma+T2-type[c];
            I p2=I(b)*(N+1)+I(b)*(m-b)*zNum/D-I(b+m)*(type[c]-b*K);
            need(p2%2==0,"path integrality");
            path[c]=p2/2;
            NF+=b*U[c];
        }
        NF-=I(N)*((I(m+1)*(m+1)*N+m+1)/2);
        need(NF>0,"endpoint adjustment");
    }
    void baseBlocks() {
        // Section 4.2. Store label blocks by their original numbers.
        block.resize(2*m+1);
        for(int j=0;j<=2*m;j++) {
            block[j].resize(N);iota(block[j].begin(),block[j].end(),j*N+1);
        }
        int last=(m+L-1)/L*L;
        S e(last+1);
        for(int j=1;j<=m;j++)e[j]=(m-j+1)*Nz;
        struct Task {int i,j,n,first,last;};
        vector<Task> work;
        int off=0;
        const int t=N/8;
        for(int l=L;l;l/=2) {
            int size=int(l==L?(I(m)*zNum+D*l-1)/(D*l):2+(2*zNum+D-1)/D)+6;
            need(off+size<=N/2-2*t,"swap band too wide");
            for(int j=l;j<=last;j+=l) {
                I E=*min_element(e.begin()+j-l+1,e.begin()+j+1);
                int n=int(E/(I(l)*N));
                if(!n)continue;
                need(j<=m&&n<=size-6,"dyadic count");
                for(int k=j-l+1;k<=j;k++)e[k]-=I(n)*l*N;
                int first=t+off+((j/l)%2?0:N/2);
                work.push_back({j-l,j,n,first,first+size});
            }
            off+=size;
        }
        for(int j=1;j<=m;j++)if(e[j]) {
            need(e[j]>0&&e[j]<N,"remainder outside block");
            swap(block[j-1][N-1],block[j][e[j]-1]);
        }
        for(auto w:work) {
            for(int r=w.first;r<w.last&&w.n;r++) {
                if(!present(w.i,r)||!present(w.j,r)||(!w.i&&!present(0,N-1-r))) continue;
                swap(block[w.i][r],block[w.j][r]);w.n--;
            }
            need(!w.n,"unplaced dyadic swap");
        }
        for(int j=1;j<=m;j++) {
            side[0].push_back(j);
            side[1].push_back(2*m+1-j);
        }
        int G=top?3:11;
        int tuning=m-(G-1)/2;
        if(tuning%2==0)G+=2,tuning--;
        I J=top?0:(4*NF-5LL*N*N)/(4LL*N*N),rem=J;
        int count=0;
        auto flip=[&](int g){
            int j=m-(g-1)/2;
            swap(side[0][j-1],side[1][j-1]);
            rem-=g;count++;
        };
        if(!top) {
            for(int g=2*m-1;g>=9;g-=2)if(g!=G&&rem>=g+3)flip(g);
            bool ok=false;
            for(int mask=0;mask<16;mask++) {
                int total=0;
                for(int k=0;k<4;k++)if((mask>>k)&1)total+=2*k+1;
                if(total==rem) {
                    for(int k=0;k<4;k++)if((mask>>k)&1)flip(2*k+1);
                    ok=true;break;
                }
            }
            need(ok&&!rem,"whole flips");
        }
        I NR=NF-J*N*N-count*Nz;
        int k=int((NR+I(G)*N/2)/(I(G)*N));
        need(k>0,"tuning count");
        I left=NR-I(k)*G*N;
        // Only two different signed offsets are needed. Use a cursor per offset.
        int d=int(left/k);
        if(left<0&&left%k)d--;
        int upperCount=int(left-I(k)*d);
        int v=2*m+1-tuning;
        for(int flag=0;flag<2;flag++) {
            int delta=d+flag,want=flag?upperCount:k-upperCount;
            for(int offset:{t,N/2+t}) {
                int end=offset+N/2-2*t;
                for(int r=offset;r<end&&want;r++) {
                    if(r+delta<offset||r+delta>=end)continue;
                    if(!present(tuning,r)||!present(v,r+delta))continue;
                    swap(block[tuning][r],block[v][r+delta]);
                    want--;
                }
            }
            need(!want,"unplaced tuning swap");
        }
        for(int j=0;j<m;j++) {
            I both=0;
            for(int s:{0,1})both=accumulate(block[side[s][j]].begin(),block[side[s][j]].end(),both);
            need(both==accumulate(type.begin(),type.end(),I(0)),"column total");
        }
    }
    void roundMargins() {
        // Two row types suffice. Distribute the round-ups cyclically within each type.
        margins.assign(2*m+1,S(a));
        margins[0]=path;
        S wanted(a);
        for(int c=0;c<a;c++)wanted[c]=b*U[c]-path[c];
        I all=accumulate(wanted.begin(),wanted.end(),I(0));
        I den=I(a)*m;
        V hi(m),space(m),num(m);
        I left=wanted[0]*high;
        for(int j=0;j<m;j++) {
            int u=side[0][j];
            I total=accumulate(block[u].begin(),block[u].end(),I(0));
            int cap[2]={0,0};
            for(int c=0;c<a;c++) {
                I exact=total*m+a*wanted[c]-all;
                need(exact>=0,"margin sign");
                margins[u][c]=exact/den;
                cap[c>=high]+=int(exact%den!=0);
                if(c<high)left-=margins[u][c];
            }
            num[j]=int(total-accumulate(margins[u].begin(),margins[u].end(),I(0)));
            hi[j]=max(0,num[j]-cap[1]);
            space[j]=min(cap[0],num[j])-hi[j];
            left-=hi[j];
        }
        int ic=0,il=0;
        for(int j=0;j<m;j++) {
            int u=side[0][j],v=side[1][j];
            int more=int(min<I>(space[j],left));
            need(more>=0,"round-up count");
            left-=more;hi[j]+=more;
            for(int k=0;k<hi[j];k++)margins[u][ic++%high]++;
            for(int k=0;k<num[j]-hi[j];k++)margins[u][high+il++%(a-high)]++;
            for(int c=0;c<a;c++)margins[v][c]=type[c]-margins[u][c];
        }
        need(!left&&ic%high==0&&il%(a-high)==0,"rounding");
    }
    void schedule() {
        which.resize(b);
        int h=(b-3)/2;
        int row=0;
        for(int g=0;g<3;g++)for(int k=0;k<1+2*(h/3+(g<h%3));k++) {
            which[row]=g;members[g].push_back(row++);
        }
        int G=top?3:11;
        int tuning=m-(G-1)/2;
        if(tuning%2==0)tuning--;
        V light;
        for(int i=1;i<=m;i+=2)if(i!=tuning)light.push_back(i-1);
        need(int(light.size())>=6*P,"not enough columns");
        inPair.assign(m,0);
        for(int s:{0,1}) {
            score[s].assign(N,0);
            int cursor=0;
            for(int g=0;g<3;g++)for(int k=0;k<P;k++) {
                int j=light[cursor++],j2=light[cursor++];
                pairs[s].emplace_back(side[s][j],side[s][j2],g,k<3*rounds);
                inPair[j]=inPair[j2]=1;
            }
        }
    }
    void reserveRanks(Reservation &p) {
        int h=b-int(members[p.active].size());
        int want=a*h/2;
        p.keep.assign(N,0);
        int len=135*N/1000;
        int first=p.full?N/2-len:0;
        for(int pass=0;pass<2;pass++)for(int r=0;r<N/2&&want;r++) {
            bool prefer=p.full?r<33*N/100:r>=N/2-325*N/1000;
            if(prefer!=(pass==0)||(r>=first&&r<first+len))continue;
            int s=N-1-r;
            if(!present(p.first,r)||!present(p.first,s)||!present(p.second,r)||!present(p.second,s))continue;
            p.keep[r]=p.keep[s]=1;want--;
        }
        need(!want,"insufficient common ranks");
    }
    vector<V> allocate(int j,const Reservation* p) {
        // Output the unreserved labels of a block, by copy.
        int size=p?int(members[p->active].size()):b;
        int s=p?evenCeil(28LL*b,100):evenCeil(488LL*b,1000);
        int len=p?135*N/1000:N/8;
        int first=p&&p->full?N/2-len:0;
        vector<V> out(a);
        S delta=margins[j];
        vector<unsigned char> used(N),stock(N);
        if(p)used=p->keep;
        for(I &v:delta)v-=I(b-size+s)*twiceCentre(j)/2;
        auto take=[&](int c,int label) { out[c].push_back(label);delta[c]-=label; };
        if(!j) {
            V changed;
            for(int r=0;r<N;r++)if(!present(0,r)) {
                need(present(0,N-1-r),"missing matching reflection");
                changed.push_back(r);used[r]=used[N-1-r]=1;
            }
            sort(changed.begin(),changed.end(),[&](int x,int y){
                return block[0][x]-x>block[0][y]-y;
            });
            // Twice the high quota and the total. The original matching mean is a half-integer.
            I needHigh=2*path[0]-I(b)*(N+1),total=2*I(m)*Nz;
            int hcount=0,lowcount=0;
            for(int k=0;k<int(changed.size());k++) {
                // One high copy on the boundary. All other quotas are equal.
                int c=k%a;
                if(top) {
                    int now=int(W(k+1)*needHigh/total);
                    if(now>hcount) { c=0;hcount++; }
                    else c=1+lowcount++%(a-1);
                }
                int r=changed[k];
                take(c,block[0][r]);take(c,block[0][N-1-r]);
            }
        }
        int nstock=0;
        auto pairFree=[&](int x) {
            return !used[x]&&!used[N-1-x]&&present(j,x)&&present(j,N-1-x);
        };
        auto addPair=[&](int x){
            need(pairFree(x)&&!stock[x],"bad stock pair");
            stock[x]=stock[N-1-x]=used[x]=used[N-1-x]=1;
            nstock+=2;
        };
        int quad=119*N/1000;
        for(int r=first;r<first+len;r++)if(pairFree(r)) {
            if(!p&&!pairFree(r+N/2))continue;
            addPair(r);
            if(!p&&quad) { addPair(r+N/2);quad--; }
        }
        if(!p)need(!quad,"stock of quadruples");
        for(int r=0;r<N/2&&nstock<a*s;r++)if(pairFree(r))addPair(r);
        need(nstock==a*s,"stock size");
        if(j) {
            V remain;
            for(int i=0;i<N;i++)if(!used[i])remain.push_back(block[j][i]);
            need(int(remain.size())==(size-s)*a,"spoke slot count");
            sort(remain.begin(),remain.end());
            S cur(a);
            V perm=sequence(a);
            for(int k=0;k<size-s;k++) {
                sort(perm.begin(),perm.end(),[&](int c,int d){return cur[c]>cur[d];});
                for(int i=0;i<a;i++) {
                    int c=perm[i],x=remain[a*k+i];cur[c]+=x;take(c,x);
                }
            }
        } else {
            int r=0;
            auto next=[&](){
                while(r<N/2&&used[r])r++;
                need(r<N/2&&pairFree(r),"intact pairs");
                return r++;
            };
            for(int c=0;c<a;c+=2) {
                int t=next();take(c,1+t);take(c+1,N-t);
            }
            for(int c=0;c<a;c++)while(int(out[c].size())<b-s) {
                int t=next();take(c,1+t);take(c,N-t);
            }
            for(;r<N/2;r++)need(used[r],"unused matching rank");
        }
        auto transfer=[&](int x,int y,int r,int t){
            // The copy x receives a net increase t-r, y the opposite.
            need(stock[r]&&stock[t]&&r+t!=N-1&&r!=t,"bad transfer");
            stock[r]=stock[N-1-r]=stock[t]=stock[N-1-t]=0;
            out[x].push_back(original(j,t));out[x].push_back(original(j,N-1-r));
            out[y].push_back(original(j,r));out[y].push_back(original(j,N-1-t));
        };
        V ord=ordered(delta);
        int d=p?(extra?67*N/1000:6*N/100):N/2;
        int unit=p?d:64*N/1000;
        int k=first;
        for(int pass=0;pass<2;pass++) {
            I prefix=0;
            for(int i=0;i<a-1;i++) {
                int x=ord[i],y=ord[i+1];prefix+=delta[x];
                if(prefix<0)swap(x,y);
                if(!pass) {
                    int r=int(abs(prefix)%d);
                    while(r) {
                        int step=min(unit,r);
                        int t=first;
                        while(t+step<first+len&&(!stock[t]||!stock[t+step]))t++;
                        need(t+step<first+len,"short transfer");
                        transfer(x,y,t,t+step);r-=step;
                    }
                } else for(int step=0;step<abs(prefix)/d;step++) {
                    int end=p?first+d:N/8;
                    while(k<end&&(!stock[k]||!stock[k+d]))k++;
                    need(k<end,"long transfer");
                    transfer(x,y,k,k+d);k++;
                }
            }
        }
        int r=0;
        for(int c=0;c<a;c++) {
            while(int(out[c].size())<size) {
                while(r<N/2&&!stock[r])r++;
                need(r<N/2,"stock exhausted");
                out[c].push_back(original(j,r));
                out[c].push_back(original(j,N-1-r));r++;
            }
            need(int(out[c].size())==size,"slots exhausted");
            need(accumulate(out[c].begin(),out[c].end(),I(0))+I(b-size)*twiceCentre(j)/2
                 ==margins[j][c],"wrong block sum");
        }
        return out;
    }
    void arrange(int j,int s,const Reservation* p=nullptr) {
        vector<V> data=allocate(j,p);
        V slots=p?members[p->active]:sequence(b);
        for(int c=0;c<a;c++) {
            V &x=data[c];
            sort(x.begin(),x.end());
            auto order=[&](int t,V &idx){
                sort(idx.begin(),idx.end(),[&](int i,int h){
                    return score[t][c*b+i]>score[t][c*b+h];
                });
            };
            order(s,slots);
            if(j==0) {
                V v=sequence(b);order(1,v);
                for(int k=0;k<b;k++){
                    int r=c*b+v[k];
                    toV[c*b+slots[k]]=r;
                    score[1][r]+=2LL*x[k]-twiceCentre(0);
                }
            }
            for(int k=0;k<int(slots.size());k++) {
                int r=c*b+slots[k];block[j][r]=x[k];
                score[s][r]+=2LL*x[k]-twiceCentre(j);
            }
        }
    }
    void planRows(int s) {
        int d=(67*N+99)/100;
        auto &arr=pairs[s];
        for(int c=0;c<a;c++) {
            S delta(score[s].begin()+c*b,score[s].begin()+(c+1)*b);
            I total=accumulate(delta.begin(),delta.end(),I(0));
            need(total%b==0,"fractional mean");
            for(I &v:delta) {
                need((total/b-v)%2==0,"fractional row transfer");
                v=(total/b-v)/2;
            }
            V ord=ordered(delta);
            S f(b);I sum=0;
            V group(b);
            for(int i=0;i<b;i++) {
                sum+=delta[ord[i]];f[i]=sum;
                int g=0;
                while(g==which[ord[i]]||g==which[ord[(i+1)%b]])g++;
                group[i]=g;
            }
            I shift=(*min_element(f.begin(),f.end())+*max_element(f.begin(),f.end()))/2;
            for(I &x:f)x-=shift;
            for(int g=0;g<3;g++) {
                int k=0;
                while(which[ord[k]]!=g)k++;
                V count(31),full(rounds);
                vector<unsigned> busy(b);
                int h=b-int(members[g].size());
                for(int j=0;j<b;j++){
                    int t=(j+k)%b;
                    if(group[t]!=g)continue;
                    int left=ord[t],right=ord[(t+1)%b];
                    I x=f[t];
                    if(x<0)swap(left,right),x=-x;
                    int q1=int((x+d/2)/d);
                    need(q1<=rounds,"too many full steps");
                    for(int z=0;z<q1;z++){
                        int idx=g*P+3*z+full[z]++%3;
                        arr[idx].moves.push_back({left+c*b,right+c*b,d});
                    }
                    int rem=int(x-I(q1)*d);
                    if(!rem)continue;
                    if(rem<0)swap(left,right),rem=-rem;
                    int z=0;
                    for(;z<31;z++){
                        auto &p=arr[g*P+3*rounds+z];
                        if(((busy[left]|busy[right])>>z)&1u)continue;
                        if(count[z]>=h/4||int(p.moves.size())>=N/32)continue;
                        busy[left]|=1u<<z;busy[right]|=1u<<z;
                        count[z]++;p.moves.push_back({left+c*b,right+c*b,rem});
                        break;
                    }
                    need(z<31,"no remainder pair");
                }
            }
        }
    }
    void fillPair(Reservation& p){
        const int d=(67*N+99)/100;
        auto &avail=p.keep;
        V assigned(N,-1),extra;
        int cursor=0,move=0,pos=0;
        for(int c=0;c<a;c++){
            extra.clear();
            int spare=-1;
            while(move<int(p.moves.size())&&p.moves[move].left/b==c) {
                auto [i,j,t]=p.moves[move++];
                int r;
                if(p.full&&spare!=-1) {
                    r=spare;spare=-1;
                } else {
                    if(p.full) {
                        while(cursor<(N-d)/2&&(!avail[cursor]||!avail[cursor+d]))cursor++;
                        need(cursor<(N-d)/2,"row quadruples");
                        r=cursor++;spare=N-1-r-t;
                    } else {
                        int l=N/2-325*N/1000,h=N-l;
                        r=l;
                        while(r+t<h&&(!avail[r]||!avail[r+t]||r+r+t==N-1))r++;
                        need(r+t<h,"row remainder ranks");
                        extra.push_back(N-1-r);extra.push_back(N-1-r-t);
                    }
                    avail[r]=avail[N-1-r]=avail[r+t]=avail[N-1-r-t]=0;
                }
                need(assigned[i]<0&&assigned[j]<0,"repeated row");
                assigned[i]=r;assigned[j]=r+t;
            }
            if(spare!=-1) {extra.push_back(spare);extra.push_back(spare+d);}
            // Record empty slots. Defer the arbitrary pairs until all moves
            // in all copies have their ranks.
            for(int i=0;i<b&&!extra.empty();i++)if(which[i]!=p.active&&assigned[c*b+i]<0) {
                assigned[c*b+i]=extra.back();extra.pop_back();
            }
            need(extra.empty(),"missing space for reflected ranks");
        }
        need(move==int(p.moves.size()),"move order");
        for(int c=0;c<a;c++) {
            int spare=-1;
            for(int i=c*b;i<(c+1)*b;i++)if(which[i%b]!=p.active){
                if(assigned[i]<0) {
                    if(spare!=-1) { assigned[i]=spare;spare=-1; }
                    else {
                        while(pos<N/2&&!avail[pos])pos++;
                        need(pos<N/2,"arbitrary pairs");
                        assigned[i]=pos++;spare=N-1-assigned[i];
                    }
                }
                block[p.first][i]=original(p.first,assigned[i]);
                block[p.second][i]=original(p.second,N-1-assigned[i]);
            }
            need(spare==-1,"incomplete pairing");
        }
        for(auto [i,j,t]:p.moves)swap(block[p.first][i],block[p.first][j]);
    }
    void construct() {
        targets();baseBlocks();roundMargins();schedule();
        for(int s:{0,1})for(auto &p:pairs[s]){
            reserveRanks(p);arrange(p.first,s,&p);arrange(p.second,s,&p);
        }
        toV.resize(N);arrange(0,0);
        for(int j=0;j<m;j++)if(!inPair[j])
            for(int s:{0,1})arrange(side[s][j],s);
        for(int s:{0,1}){
            planRows(s);
            for(auto &p:pairs[s])fillPair(p);
        }
    }
    void emit(){
        // Header, matching, then U and V lists for each successive column.
        int header[]={a,b,m};
        cout.write(reinterpret_cast<const char*>(header),12);
        V buffer(N);
        auto write=[&](int j,int s){
            for(int i=0;i<N;i++){
                int label=block[j][s?toV[i]:i];
                buffer[i]=complement?q+1-label:label;
            }
            cout.write(reinterpret_cast<const char*>(buffer.data()),4*N);
        };
        write(0,0);
        for(int j=0;j<m;j++)for(int s:{0,1})write(side[s][j],s);
        need(bool(cout),"write failed");
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    if(argc!=4){cerr<<"Usage: large A B M | streamcheck\n";return 2;}
    try{
        Construction job(stoi(argv[1]),stoi(argv[2]),stoi(argv[3]));
        job.construct();job.emit();
    } catch(const exception& e) {cerr<<e.what()<<'\n';return 1;}
}
