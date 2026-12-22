#include "joins.hpp"
using I = int64_t;
constexpr int M=4000000, T=1500, none=100000000;
const auto Q=listed();
vector<int> cap(M+1),ways(M+1),cost(M+1,none),via(M+1,-1);
vector<vector<int>> extras(33*T+1);

// Each unordered factorization once, including repeated factors.
void products(int x,int lo,int first){
    for(int j=lo;j<int(Q.size()) && Q[j]<=M/x;j++){
        int y=Q[j]*x, small=x==1?Q[j]:first;
        cap[y]=max(cap[y],small+1);
        ++ways[y];
        products(y,j,small);
    }
}
void grid(){
    int countU=0,countMulti=0,top=0;
    for(int w:ways){countU+=w>0;countMulti+=w>1;top=max(top,w);}
    cout<<"U through "<<M<<": "<<countU<<", multiple "<<countMulti<<", max ways "<<top<<"\n";
    assert(cap[6561]==82 && ways[6561]==2);
    assert(cap[15625]==126 && ways[15625]==2);
    int x=12000,first=0,low=1,high=1,count=0;
    for(int y=x;y<=M && x<300000;y++){
        if(cap[y]<26)continue;
        assert(100*y<=103*x);
        if(!first)first=y;
        else if(I(y)*low>I(x)*high)low=x,high=y;
        count++; x=y;
    }
    assert(first && x>=300000 && 10000LL*high<10065LL*low);
    cout<<"grid count "<<count<<" first "<<first<<" last "<<x
        <<" largest gap ratio "<<high<<"/"<<low<<"\n";
    for(I v:{M,M+1}){
        I gap=1800*(v-73406)-1751*v;
        assert(gap>=0 && v>=18*12000 && v>18*222222);
        cout<<"v="<<v<<" slack "<<gap<<"\n";
    }
    for(I n:{8000000,8000001}){
        I gap=65000*(n-73406)-64375*n;
        assert(gap>=0 && n>=650*12000 && 25*n>=650*73406);
        cout<<"n="<<n<<" slack "<<gap<<"\n";
    }
    assert(73406/25==2936 && 2936*3>26);
}

// For 17 full groups and up to h extra groups, unbounded knapsack
// by increasing available group size. Exactly j nonempty extras in row j.
void small(int t,int h){
    vector<vector<int>> best(h+1),end(h+1);
    for(int j=0;j<=h;j++){
        best[j].assign(1+j*t,none);
        end[j].assign(1+j*t,0);
    }
    best[0][0]=0;
    for(int g=1;g<=t;g++)if(cost[g]!=none){
        for(int j=1;j<=h;j++){
            for(int s=0;s<=(j-1)*g;s++){
                int candidate=best[j-1][s]+cost[g];
                if(candidate<best[j][s+g]){
                    end[j][s+g]=g;
                    best[j][s+g]=candidate;
                }
            }
        }
    }
    for(int j=0;j<=h;j++)for(int s=0;s<=j*t;s++){
        int v=17*t+s,b=1+17*cost[t]+best[j][s];
        if(b>=cost[v])continue;
        via[v]=t;cost[v]=b;
        int rest=s;
        extras[v].clear();
        for(int i=j;i>0;i--){
            int g=end[i][rest];
            assert(g>0 && g<=rest);
            extras[v].push_back(g);
            rest-=g;
        }
        assert(!rest);
    }
}

// For larger t only use the all-full groups and one Euclidean remainder.
// Feed the table in ascending t, so all consulted costs are already final.
void build(){
    for(int v=0;v<=M;v++){
        if(v<=1 || (v>=17 && v<=33) || v%486==243)
            via[v]=0,cost[v]=(v>1);
    }
    for(int t:Q)assert(t>16);
    for(int t=17;t<=M/17;t++){
        if(!cap[t] || cost[t]==none) continue;
        int limit=min(cap[t],33);
        if(t<=T) small(t,limit-17);
        else {
            int last=min(M,limit*t);
            for(int base=17*t;base<=last;base+=t){
                int prefix=1+(base/t)*cost[t], len=min(t,last-base+1);
                for(int j=0;j<len;j++){
                    int v=base+j, price=prefix+cost[j];
                    if(cost[v]>price) cost[v]=price,via[v]=t;
                }
            }
        }
    }
}

void replay(bool save){
    // Check every non-infinite entry independently by its decomposition.
    // Optional file format: v, upper bound (-1 if missing), N, t, full count,
    // followed by the positive extra sizes. Seeds have t=0. Missing t=-1.
    ofstream out;
    if(save){out.open("bounds.tsv");assert(out);}
    int lastMissing=-1,lastViolation=-1,nSeeds=0,nSmall=0,nLarge=0,worst=0;
    for(int v=0;v<=M;v++){
        int t=via[v],a=0;
        vector<int> g;
        if(t==-1){
            assert(cost[v]==none);
            lastMissing=v;
        }else if(t==0){
            assert((v<=1 && cost[v]==0) || (cost[v]==1 &&
                ((v>=17 && v<=33) || (v%243==0 && (v/243)%2==1))));
            nSeeds++;
        }else{
            assert(t>=17 && t<v && cap[t] && cost[t]<none);
            if(t<=T){a=17;g=extras.at(v);nSmall++;}
            else{a=v/t; if(v%t)g.push_back(v%t);nLarge++;}
            assert(a>=17 && a+int(g.size())<=min(33,cap[t]));
            I b=1+I(a)*cost[t],s=I(t)*a;
            for(int z:g){
                assert(1<=z && z<=t && cost[z]<none);
                s+=z;b+=cost[z];
            }
            assert(s==v && b==cost[v]);
        }
        if(t>=0 && v>=17)assert(6LL*cost[v]+1<=v);
        if(I(100)*(cost[v]+1)>v)lastViolation=v;
        if(v>=73406 && (!worst || v-100LL*(cost[v]+1)<worst-100LL*(cost[worst]+1)))worst=v;
        if(save){
            out<<v<<'\t'<<(t<0?-1:cost[v])<<'\t'<<cap[v]<<'\t'<<t<<'\t'<<a;
            for(int z:g)out<<'\t'<<z;
            out<<'\n';
        }
    }
    if(save){out.close();assert(out);}
    cout<<"entries: seeds "<<nSeeds<<" small "<<nSmall<<" large "<<nLarge
        <<" missing "<<M+1-nSeeds-nSmall-nLarge<<"\n";
    cout<<"last missing "<<lastMissing<<" last violation "<<lastViolation
        <<" least slack "<<worst-100LL*(cost[worst]+1)<<" at "<<worst<<" cost "<<cost[worst]<<"\n";
    assert(lastViolation==73405 && lastMissing==73405);
    for(int v:{73406,73407,222223,4000000})
        cout<<"bound("<<v<<")="<<cost[v]<<" via "<<via[v]<<"\n";
}

struct Witness{int d=0,x=0,y=0;}; // y negative indicates (a)
vector<int> Ds;
vector<int> eligible; // sizes of cut groups meeting the window constraint
bool shown=false;

// Scan all D in increasing order. For two cuts, intersect eligible sizes
// with the reflection about half the desired sum, testing both orientations.
Witness seek(int n){
    for(auto p=lower_bound(Ds.begin(),Ds.end(),(n+649)/650);
        p!=Ds.end() && 600*(*p)<=n;++p){
        int d=*p,m=25*d,s=n-600*d;
        I b=cost[m];
        if(s>=m){
            int r=s-m;
            I k=r/25;
            if(cost[r]<=k && k*(d+1-b)>=25*b+cost[r]) return {d,r,-1};
        }
        auto l=lower_bound(eligible.begin(),eligible.end(),max(0,s-m));
        auto h=upper_bound(eligible.begin(),eligible.end(),min(s,m));
        if(l==h)continue;
        --h;
        while(l<=h){
            int x=*l,y=*h;
            if(x+y<s){++l;continue;}
            if(x+y>s){if(l==h)break;--h;continue;}
            I k=x/25,j=y/25,room=k*j-24*b-cost[x]-cost[y];
            if(room>=(b-1)*k){
                if(room>=k*max(0,cost[y]-1))return {d,x,y};
                if(room>=j*max(0,cost[x]-1)){
                    if(!shown){
                        cout<<"asymmetric example n="<<n<<" D="<<d<<" c="<<b
                            <<" smaller "<<x<<" cost "<<cost[x]<<" larger "<<y<<" cost "<<cost[y]
                            <<" room "<<room<<" penalties "<<k*max(0,cost[y]-1)
                            <<" vs "<<j*max(0,cost[x]-1)<<"\n";
                        shown=true;
                    }
                    return {d,y,x};
                }
            }
            if(l==h)break;
            ++l;--h;
        }
    }
    return {};
}

void validate(int n,Witness w){
    // Recompute capacities directly in the variables of Lemma 3.
    I d=w.d,m=25*d,c=cost.at(m),r=w.x,z=w.y;
    assert(d>0 && cap.at(d)>=26 && c>=1 && c<none && r>=0 && r<=m);
    I k=r/25,c1=cost.at(r);
    assert(c1<=k);
    if(z<0){
        assert(n==25*m+r && k*d>25*c+c1-1+(c-1)*k);
    }else{
        assert(0<=z && z<=m && n==24*m+r+z);
        I j=z/25,c2=cost.at(z),A=24*c+c1+c2;
        assert(c2<=j && k*j>=A+(c-1)*min(k,j) && k*j>=A+max(I(0),c2-1)*k);
    }
}

void check_range(int start,int finish,bool save=false){
    int a=0,b=0,reverse=0;
    set<int> used;
    ofstream out;
    if(save){out.open("witnesses.tsv");assert(out);}
    for(int n=start;n<=finish;n++){
        auto w=seek(n);
        if(!w.d){cerr<<"no witness "<<n<<endl;abort();}
        validate(n,w);
        if(w.y<0)++a;else{++b;reverse+=w.x>w.y;}
        used.insert(w.d);
        if(n==start || n==finish)
            cout<<"n="<<n<<" D="<<w.d<<" cuts "<<w.x<<" "<<w.y<<" costs "
                <<cost[25*w.d]<<" "<<cost[w.x]<<" "<<(w.y<0?-1:cost[w.y])<<"\n";
        if(save)out<<n<<'\t'<<w.d<<'\t'<<w.x<<'\t'<<w.y<<'\n';
    }
    if(save){out.close();assert(out);}
    assert(a+b==finish-start+1);
    cout<<start<<".."<<finish<<" checked "<<a+b<<" a="<<a<<" b="<<b<<" reversed="<<reverse
        <<" distinct D "<<used.size()<<endl;
}

void negative_check(int n){
    // Exhaustive test independent of the two-pointer search.
    int one=0,two=0,usable=0;
    for(int d=1;d*600<=n;d++){
        int m=25*d;
        if(d*650<n || cap[d]<26 || cost[m]==none)continue;
        int s=n-24*m;
        I c=cost[m];
        cout<<"miss candidate D "<<d<<" c "<<c<<" sum "<<s<<"\n";
        if(s>=m){
            one++;
            int r=s-m;
            I k=r/25;
            assert(cost[r]>k || k*(d-c+1)<25*c+cost[r]);
        }
        for(int x=0;x<=m;x++){
            int y=s-x;
            if(y<0 || y>m)continue;
            two++;
            I a=x/25,b=y/25;
            if(a<cost[x] || b<cost[y])continue;
            usable++;
            I A=24*c+cost[x]+cost[y];
            cout<<"  eligible "<<x<<" + "<<y<<" product "<<a*b<<" A "<<A<<"\n";
            assert(a*b<A+(c-1)*min(a,b) || a*b<A+max(0,cost[y]-1)*a);
        }
    }
    cout<<"negative replay "<<n<<" one "<<one<<" ordered two "<<two<<" eligible "<<usable<<endl;
}

int main(int argc,char**argv){
    bool save=argc==2 && string(argv[1])=="--save";
    assert(argc==1 || save);
    products(1,0,0);grid();build();replay(save);
    for(int d=1;d<=8000000/600;++d)
        if(cap[d]>=26 && cost[25*d]!=none)Ds.push_back(d);
    for(int r=0;r<=25*(8000000/600);++r)if(cost[r]<=r/25)eligible.push_back(r);
    cout<<"candidate D "<<Ds.size()<<" eligible sizes "<<eligible.size()<<endl;
    check_range(1700000,8000000,save);
    check_range(1697376,1699999);
    auto miss=seek(1697375);
    cout<<"1697375 D="<<miss.d<<" (0 means no witness)"<<endl;
    assert(!miss.d);
    negative_check(1697375);
    // Runs below the threshold, added after the second-machine review.
    for(auto r:{pair<int,int>{1168537,1560650},{912987,1151928},{557698,796250},{407065,508950},{116376,190304}})check_range(r.first,r.second);
}
