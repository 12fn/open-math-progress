// Finite stress test of the marking steps. Keep distinctness and no three
// collinear/concurrent, relax the further six-index general position condition.
// Check the outcome directly. Not used as an existence proof.
#define PLANES_LIBRARY
#include "planes.cpp"
void mark(Plane& G){
    const int n=G.n,q=G.q,u=rootlog(n),t=lg(n)+2*u+9;
    assert(t+2*u<=64 && t<q);
    Col flags=G.blank(),coverage{V(n),V(n)};
    array<V,2> base;
    // Maintain both arcs by rejection. Each new incident pair has to
    // avoid all 2-secants in both copies of the plane.
    for(int i=0;i<t;i++){
        int point,line,attempts=0;
        do{
            assert(attempts<50000);attempts++;
            point=G.random()%n;
            int pick=G.random()%(q+1);
            line=-1;
            G.neighbors(0,point,[&](int z){if(pick--==0)line=z;});
            assert(line>=0);
        }while(flags[0][point]>=0 || flags[1][line]>=0 ||
               coverage[0][point]>=2 || coverage[1][line]>=2);
        for(int b:{0,1}){
            int x=b?line:point;
            flags[b][x]=i;base[b].push_back(x);
            G.neighbors(b,x,[&](int z){coverage[1-b][z]++;});
        }
    }
    Col eligible=G.blank();
    for(int b:{0,1})for(int i=0;i<t;i++){
        int count=0;
        G.neighbors(1-b,base[1-b][i],[&](int z){
            if(coverage[b][z]==1 && flags[b][z]<0){
                assert(eligible[b][z]==-1);
                eligible[b][z]=i;++count;
            }
        });
        assert(count>=q+1-t);
    }
    int worst=0;
    {
        Words possible=G.read(eligible,t);
        for(int b:{0,1})for(int x=0;x<n;x++)if(flags[b][x]<0)
            worst=max(worst,t-__builtin_popcountll(possible[b][x]));
    }
    for(int trial=1;trial<=100;trial++){
        Col c=eligible;
        for(auto& a:c)for(int& j:a)if(j>=0 && (G.random()&1))j=-1;
        Words w=G.read(c,t);
        bool ok=true;
        int mult=0,minwt=t;
        for(int b:{0,1}){
            vector<pair<Bits,int>> buckets;
            set<pair<int,Bits>> listed;
            for(int x=0;x<n;x++){
                int i=flags[b][x];
                Bits word=w[b][x];
                if(i>=0){
                    if(word!=(Bits(1)<<i))ok=false;
                }else{
                    minwt=min(minwt,__builtin_popcountll(word));
                    if(minwt<=1)ok=false;
                }
                int group=eligible[b][x];
                if(group>=0 && !listed.emplace(group,word).second)ok=false;
                buckets.emplace_back(word,x);
            }
            sort(buckets.begin(),buckets.end());
            int many=0,slot=0;
            for(int j=0;j<n;j++){
                if(!j || buckets[j-1].first!=buckets[j].first)many=slot=0;
                mult=max(mult,++many);
                int &a=c[b][buckets[j].second];
                if(a<0)a=t+b*u+slot++;
            }
            if(mult>u)ok=false;
        }
        if(ok){
            G.verify(c,t+2*u);
            cout<<q<<" "<<(G.twist?"twisted":"field")<<" "<<t<<" "<<u<<" "<<worst
                <<" "<<minwt<<" "<<mult<<" "<<trial<<endl;
            return;
        }
    }
    abort();
}
int main(){
    cout<<"q model t u maxMissing minNoncentralWeight maxBucket trial"<<endl;
    for(auto [p,d,q]:vector<array<int,3>>{{3,4,81},{97,1,97},{11,2,121},{2,7,128},
         {13,2,169},{3,5,243},{2,8,256},{257,1,257},{17,2,289},{19,2,361},
         {509,1,509},{2,9,512},{23,2,529},{5,4,625},{3,6,729},{2,10,1024}}){
        Plane field(p,d,q,false);mark(field);
        if(d%2==0 && p>2){
            Plane other(p,d,q,true);
            mark(other);
        }
    }
}
