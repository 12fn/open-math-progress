// Construct verified permutations directly, without generators or files.
// For a fixed root, each vertex at distance two belongs to a unique branch
// (one per root neighbour), with perfect matchings between distinct branches.
using Perm=array<uint8_t,50>;
Set image(const Perm& p,Set s){
    Set r=0;
    for(;s;s&=s-1)r|=bit(p[low(s)]);
    return r;
}
vector<Perm> perms;
void getPerms(){
    int nb[50][7],child[50][7][6];
    for(int r=0;r<50;r++){
        int j=0;
        for(Set x=adj[r];x;x&=x-1){
            int a=nb[r][j]=low(x), k=0;
            for(Set y=adj[a]^bit(r);y;y&=y-1)child[r][j][k++]=low(y);
            assert(k==6);
            ++j;
        }
    }
    // Matchings for the source, rooted at 0.
    int match[50][7];
    for(int i=0;i<7;i++)for(int v:child[0][i])
        for(int j=0;j<7;j++)if(j!=i){
            Set s=adj[v]&adj[nb[0][j]];
            assert(sizeOf(s)==1);
            match[v][j]=low(s);
        }
    for(int r=0;r<50;r++){
        array<int,7> order={0,1,2,3,4,5,6};
        do {
            // An assignment v -> w propagates along these matchings.
            for(int w:child[r][order[0]]){
                Perm p; p.fill(50);
                p[0]=r;
                for(int i=0;i<7;i++)p[nb[0][i]]=nb[r][order[i]];
                int queue[50], branch[50],n=1;
                queue[0]=child[0][0][0]; branch[0]=0; p[queue[0]]=w;
                bool ok=true;
                for(int i=0;i<n && ok;i++){
                    const int v=queue[i];
                    for(int j=0;j<7;j++)if(j!=branch[i]){
                        int u=match[v][j];
                        int a=low(adj[p[v]]&adj[p[nb[0][j]]]);
                        if(p[u]==50){p[u]=a;queue[n]=u;branch[n++]=j;}
                        else if(p[u]!=a){ok=false;break;}
                    }
                }
                if(!ok)continue;
                assert(n==42 && image(p,all)==all);
                for(int i=0;i<50;i++)assert(image(p,adj[i])==adj[p[i]]);
                perms.push_back(p);
                break; // one certified permutation per local choice suffices
            }
        }while(next_permutation(order.begin(),order.end()));
    }
    cout<<perms.size()<<" verified automorphisms\n";
}
