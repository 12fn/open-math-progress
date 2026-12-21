// Independent dense bit-mask solver. A coordinate is a residual edge.
// Its local bits index the 4-cliques containing it. Picking clique t
// deletes from every coordinate all cliques meeting t in at least 2 points.
constexpr int cols=252;
using Word=uint64_t;
using State=array<Word,cols>;
struct Choice {U vertices; array<int,6> pairs;};
vector<Choice> options;
vector<State> allowed;
int listAt[cols][64];
long long visits;
bool cover(const State &a,int left) {
    if(!left)return true;
    ++visits;
    int pivot=-1,few=65;
    for(int i=0;i<cols;i++) {
        int k=popcount(a[i]);
        if(!k)return false;
        if(k<few){few=k;pivot=i;}
    }
    require(few<64,"no live coordinate");
    for(Word b=a[pivot];b;b&=b-1) {
        int t=listAt[pivot][countr_zero(b)];
        State child;
        for(int i=0;i<cols;i++)
            child[i]=a[i]&allowed[t][i];
        // Already covered coordinates have the sentinel all ones.
        // Restore them after intersecting (no real coordinate has 64 rows).
        for(int i=0;i<cols;i++) if(a[i]==~Word(0))child[i]=~Word(0);
        for(int j:options[t].pairs)child[j]=~Word(0);
        if(cover(child,left-6))return true;
    }
    return false;
}
void exclude(const Graph &g) {
    int col[28][28];
    int used=0;
    options.clear();
    for(int i=0;i<28;i++)for(int j=0;j<i;j++) {
        if((g[i]&one(j)) || (g[i]&g[j]))col[i][j]=-1;
        else col[i][j]=used++;
    }
    require(used==cols,"wrong residue");
    for(int i=0;i<28;i++)for(int j=0;j<i;j++)
    for(int k=0;k<j;k++)for(int r=0;r<k;r++) {
        Choice t={one(i)|one(j)|one(k)|one(r),
                  {col[i][j],col[i][k],col[i][r],col[j][k],col[j][r],col[k][r]}};
        if(*min_element(t.pairs.begin(),t.pairs.end())>=0)options.push_back(t);
    }
    State initial{};
    vector<array<Word,6>> flags(options.size());
    for(int t=0;t<(int)options.size();t++) {
        for(int h=0;h<6;h++) {
            int j=options[t].pairs[h];
            int k=popcount(initial[j]);
            require(k<63,"mask capacity");
            listAt[j][k]=t;
            flags[t][h]=Word(1)<<k;
            initial[j]|=flags[t][h];
        }
    }
    allowed.resize(options.size());
    for(int i=0;i<(int)options.size();i++) {
        allowed[i].fill(~Word(0));
        for(int j=0;j<(int)options.size();j++)
            if(popcount(options[i].vertices&options[j].vertices)>=2)
                for(int h=0;h<6;h++)
                    allowed[i][options[j].pairs[h]]&=~flags[j][h];
    }
    visits=0;
    require(!cover(initial,cols),"COVER FOUND");
    cout<<options.size()<<" cliques, no cover, "<<visits<<" calls"<<endl;
}
