#include "joins.hpp"
// Words are held in traversal order. Single-cut joins concatenate rotations.
// Only the attachment needs multiple cuts on the same incoming circle.
using Word=vector<uint16_t>;
struct Circle {Word word; int start;}; // start of a retained window
array<Word,34> row;
constexpr int D=27, full=675;
constexpr Six lambda={1,4,12,13,17,18};

void pairs(const Word& w,int n){
    int size=w.size();
    assert(size==n*(n-1));
    vector<uint8_t> mask(size_t(n)*n);
    for(int i=0;i<size;i++){
        int a=w[i];assert(a<n);
        for(int d=1;d<=3;d++){
            int b=w[i+d>=size?i+d-size:i+d];
            assert(b<n && a!=b);
            auto& m=mask[size_t(n)*a+b];
            int bit=1<<(d-1);
            assert(!(m&bit));
            m|=bit;
        }
    }
    for(int a=0;a<n;a++)for(int b=0;b<n;b++)
        assert(mask[size_t(n)*a+b]==(a==b?0:7));
}

void read_rows(){
    ifstream input("checks/rows.txt");
    for(int v=17;v<=33;v++){
        int n;input>>n;assert(input && n==v);
        vector<int> pattern(v-1);
        for(int& i:pattern){input>>i; assert(input && i>=0 && i<v-1);}
        auto& w=row[v];
        for(int j=0;j<v-1;j++){
            w.push_back(v-1);
            for(int letter:pattern)w.push_back((letter+j)%(v-1));
        }
        pairs(w,v);
        for(int i:{0,v})
            assert(set<int>(w.begin()+i,w.begin()+i+6).size()==6);
        assert(v>=6 && v+6<=int(w.size()));
    }
}

// Check the counterexample to the weak reading of 'collection'.
void strong_example(){
    ifstream input("checks/strong.txt");
    vector<int> w;
    int x;
    while(input>>x){assert(x>=0 && x<27);w.push_back(x);}
    assert(input.eof() && w.size()==729);
    assert(set<int>(w.begin()+1,w.begin()+7).size()==6);
    for(int d=1;d<=3;d++){
        array<int,729> count{};
        for(int i=0;i<729;i++)count[27*w[i]+w[(i+d)%729]]++;
        for(int z:count)assert(z==1);
    }
    cout<<"strong 27 has a distinct window at 1 and all 729 pairs per lag, including 27 equal pairs"<<endl;
}

// Return a rotated word starting just after its first cut, with letters
// numbered in order of first appearance (from the uncut origin).
Word simple(int v){
    Word w=row[v];
    vector<int> ids(v,-1);
    int fresh=0;
    for(auto& z:w){
        if(ids[z]==-1)ids[z]=fresh++;
        z=ids[z];
    }
    assert(fresh==v);
    rotate(w.begin(),w.begin()+3,w.end());
    return w;
}

// Map a pair of disjoint six-windows to 0..5 and request, respectively.
// Enumerate all disjoint positions, including wrapped windows.
Circle match_two(int v,Six request){
    const Word& w=row[v];
    int n=w.size();
    for(int i=0;i<n;i++)for(int d=6;d<=n-6;d++){
        int mapTo[33],from[33];
        fill_n(mapTo,v,-1);fill_n(from,v,-1);
        bool ok=true;
        for(int j=0;j<12;j++){
            int a=w[(i+(j<6?0:d)+j%6)%n], b=j<6?j:request[j-6];
            assert(b>=0 && b<v);
            if((mapTo[a]!=-1 && mapTo[a]!=b) || (from[b]!=-1 && from[b]!=a)){
                ok=false;break;
            }
            mapTo[a]=b;from[b]=a;
        }
        if(!ok)continue;
        int freeId=0;
        for(int a=0;a<v;a++)if(mapTo[a]<0){
            while(from[freeId]!=-1)++freeId;
            mapTo[a]=freeId++;
        }
        Word answer(n);
        for(int j=0;j<n;j++)answer[j]=mapTo[w[(i+3+j)%n]];
        for(int j=0;j<6;j++){
            assert(answer[(n-3+j)%n]==j);
            assert(answer[d-3+j]==request[j]);
        }
        return {move(answer),d-3};
    }
    abort();
}

struct FastPlan{
    Join join=fast();
    vector<int> order=join.orbit();
    array<Circle,34> zero;
    array<Word,34> regular;
    array<Circle,25> marked;
    array<int,625> mark{};
    array<int,25> route{};
    array<Six,25> directions{};
    FastPlan(){
        for(int v=17;v<=33;v++){
            zero[v]=match_two(v,{6,7,8,9,10,11});
            regular[v]=simple(v);
        }
        auto& F=join.f;
        array<Six,25> points;
        set<int> images;
        for(int t=0;t<25;t++){
            route[t]=F.add(23,F.add(t%5,F.mul(14,t/5)));
            images.insert(route[t]);
            if(!t){
                for(int j=0;j<6;j++)points[0][j]=25*25+lambda[j];
                continue;
            }
            int t2=F.mul(t,t),t4=F.mul(t2,t2),t5=F.mul(t,t4);
            int k=F.inv(t)+25*t4;
            assert(k>0 && !mark[k]);
            mark[k]=t;
            for(int j=0;j<6;j++){
                int denom=F.sub(F.mul(t,lambda[j]),t5);
                int dir=denom?F.inv(denom):25;
                directions[t][j]=dir;
                points[t][j]=25*dir+F.form(dir,k);
            }
            marked[t]=match_two(26,directions[t]);
        }
        assert(images.size()==25);
        for(int a=0;a<3;a++)for(int b=3;b<=3+a;b++){
            set<pair<int,int>> x,y;
            for(int t=0;t<25;t++){
                x.emplace(points[t][a],points[t][b]);
                y.emplace(points[t][a],points[route[t]][b]);
            }
            assert(x.size()==25 && x==y);
        }
        cout<<"rows 17..33, all secondary windows, 24 marked patterns, 6 switch lists OK"<<endl;
    }
};

// A collection with one transversal circle and one B per internal group.
// Group letters are local indices until the global window renaming.
vector<Circle> collection(const Join& join,int a,int extra){
    int t=join.f.q,groups=a+(extra>0),v=a*t+extra;
    assert(a>=17 && (extra==0 || (extra>=17 && extra<=t)));
    auto dirs=join.extend(groups);
    Word cross;
    int watch=-1;
    auto order=join.orbit();
    for(int k:order){
        vector<int> labels;
        for(int g=0;g<groups;g++){
            int index=g*t+join.f.form(dirs[g],k);
            if(index<v)labels.push_back(index);
        }
        int w=labels.size();
        assert(w>=17 && w<=33);
        Word layout=simple(w);
        if(k==0){
            // Since w <= a+1 here, the standard numbering almost suffices.
            // Explicitly keep all secondary letters in full groups.
            watch=w-3;
            set<int> reserved{0,1,2,3,4,5};
            for(int i=0;i<6;i++)reserved.insert(layout[watch+i]);
            int unused=6;
            for(int z:reserved)if(z>=a){
                while(reserved.count(unused))++unused;
                assert(unused<a);
                swap(labels[z],labels[unused++]);
            }
        }
        for(int z:layout)cross.push_back(labels[z]);
    }
    assert(watch>=0);
    vector<int> avoid(groups,-1);
    for(int j=0;j<6;j++){
        int z=cross[watch+j];
        assert(z/t<a && avoid[z/t]<0);
        avoid[z/t]=z%t;
    }
    vector<Circle> out;
    out.push_back({move(cross),watch});
    for(int g=0;g<groups;g++){
        int size=g<a?t:extra;
        Word w=row[size];
        // Name the avoided point by a symbol outside the chosen six.
        int spare=0;
        while(find(w.begin(),w.begin()+6,spare)!=w.begin()+6)++spare;
        for(auto& z:w){
            if(avoid[g]>=0){
                if(z==spare)z=avoid[g];
                else if(z==avoid[g])z=spare;
            }
            z+=g*t;
        }
        out.push_back({move(w),0});
    }
    vector<int> used(v);
    int total=0;
    for(auto& c:out){
        total+=c.word.size();
        for(int j=0;j<6;j++)assert(++used.at(c.word[c.start+j])==1);
    }
    assert(total==v*(v-1));
    return out;
}

struct Job{
    int owner=-1;
    Circle circle;
};

// Route the 25 segments. Segment z begins after cut z and ends at S(z).
// Explicitly keep track of the block-zero window as a contiguous subword.
Circle splice(Circle& fastCircle,const Circle& inside,array<int,25> pos,
              const array<int,25>& route){
    pos[0]=inside.start+3;
    vector<int> indices(24);
    iota(indices.begin(),indices.end(),1);
    sort(indices.begin(),indices.end(),[&](int a,int b){return pos[a]<pos[b];});
    array<int,25> next{};
    for(int j=0;j<24;++j){
        next[indices[j]]=indices[(j+1)%24];
        assert(pos[indices[j]]>=3 && pos[indices[j]]+3<=int(fastCircle.word.size()));
        if(j)assert(pos[indices[j]]-pos[indices[j-1]]>=6);
    }
    Word result;
    result.reserve(inside.word.size()+fastCircle.word.size());
    int watch=-1;
    auto append=[&](const Word& w,int a,int b,bool track){
        if(track && a<=fastCircle.start && fastCircle.start<b){
            assert(fastCircle.start+6<=b && watch<0);
            watch=int(result.size())+fastCircle.start-a;
        }
        result.insert(result.end(),w.begin()+a,w.begin()+b);
    };
    int cut=0;
    array<bool,25> used{};
    for(int i=0;i<25;i++){
        int z=route[cut],s=next[z];
        assert(!used[z]);used[z]=true;
        const auto& w=z?fastCircle.word:inside.word;
        int lo=pos[z],hi=pos[s];
        if(lo>=hi){
            append(w,lo,w.size(),z!=0);
            lo=0;
        }
        append(w,lo,hi,z!=0);
        cut=s;
    }
    assert(cut==0 && watch>=0 && result.size()==fastCircle.word.size()+inside.word.size());
    return {move(result),watch};
}

struct Assembly{
    bool twice;
    const FastPlan& F;
    const Join& slow;
    array<int,26> size,base;
    int n=0,attached=0,good=0;
    array<int,27> fastSizes{},slowSizes{};
    array<array<int,26>,D*D> fibre;
    array<Job,D*D> jobs;
    int internalCuts=0;
    // Assignments are specified on the grid of the last two groups.
    // In two-cut mode row i is the fibre of group 24 and column j that of
    // group 25. In one-cut mode row i refers to group 25 instead.
    Assembly(bool two,const FastPlan& plan,const map<int,Join>& joins)
        :twice(two),F(plan),slow(joins.at(D)){
        size.fill(full);
        if(two){size[24]=606;size[25]=637;}else size[25]=665;
        auto dir=slow.extend(26);
        for(int g=0;g<26;g++){base[g]=n;n+=size[g];}
        vector<vector<int>> assign(26);
        set<pair<int,int>> grid;
        for(int s=0;s<D*D;s++){
            for(int g=0;g<26;g++)fibre[s][g]=slow.f.form(dir[g],s);
            int i=fibre[s][two?24:25],j=fibre[s][two?25:24];
            assert(grid.emplace(i,j).second);
            int owner=-1;
            if(two && i<24 && j<25){
                good++;
                if(j==i) {if(i<22)owner=25;}
                else if(j==i+1){if(i<21)owner=24;}
                else owner=i;
            }else if(!two && i<26){
                good++;
                if(!j)owner=25;
                else if(i<25)owner=i;
            }
            if(owner>=0)assign[owner].push_back(s);
        }
        for(int g=0;g<26;g++){
            vector<Circle> circles;
            if(two){
                int e=g<24?24:17;
                int a=(size[g]-e)/31;
                assert(a*31+e==size[g]);
                circles=collection(joins.at(31),a,e);
                internalCuts+=31*31;
            }else{
                circles=collection(slow,size[g]/27,size[g]%27);
                internalCuts+=27*27;
            }
            assert(circles.size()==assign[g].size());
            set<int> taken;
            vector<int> names(size[g],-1);
            vector<bool> reserved(size[g]);
            for(size_t j=0;j<circles.size();j++){
                int s=assign[g][j],f=fibre[s][g];
                assert(taken.insert(f).second && (f+1)*25<=size[g]);
                const auto& c=circles[j];
                for(int h=0;h<6;h++){
                    int src=c.word[c.start+h],dst=f*25+lambda[h];
                    assert(names.at(src)<0 && !reserved.at(dst));
                    names[src]=dst;
                    reserved[dst]=true;
                }
            }
            int unused=0;
            for(auto& name:names)if(name<0){
                while(reserved.at(unused))unused++;
                name=unused++;
            }
            assert(int(set<int>(names.begin(),names.end()).size())==size[g]);
            for(size_t j=0;j<circles.size();j++){
                int s=assign[g][j];
                auto& job=jobs[s];
                assert(job.owner<0);job.owner=g;
                job.circle=move(circles[j]);
                for(auto& letter:job.circle.word)letter=base[g]+names.at(letter);
                ++attached;
            }
        }
    }

    Circle block(int s){
        const auto& job=jobs[s];
        int owner=job.owner;
        bool attach=owner>=0;
        // Group indices in increasing fast direction order. The last is infinity.
        int inf=attach?owner:25;
        vector<int> group;
        for(int g=6;g<24 && group.size()<6;g++)if(g!=inf)group.push_back(g);
        for(int g=0;g<26;g++)if(g!=inf && find(group.begin(),group.end(),g)==group.end())group.push_back(g);
        group.push_back(inf);
        assert(group.size()==26 && group[25]==inf);
        array<int,26> start;
        int active=0;
        for(int g=0;g<26;g++){
            start[g]=base[g]+25*fibre[s][g];
            active+=25*fibre[s][g]<size[g];
            if(attach)assert(25*(1+fibre[s][g])<=size[g]);
        }
        slowSizes.at(active)++;
        if(attach)for(int i=0;i<6;i++)
            assert(job.circle.word[job.circle.start+i]==start[owner]+lambda[i]);
        Circle piece{{},-1};
        piece.word.reserve(625*650);
        array<int,25> pos{};
        for(int k:F.order){
            int point[26],count=0;
            for(int dir=0;dir<26;dir++){
                int g=group[dir];
                int x=start[g]+F.join.f.form(dir,k);
                if(x<base[g]+size[g])point[count++]=x;
            }
            assert(count>=24 && (!attach || count==26));
            fastSizes.at(count)++;
            const Word* layout=&F.regular[count];
            int t=attach?F.mark[k]:0;
            if(!k){
                // Number the six slow directions 6..11 for the saved window.
                for(int i=0;i<6;i++){
                    int* where=find(point+6+i,point+count,start[i]);
                    assert(where!=point+count);
                    swap(*where,point[6+i]);
                }
                layout=&F.zero[count].word;
                piece.start=int(piece.word.size())+F.zero[count].start;
            }else if(t){
                layout=&F.marked[t].word;
                pos[t]=int(piece.word.size())+F.marked[t].start+3;
            }
            for(auto label:*layout)piece.word.push_back(point[label]);
            if(t)for(int j=0;j<6;j++){
                int d=F.directions[t][j];
                assert(piece.word[pos[t]-3+j]==start[group[d]]+F.join.f.form(d,k));
            }
        }
        if(attach)piece=splice(piece,job.circle,pos,F.route);
        assert(piece.start>=0);
        for(int j=0;j<6;j++)assert(piece.word[piece.start+j]==start[j]);
        return piece;
    }

    void run(){
        cout<<"order "<<n<<", good "<<good<<", attached "<<attached
            <<", total cuts "<<internalCuts+625*D*D+25*attached+D*D<<endl;
        Word whole;
        whole.reserve(n*(n-1));
        for(int s:slow.orbit()){
            auto c=block(s);
            auto pivot=c.word.begin()+c.start+3;
            whole.insert(whole.end(),pivot,c.word.end());
            whole.insert(whole.end(),c.word.begin(),pivot);
        }
        assert(whole.size()==size_t(n)*(n-1));
        cout<<"active fibres 24/25/26: "<<slowSizes[24]<<" "<<slowSizes[25]<<" "<<slowSizes[26]
            <<"; fast block sizes 24/25/26: "<<fastSizes[24]<<" "<<fastSizes[25]<<" "<<fastSizes[26]<<endl;
        if(twice)assert(slowSizes[24] && fastSizes[24]);
        assert(attached==(twice?595:676) && good==(twice?600:702));
        pairs(whole,n);
        cout<<"single word length "<<whole.size()<<", verified "<<3*whole.size()
            <<" cyclic comparisons, all off-diagonal masks 7, diagonal 0"<<endl;
    }
};

int main(){
    auto data=inputs();
    read_rows();
    strong_example();
    FastPlan fastPlan;
    Assembly(true,fastPlan,data).run();
    Assembly(false,fastPlan,data).run();
}
