// Nonnegative integer weights per column. We precompute an inequality
// for each vector in {0,1,2}^6 with gcd 1. Group equal weights together.
using Six=array<int,6>;
struct Prices {
    int due[6][16];
    Six w;
    Prices(Six a):w(a){
        for(int i=0;i<6;i++){
            vector<int> b={0};
            for(int j=0;j<6;j++)if(j!=i){
                int len=b.size();
                for(int l=0;l<len;l++) b.push_back(b[l]+a[j]);
            }
            sort(b.begin(),b.end());
            due[i][0]=0;
            for(int l=1;l<=15;l++)due[i][l]=due[i][l-1]+b[l-1];
        }
    }
};
struct Kind {
    int n,m;
    vector<Color>* list;
    double priority() const {return list->size()/pow(1.85,n);}
};
vector<Kind> types;
vector<Prices> functionals;
vector<Six> allowed;
void profiles(Six& path,int at,int rest,int money){
    if(at==6){
        if(rest!=0 || money<0)return;
        for(auto& p:functionals){
            int diff=0;
            for(int j=0;j<6;j++){
                auto t=types[path[j]];
                diff+=p.w[j]*t.m - p.due[j][t.n];
            }
            if(diff<0)return;
        }
        auto key=path;
        sort(key.begin(),key.end());
        allowed.push_back(key);
        return;
    }
    for(int h=0;h<(int)types.size();h++){
        auto t=types[h];
        // Generate non-increasing sizes and, within each size, non-decreasing ids.
        if(at && (types[path[at-1]].n<t.n ||
            (types[path[at-1]].n==t.n && h<path[at-1]))) continue;
        if(t.n*(6-at)<rest || t.n+(5-at)>rest)continue;
        path[at]=h;
        profiles(path,at+1,rest-t.n,money+t.m);
    }
}
void setup(){
    size_t count=0;
    for(auto& [key,l]:sets){
        auto [n,m]=key;assert(n>=1 && n<=15 && m>=0);
        count+=l.size();
        types.push_back({n,m,&l});
    }
    cout<<count<<" nonempty independent sets, "<<types.size()<<" kinds\n";
    stable_sort(types.begin(),types.end(),[](auto x,auto y){return x.priority()<y.priority();});
    for(int maxweight=1;maxweight<=2;maxweight++)
        for(int code=1;code<729;code++){
            Six w;int q=code;
            for(int& e:w){e=q%3;q/=3;}
            if(*max_element(w.begin(),w.end())==maxweight && count_if(w.begin(),w.end(),[](int v){return v==1;}))
                functionals.emplace_back(w);
        }
    // Each class has at most one word of cost 0 and five of cost 1.
    // Thus sum of misses >= 2*50 - 6*(2+5) = 58.
    Six temp{};
    profiles(temp,0,50,-58);
    cout<<functionals.size()<<" weighted tests, "<<allowed.size()<<" accepted multisets\n";
}
