// Heuristic zero-half separation by growing a collection of row sets
// starting from one row. Weighted parity boundary is 1 at a singleton.
constexpr int beam=8;
struct Set {
 double val;
 uint64_t hash;
 vector<int> a;
 bool operator<(const Set&o)const{return val<o.val;}
};
vector<int> adj[H];uint64_t seed[H];
vector<vector<int>> grow(){
 mt19937_64 gen(8371);
 for(int i=0;i<H;i++)adj[i].clear(),seed[i]=gen();
 for(int v=0;v<V;v++)if(x[v]>0.000001)for(int h:inc[v])adj[h].push_back(v);
 unordered_set<uint64_t> seen;
 vector<Set> current,ans;
 for(int i=0;i<H;i++)current.push_back({1.,seed[i],{i}});
 double delta[H]={};
 bool used[H]={},boundary[V]={};
 for(int k=2;k<=35&&!current.empty();k++){
  vector<Set> next;
  for(auto &q1:current){
   auto &a=q1.a;
   for(int i:a){used[i]=true;for(int v:adj[i])boundary[v]^=1;}
   int list[H],num=0;
   for(int i:a)for(int v:adj[i])if(boundary[v]){
    for(int j:inc[v])if(!used[j]){
     if(!delta[j])list[num++]=j;
     delta[j]+=x[v];
    }
   }
   for(int h=0;h<num;h++){
    int j=list[h];double val=q1.val+1-2*delta[j];delta[j]=0;
    if(val>1.76)continue;
    uint64_t id=q1.hash^seed[j];if(!seen.insert(id).second)continue;
    Set extended={val,id,a};extended.a.push_back(j);
    next.push_back(extended);
    if((k&1)&&val<.9999)ans.push_back(extended);
   }
   for(int i:a){used[i]=false;for(int v:adj[i])boundary[v]^=1;}
  }
  if(next.size()>H*beam){nth_element(next.begin(),next.begin()+H*beam,next.end());next.resize(H*beam);}
  current.swap(next);
 }
 sort(ans.begin(),ans.end());
 vector<vector<int>> ret;
 for(auto &a:ans){
  if(ret.size()>=50)break;
  sort(a.a.begin(),a.a.end());ret.push_back(a.a);
 }
 cerr<<"found "<<ans.size()<<" strongest "<<(ans.empty()?1:ans.front().val)<<endl;
 return ret;
}
