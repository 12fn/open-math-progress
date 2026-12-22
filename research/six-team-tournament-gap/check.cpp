// Certificate verifier, exact integers. Shares no code with search.cpp or pack.cpp.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
#include <unordered_map>
#include <unordered_set>
using namespace std;
using Key=uint64_t;
using Row=array<int,15>;
using Six=array<int,6>;
using Profile=array<int,5>;
void require(bool b,string const& why){
 if(!b){cerr<<"REJECT "<<why<<endl;exit(1);}
}
int id[6][6];
int leftEnd[15],rightEnd[15];
int dot(Row a,Row b){return inner_product(a.begin(),a.end(),b.begin(),0);}
Key encode(Row a){
 Key z=0;
 for(int x:a){require(x>=0&&x<=8,"edge multiplicity");z=16*z+x;}
 return z;
}
Row decode(Key z){
 Row a;
 for(int e=14;e>=0;e--){a[e]=z%16;z/=16;}
 return a;
}
Key readkey(istream& f){
 string s;
 require(bool(f>>s)&&s.size()==15,"vector length");
 Row a;
 for(int j=0;j<15;j++)a[j]=s[j]-'0';
 return encode(a);
}
Row D;
Key witness;
void readWitness(istream& f){
 for(int &x:D)require(bool(f>>x)&&x>0&&x<=1000,"distance");
 for(int e=0;e<15;e++)for(int k=0;k<6;k++){
  int a=leftEnd[e],b=rightEnd[e];
  if(k!=a&&k!=b)require(D[e]<=D[id[a][k]]+D[id[k][b]],"triangle");
 }
 string t[6],extra;
 for(auto &s:t)require(bool(f>>s)&&s.size()==10,"tour length");
 require(!(f>>extra),"extra witness input");
 int prev[6]={-1,-1,-1,-1,-1,-1},runs[6]={},played[6][6]={};
 Row v{};
 for(int r=0;r<10;r++){
  Six opp;opp.fill(-1);
  for(int i=0;i<6;i++){
   int j=t[i][r]-'0';
   require(j>=0&&j<6,"city");
   runs[i]=(i==j?max(0,runs[i])+1:min(0,runs[i])-1);
   require(abs(runs[i])<=3,"run");
   if(i!=j){
    require(t[j][r]=='0'+j&&opp[i]<0&&opp[j]<0,"pairing");
    opp[i]=j;opp[j]=i;played[i][j]++;
   }
  }
  for(int i=0;i<6;i++){
   require(opp[i]>=0&&opp[i]!=prev[i],"bye or repeat");prev[i]=opp[i];
  }
 }
 for(int i=0;i<6;i++){
  for(int j=0;j<6;j++)require(played[i][j]==(i!=j),"venue");
  int p=i;
  for(int r=0;r<=10;r++){
   int q=r==10?i:t[i][r]-'0';
   if(p!=q)v[id[p][q]]++;
   p=q;
  }
 }
 witness=encode(v);
 require(dot(D,v)==1544,"witness cost");
}

// A day is a permutation (sorted hosts, respective visitors).
// A 120-bit set gives the possible next days.
using Set=__uint128_t;
Six place[121],opponent[120];
Set reuse[120],rematch[120],host[6],days;
int home[120];
Key moveCost[121][121];
Set runs[64][64];
void setup(){
 int e=0;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  leftEnd[e]=i;rightEnd[e]=j;id[i][j]=id[j][i]=e++;
 }
 Six p={0,1,2,3,4,5};
 place[120]=p;
 int n=0;
 do{
  if(!(p[0]<p[1]&&p[1]<p[2]))continue;
  Set bit=Set(1)<<n;days|=bit;
  for(int i=0;i<3;i++){
   int h=p[i],a=p[i+3];
   place[n][h]=place[n][a]=h;
   opponent[n][h]=a;opponent[n][a]=h;
   host[h]|=bit;home[n]|=1<<h;
  }
  n++;
 }while(next_permutation(p.begin(),p.end()));
 require(n==120,"days");
 for(int i=0;i<=120;i++)for(int j=0;j<=120;j++)for(int k=0;k<6;k++){
  int a=place[i][k],b=place[j][k];
  if(a!=b)moveCost[i][j]+=Key(1)<<(4*(14-id[a][b]));
  if(i<120&&j<120&&opponent[i][k]==opponent[j][k]){
   rematch[i]|=Set(1)<<j;
   if(a==b)reuse[i]|=Set(1)<<j;
  }
 }
 for(int h=0;h<64;h++)for(int a=0;a<64;a++){
  Set ok=days;
  for(int i=0;i<6;i++){
   if(h>>i&1)ok&=~host[i];
   if(a>>i&1)ok&=host[i];
  }
  runs[h][a]=ok;
 }
}

// Sort by sum of squares of incident multiplicities, then degree.
// Minimize the edge word over every remaining tie.
struct Order {Row edges;array<int,5> prefix;};
vector<Order> orders;
vector<Row> ties[32];
void makeOrders(){
 Six p={0,1,2,3,4,5};
 do{
  Order o;
  for(int i=0;i<15;i++)o.edges[i]=id[p[leftEnd[i]]][p[rightEnd[i]]];
  int mask=0;
  for(int i=0;i<5;i++){mask|=1<<p[i];o.prefix[i]=mask;}
  orders.push_back(o);
  for(int t=0;t<32;t++){
   bool ok=true;
   for(int k=0;k<5;k++)if(!(t>>k&1)&&o.prefix[k]!=(2<<k)-1)ok=false;
   if(ok)ties[t].push_back(o.edges);
  }
 }while(next_permutation(p.begin(),p.end()));
}
Key normal(Key key){
 Row v=decode(key);
 Six score={},p={0,1,2,3,4,5};
 for(int i=0;i<15;i++){
  int z=v[i]*(64*v[i]+1);
  score[leftEnd[i]]+=z;score[rightEnd[i]]+=z;
 }
 sort(p.begin(),p.end(),[&](int a,int b){return score[a]<score[b];});
 int mask=0;
 for(int i=0;i<5;i++)if(score[p[i]]==score[p[i+1]])mask|=1<<i;
 Row w;
 for(int i=0;i<15;i++)w[i]=v[id[p[leftEnd[i]]][p[rightEnd[i]]]];
 Key best=~Key(0);
 for(auto &q:ties[mask]){
  Key x=0;
  for(int e:q)x=16*x+w[e];
  best=min(best,x);
 }
 return best;
}
unordered_map<Key,int> freq;
unordered_set<Key> library,marked;
int hits=0;
void enumerate(int count,int last,Set available,int h1,int h2,Key cost){
 if(count==10){
  cost+=moveCost[last][120];
  freq[normal(cost)]++;
  if(library.count(cost)){marked.insert(cost);hits++;}
  return;
 }
 Set choices=available&~rematch[last];
 if(count>=3)choices&=runs[home[last]&h1&h2][63^(home[last]|h1|h2)];
 while(choices){
  uint64_t low=choices;
  int j=low?__builtin_ctzll(low):64+__builtin_ctzll(uint64_t(choices>>64));
  choices&=choices-1;
  enumerate(count+1,j,available&~reuse[j],home[last],h1,cost+moveCost[last][j]);
 }
}
const array<Profile,7> patterns={{
 {14,18,20,18,14},{16,16,20,18,14},{14,16,22,18,14},{14,16,20,22,14},
 {14,18,20,16,16},{14,18,22,16,14},{14,22,20,16,14}}};
int indexOf(Profile p){
 int z=0;
 for(int x:p)z=32*z+x/2;
 return z;
}
bool dominates(Profile a,Profile b){
 for(int i=0;i<5;i++)if(a[i]>b[i])return false;
 return true;
}
void profiles(){
 vector<unsigned char> seen(1<<25);
 vector<Profile> distinct;
 for(int i=0;i<7;i++)seen[indexOf(patterns[i])]=i+2;
 int counts[7]={},total=0,lineOrbits=0,byLength[61]={};
 unordered_set<Key> generated;
 int minEarlier=9999,minPaper=9999;
 for(auto [key,mult]:freq){
  total+=mult;
  Row v=decode(key);
  int length=accumulate(v.begin(),v.end(),0);
  require(length<=60,"length");
  byLength[length]++;
  int cut[64]={};
  for(int m=1;m<63;m++){
   for(int i=0;i<15;i++)
    if(((m>>leftEnd[i])^(m>>rightEnd[i]))&1)cut[m]+=v[i];
   require(cut[m]%2==0&&cut[m]<=60,"cut");
  }
  bool member=false;
  for(auto &o:orders){
   Profile p;
   for(int i=0;i<5;i++)p[i]=cut[o.prefix[i]];
   auto &flag=seen[indexOf(p)];
   if(flag!=1){
    if(flag>=2){counts[flag-2]+=mult;member=true;}
    else {flag=1;distinct.push_back(p);}
   }
   auto &e=o.edges;
   // JAIR metric has two disjoint edges increased by 1.
   minPaper=min(minPaper,length+v[e[0]]+v[e[14]]);
   // Earlier 174 versus 168 example, relative to constant 4.
   minEarlier=min(minEarlier,4*length-v[e[1]]-v[e[5]]-v[e[9]]
                      +3*v[e[10]]+3*v[e[11]]+2*v[e[14]]);
  }
  if(member){
   lineOrbits++;
   for(auto &o:orders){
    Key x=0;
    for(int e:o.edges)x=x*16+v[e];
    generated.insert(x);
   }
  }
 }
 for(int i=0;i<7;i++){
  require(counts[i]>0,"missing pattern");
  distinct.push_back(patterns[i]);
 }
 // Scan sorted profiles. Any strict dominator has to come earlier.
 sort(distinct.begin(),distinct.end());
 set<Profile> frontier;
 for(auto p:distinct){
  bool dominated=false;
  for(auto q:frontier)if(dominates(q,p))dominated=true;
  if(!dominated)frontier.insert(p);
 }
 require(frontier==set<Profile>(patterns.begin(),patterns.end()),"frontier");
 require(generated==library,"library differs from the relabeled frontier");
 cout<<"fixed day "<<total<<", orbits "<<freq.size()<<", profiles "<<distinct.size()
     <<", minimal "<<frontier.size()<<endl;
 cout<<"orbits by length";
 for(int i=0;i<=60;i++)if(byLength[i])cout<<" "<<i<<"="<<byLength[i];
 cout<<"\nordered hits";
 int expected[]={223,4,8,24,4,8,24};
 for(int i=0;i<7;i++){
  cout<<" "<<counts[i];
  require(counts[i]==12*expected[i],"Theorem 2 counts");
 }
 cout<<"\nfixed day line schedules "<<hits<<", distinct "<<marked.size()
     <<", line orbits "<<lineOrbits<<", library "<<library.size()<<endl;
 require(distinct.size()==6240&&total==54427728&&freq.size()==287774&&hits==762&&marked.size()==726&&lineOrbits==66,"size");
 int opt=99999,paper=9999,earlier=9999,attain=0;
 for(Key x:generated){
  Row v=decode(x);
  int l=accumulate(v.begin(),v.end(),0);
  paper=min(paper,l+v[0]+v[14]);
  earlier=min(earlier,dot(v,{4,3,4,4,4,3,4,4,4,3,7,7,4,4,6}));
  int c=dot(v,D);
  opt=min(opt,c);attain+=c==1616;
 }
 cout<<"paper "<<minPaper<<" "<<paper<<", earlier "<<minEarlier<<" "<<earlier
     <<", witness line "<<opt<<" ("<<attain<<" minimizers)"<<endl;
 require(attain==17&&minPaper==43&&paper==44&&minEarlier==168&&earlier==174&&opt==1616,"cost");
}

// Test nonsingularity by elimination modulo 1009.
bool fullRank(vector<Row> a){
 if(a.size()!=15)return false;
 for(int j=0;j<15;j++){
  int i=j;
  while(i<15&&!a[i][j])i++;
  if(i==15)return false;
  swap(a[i],a[j]);
  for(int r=j+1;r<15;r++){
   int c=a[r][j];
   for(int k=j;k<15;k++)a[r][k]=(a[r][k]*a[j][j]-c*a[j][k])%1009;
  }
 }
 return true;
}
void checkRows(istream &f,const vector<Row> &columns){
 int tight=0;
 for(int r=0;r<287774;r++){
  Key key=readkey(f);
  require(freq.erase(normal(key))==1,"duplicate or unknown orbit");
  Row w=decode(key);
  long long d;int n;
  require(bool(f>>d>>n)&&d>0&&d<=1000000000&&n>=1&&n<=15,"packing header");
  long long y=0;
  array<long long,15> used{};
  vector<Row> active;
  for(int j=0;j<n;j++){
   int k;long long a;
   require(bool(f>>k>>a)&&k>=15&&k<int(columns.size())&&a>=1&&a<=1000000000,"term");
   if(k>=75)y+=a;
   for(int e=0;e<15;e++)used[e]+=a*columns[k][e];
   active.push_back(columns[k]);
  }
  for(int e=0;e<15;e++)require(used[e]<=d*w[e],"packing exceeds capacity");
  require(202*y>=193*d,"insufficient packing");
  if(202*y==193*d){
   tight++;
   require(key==witness&&fullRank(active),"equality basis");
   cout<<"tight d="<<d<<", y="<<y<<", full rank"<<endl;
  }
 }
 string extra;
 require(freq.empty()&&tight==1&&!(f>>extra)&&f.eof(),"coverage or trailing data");
}
int main(int argc,char**argv){
 require(argc==2,"usage: check witness.txt < packing.txt");
 setup();makeOrders();
 ifstream file(argv[1]);readWitness(file);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 // Column i = a unit slack (0..14), triangle slack (15..74),
 // or library vector (75 onward). Triangle order by long edge then via city.
 vector<Row> cols(15);
 for(int e=0;e<15;e++)for(int k=0;k<6;k++){
  int a=leftEnd[e],b=rightEnd[e];
  if(k==a||k==b)continue;
  Row t{};t[e]=-1;t[id[a][k]]=t[id[k][b]]=1;
  cols.push_back(t);
 }
 for(int i=0;i<42120;i++){
  Key x=readkey(cin);
  require(library.insert(x).second,"duplicate library word");
  cols.push_back(decode(x));
 }
 enumerate(1,0,days&~reuse[0],0,0,moveCost[120][0]);
 profiles();
 checkRows(cin,cols);
 cout<<"ACCEPT OG6 = 9/193, unique up to scaling and relabeling"<<endl;
}
