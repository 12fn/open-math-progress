// Standalone verification for the prime chains of proof.md.
// Compile with g++ -O3 -std=c++20. All interval tests are closed.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>
using namespace std;
using Z=__int128;
using Lint=long long;
constexpr int scale=10000, limit=10, tailmin=9;
void check(bool ok, const string& reason){
 if(!ok){cerr<<"Rejected chain certificate: "<<reason<<'\n';exit(1);}
}
int odd(int n){while(n%2==0)n/=2;return n;}
int mod(Z n,int m){return int((n%m+m)%m);}
struct Point{
 int x,y;
 auto operator<=>(const Point&) const=default;
};
using Edge=array<Point,2>;
struct Line{
 int u,v,w,low,high;
};
vector<Line> lines[limit+1];
// All equalities on the simplex, pulled back through <= l-1 steps,
// then through the specified reversal. Include the direct x=y as well.
void prepare(){
 vector<Edge> current={{{{0,0},{1,1}}},{{{2,0},{0,1}}},{{{0,2},{1,0}}}};
 for(int l=0;l<=limit;l++){
  const int H=1<<l;
  lines[l].push_back({-1,1,0,0,H});
  if(!l)continue;
  vector<Edge> next;
  if(l<limit)next.reserve(7*current.size());
  for(const auto& edge:current){
   array<array<Point,7>,2> lifts;
   for(int i=0;i<2;i++){
    auto [x,y]=edge[i];
    const int z=H-x-y;
    lifts[i]={{{2*x,2*y}, {x,2*y+x}, {x,2*y}, {2*x+y,y},
               {2*x,y}, {2*x+z,2*y}, {2*x,2*y+z}}};
   }
   auto [p,y]=lifts[0][3];auto [q,Y]=lifts[1][3];
   if(p!=q){
    int u=2*H*(y-Y),v=2*H*(q-p),w=q*y-p*Y;
    int g=gcd(gcd(u,v),w)*(v>0?1:-1);
    check(v/g>=1&&v/g<=2*H,"line bound");
    lines[l].push_back({u/g,v/g,w/g,min(p,q),max(p,q)});
   }
   if(l<limit)for(int r=0;r<7;r++){
    Edge e={lifts[0][r],lifts[1][r]};
    if(e[1]<e[0])swap(e[0],e[1]);
    next.push_back(e);
   }
  }
  sort(next.begin(),next.end());next.erase(unique(next.begin(),next.end()),next.end());
  current.swap(next);
  sort(lines[l].begin(),lines[l].end(),[](Line x,Line y){return x.low<y.low;});
 }
}
// In --affine mode only, M>=30 and the total has valuation 4.
// For each input (lo,hi,a,p,d) on stdin, emit the list of excluded
// congruences. check_four.py supplies the bands and checks coverage.
// --band prints the same output without the valuation-four assumption.
// --five uses M>=35, valuation 5, and also refines the other-pair test.
// --six uses M>=36, valuation 6, with individual refinements through k=15.
// --seven uses M>=37, valuation 7, with the same individual phases.
// --eight uses M>=38, valuation 8, with the same individual phases.
// --nine uses M>=44, valuation 9, with individual phases through k=17.
// --ten uses M>=45, valuation 10, with individual phases through k=18.
int exponent=0;
int refineThrough(){return exponent>=9?exponent+8:(exponent>=6?15:11);}
int valuation(int n){
 check(n!=0,"zero valuation input");
 int s=0;while(n%2==0){++s;n/=2;}
 return s;
}
struct Family{
 int lo,hi,a,p,d;
 set<pair<int,int>> excluded;
 // First term ranges over D*[lo,hi]/(scale*a*d*v).
 // Add an offset in [left,right]/(v*T), or its limiting value c/d.
 bool possible(Z D,int v,Z left,Z right,int T,int c,bool tail) const {
  Z r=D*lo,s=D*hi;if(s<r)swap(s,r);
  Z den=Z(scale)*a*d*v;
  bool above=s*T+right*(den/v)>=0 || (tail&&s*d+c*den>=0);
  bool below=r*T+left*(den/v)<=T*den || (tail&&r*d+c*den<=d*den);
  return above&&below;
 }
 void record(int v,int u,int z,int T,int H,int period){
  int h=odd(v);
  if(gcd(z,h)!=1)return;
  check(h!=1,"all residue classes excluded");
  // z*T*H*s = u mod h. h odd, and z coprime to h.
  int b=0;
  int coef=mod(Z(z)*T*H,h);
  while(mod(Z(b)*coef-u,h)!=0)++b;
  int r=b;
  do{
   excluded.emplace(h,r);
   for(int i=0;i<period;i++)r=(r+(r%2)*h)/2;
  }while(r!=b);
 }
 // Can the line be ruled out because an early x doubling must come
 // after at least k-s pair steps? D is scaled as in possible().
 bool tooLate(int k,int l,int m,int v,int w,Z D,Z off) const {
  if(!exponent||k>refineThrough()||v*m+w==0)return false;
  int jMin=(exponent==4?30:(exponent>=9?35+exponent:30+exponent))-k-l;
  int t=exponent+valuation(v*m+w),s=t-valuation(v);
  if(t>=jMin||s>=k)return false;
  if(s<0)return true;
  int T=1<<k; Z J=Z(1)<<jMin;
  int first=(m>>s)<<s, last=first+(1<<s);
  // theta in [first/T - 2^s/J, last/T + 2^s/J]
  Z r=D*lo,b=D*hi;if(b<r)swap(r,b);
  Z den=Z(scale)*a*d;
  Z error=Z(T)*v*den*(1<<s);
  return (b*T+(off-first*v)*den)*J < -error ||
         (r*T+(off-last*v)*den)*J > error;
 }
 void phase(int c,int r,int k,int period){
  int T=1<<k;
  bool tail=period!=0;
  Z Tc=Z(T)*c;
  int f=int(Tc/d);
  for(int l=0;l<=limit+1;l++){
   int H=1<<l;
   int radius=(2*a*scale)/(lo*H)+2;
   for(int m=f-radius;m<=f+radius;m++){
    if(!tail&&(m<0||m>=T))continue;
    Z diff=Tc-Z(m)*d;
    int R=mod(Z(T)*r-m,a);
    if((2*R-1)%a==0){
     if(exponent>=5 && k<=refineThrough()){
      Z D=(2*diff-d)*H;
      if(Z(a)*scale<Z(hi)*T*H && possible(D,2,2*m+1,2*m+1,T,c,false))
       check(l<=limit && tooLate(k,l,m,2,1,D,2*m+1),"other pair may coincide");
     }else if(!l)
      check(!possible(2*diff-d,2,2*m+1,2*m+1,T,c,tail),"other pair may coincide");
    }
    if(!tail && Z(a)*scale>=Z(hi)*T*H)continue;
    // A direct x=y or a reversal y<x needs a nonempty theta interval.
    if(!possible(diff*H,1,m-1,m,T,c,tail))continue;
    check(l<=limit,"insufficient depth");
    for(auto [u,v,w,i,j]:lines[l]){
     if(Z(i)*lo*T>2*a*scale)break;
     if(Z(j)*hi*T<2*a*scale)continue;
     if((w-v*R)%a!=0)continue;
     Z off=Z(m)*v+u;
     Z D=(diff*v-Z(w)*d)*H;
     if(!possible(D,v,off,off,T,c,tail))continue;
     if(tooLate(k,l,m,v,w,D,off))continue;
     record(v,u,(w-v*R)/a,T,H,period);
    }
   }
  }
 }
 void derive(){
  check(50000<=lo&&lo<hi&&hi<=56000&&a>=3&&a<=255&&a%2
        &&0<p&&p<d&&d<=(1<<22),"parameter range");
  int c=(a*p)%d,r=-(a*p/d);
  check(c>0&&2*c<=d&&5LL*4096*c>a*d,"initial contents");
  int d0=odd(d);
  int start=exponent?refineThrough()+1:tailmin;
  while((1<<start)<d/d0)++start;
  int period=1;while(period<=10&&((1<<period)-1)%d0)++period;
  check(start<=(exponent==10?19:exponent?18:16)&&period<=10,"doubling period");
  for(int k=0;k<start+period;k++){
   phase(c,r,k,k>=start?period:0);
   phase(d-c,1-r,k,k>=start?period:0);
  }
 }
 bool covers(Lint q,Lint B) const {
  Lint value=Lint(scale)*q;
  if(value<Lint(lo)*B||value>Lint(hi)*B||a%q==0)return false;
  for(auto [h,b]:excluded)if((q-Lint(B)*b)%h==0)return false;
  return true;
 }
};
// Section 15. --more uses two row files for seven bands (30–36).
// --last uses all three files for band 37.
// For fixed B combine exclusions having the same h as a table on q mod h.
struct Residues{
 int h;
 vector<bool> bad;
};
using Test=vector<Residues>;
void verifyMore(const vector<Family>& rows, bool lastBand){
 constexpr int root=1<<20, workers=4;
 constexpr Lint block=1<<20;
 vector<bool> small(root,false);
 vector<Lint> primes;
 for(Lint p=3;p<root;p+=2)if(!small[p]){
  primes.push_back(p);
  for(Lint k=p*p;k<root;k+=2*p)small[k]=true;
 }
 vector<vector<int>> bins(6000);
 for(int i=0;i<int(rows.size());++i)
  for(int bin=rows[i].lo;bin<rows[i].hi;++bin)
   bins[bin-50000].push_back(i);
 Lint count=0;
 int firstPower=lastBand?37:30, lastPower=lastBand?37:36;
 for(Lint B=1LL<<firstPower;B<=1LL<<lastPower;B*=2){
  Lint high=(28*B-1)/5;
  check(high<Lint(root)*root,"sieve root");
  vector<Test> tests;
  for(const auto& row:rows){
   Test group;
   for(auto [h,b]:row.excluded){
    if(group.empty()||group.back().h!=h)group.push_back({h,vector<bool>(h)});
    group.back().bad[B*b%h]=true;
   }
   tests.push_back(move(group));
  }
  // Each worker sieves one residue class of block indices. It reads
  // the same tables, with a private sieve and distinct output slots.
  array<Lint,workers> counts{},missing{},exceptions{};
  auto scan=[&](int worker){
    vector<unsigned char> composite(block/2);
    for(Lint low=5*B+1+worker*block;low<=high;low+=workers*block){
     Lint last=min(high,low+block-1);
     fill(composite.begin(),composite.end(),0);
     for(Lint p:primes){
      if(p*p>last)break;
      Lint t=(low+p-1)/p;
      if(t%2==0)++t;
      for(Lint k=(t*p-low)/2;k<block/2;k+=p)composite[k]=1;
     }
     for(Lint q=low;q<=last;q+=2){
      if(composite[(q-low)/2])continue;
      ++counts[worker];
      bool covered=false;
      for(int i:bins[scale*q/B-50000]){
       bool blocked=false;
       for(const auto& z:tests[i])if(z.bad[q%z.h]){blocked=true;break;}
       if(!blocked){covered=true;break;}
      }
      if(lastBand && q==688650664411LL && !covered){
       ++exceptions[worker];
       continue;
      }
      if(!covered){missing[worker]=q;return;}
     }
    }
  };
  array<thread,workers> tasks;
  for(int w=0;w<workers;++w)tasks[w]=thread(scan,w);
  for(auto& task:tasks)task.join();
  Lint first=high+1;
  for(int w=0;w<workers;++w){
   if(missing[w])first=min(first,missing[w]);
   count+=counts[w];
  }
  if(first<=high)check(false,"uncovered large q = "+to_string(first));
  if(lastBand)check(accumulate(exceptions.begin(),exceptions.end(),0LL)==1,
                    "expected exactly the stated exception");
 }
 check(count==(lastBand?3019151312LL:3154897023LL),"large prime count");
 cout<<"Verified "<<(count-lastBand)<<" further prime chains using "<<rows.size()<<" rows in all\n";
}
int main(int argc,char**argv){
 bool more=argc==4&&string(argv[1])=="--more";
 bool lastBand=argc==5&&string(argv[1])=="--last";
 check(argc==2||more||lastBand,"provide chains.txt, --more chains.txt more.txt, or --last chains.txt more.txt last.txt");
 const string mode=argv[1];
 if(mode=="--ten")exponent=10;
 if(mode=="--nine")exponent=9;
 if(mode=="--eight")exponent=8;
 if(mode=="--seven")exponent=7;
 if(mode=="--six")exponent=6;
 if(mode=="--five")exponent=5;
 if(mode=="--affine")exponent=4;
 if(exponent||mode=="--band"){
  prepare();
  string s;
  while(getline(cin,s)){
   Family a{};
   istringstream in(s);
   string extra;
   check(bool(in>>a.lo>>a.hi>>a.a>>a.p>>a.d)&&!(in>>extra),"invalid family row");
   a.derive();
   cout<<a.excluded.size();
   for(auto [h,b]:a.excluded)cout<<" "<<h<<" "<<b;
   cout<<'\n';
  }
  return 0;
 }
 prepare();
 vector<Family> rows;
 for(int arg=(more||lastBand)?2:1;arg<argc;++arg){
  ifstream f(argv[arg]);
  check(bool(f),"file unavailable");
  string s;
  while(getline(f,s)){
   Family a{};
   istringstream in(s);
   string extra;
   check(bool(in>>a.lo>>a.hi>>a.a>>a.p>>a.d)&&!(in>>extra),"invalid row");
   a.derive();rows.push_back(move(a));
  }
 }
 if(more||lastBand){verifyMore(rows,lastBand);return 0;}
 // Index rows by the floor of 10000*q/B. covers() still checks
 // both endpoints exactly. Sieve one possible B at a time.
 vector<vector<int>> bins(6001);
 for(int i=0;i<int(rows.size());++i)
  for(int k=rows[i].lo;k<=rows[i].hi;++k)bins[k-50000].push_back(i);
 constexpr Lint Q=1LL<<32;
 vector<bool> small(65536,false);
 for(Lint i=2;i*i<65536;i++)if(!small[i])
  for(Lint j=i*i;j<65536;j+=i)small[j]=true;
 Lint count=0;
 for(Lint B=1;5*B<Q;B*=2){
  Lint low=5*B+1,high=min(Q-1,(28*B-1)/5);
  if(low>high)continue;
  vector<bool> composite(high-low+1,false);
  for(Lint i=2;i*i<=high;i++)if(!small[i])
   for(Lint j=max(i*i,(low+i-1)/i*i);j<=high;j+=i)composite[j-low]=true;
  for(Lint q=low;q<=high;q++){
   if(composite[q-low])continue;
   bool ok=false;
   for(int i:bins[scale*q/B-50000])if(rows[i].covers(q,B)){ok=true;break;}
   check(ok,"uncovered q = "+to_string(q));
   ++count;
  }
 }
 cout<<"Verified "<<count<<" prime chains using "<<rows.size()<<" rows\n";
}
