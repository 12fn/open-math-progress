// The referee's check of the substitution. No limit on the length of squares.
// usage: lower_all pieces.txt [length count]: source words of length 1 to 4, or 5 to 7 with "deep" as last argument;
// with length and count, also that many random source words. Exit code 0 only if every test passes.
// Insertion test: for the edited word v and inserted position g,
// a square of half-length p covers g iff the maximal run {j: v[j]=v[j+p]} in the window of squares covering g has length >= p.
// Computed as lcs/lce around the forced pair, for every p up to |v|/2 (no cutoff on p).
#include <bits/stdc++.h>
using namespace std; typedef string S;
S E[3]; vector<int> G[3]; const char* INS[3]={"111112112112","111211121112","112111112112"};
S H[3]; vector<int> M[3];
static bool sqany(const S&w,long*mx=0){long n=w.size();for(long p=1;2*p<=n;p++){long run=0;for(long j=0;j+p<n;j++){if(w[j]==w[j+p]){if(++run>=p)return true;}else run=0;}}return false;}
// square covering position g of v
static bool cover(const char*v,long n,long g){
  for(long p=1;2*p<=n;p++){
    // g in first half: v[g]==v[g+p]; g in second half: v[g]==v[g-p]
    if(g+p<n&&v[g]==v[g+p]){long r=1;while(r<p&&g+p+r<n&&v[g+r]==v[g+p+r])r++;long l=0;while(l+r<p&&g-l-1>=0&&v[g-l-1]==v[g+p-l-1])l++;if(l+r>=p)return true;}
    if(g-p>=0&&v[g]==v[g-p]){long l=1;while(l<p&&g-p-l>=0&&v[g-l]==v[g-p-l])l++;long r=0;while(l+r<p&&g+r+1<n&&v[g+r+1]==v[g-p+r+1])r++;if(l+r>=p)return true;}
  } return false;}
static bool srcsf(const S&s){return !sqany(s);}
static void gen(int n,S&s,vector<S>&o){if((int)s.size()==n){o.push_back(s);return;}for(char c='0';c<'3';c++){s+=c;if(srcsf(s))gen(n,s,o);s.pop_back();}}
static long test(const S&src,bool all,long&bad,long&extra){ // returns marks tested
  S w;vector<int> mk;for(char c:src){for(int m:M[c-'0'])mk.push_back(w.size()+m);w+=H[c-'0'];}
  if(sqany(w)){printf("SQUARE in image of %s\n",src.c_str());bad++;}
  long t=0;set<int> ms(mk.begin(),mk.end());S v(w.size()+1,0);
  for(long g=1;g<(long)w.size();g++){bool m=ms.count(g);if(!m&&!all)continue;
    memcpy(&v[0],&w[0],g);v[g]='0'+(3-(w[g-1]-'0')-(w[g]-'0'));memcpy(&v[g+1],&w[g],w.size()-g);
    bool c=cover(v.data(),v.size(),g);if(m){t++;if(c){bad++;if(bad<5)printf("ILLEGAL mark src %s g=%ld\n",src.c_str(),g);}}else if(!c)extra++;}
  return t;}
int main(int ac,char**av){ifstream f(av[1]);f>>E[1]>>E[2];string line;getline(f,line);for(int i=1;i<=2;i++){getline(f,line);stringstream ss(line);int x;while(ss>>x)G[i].push_back(x);}
  int extraL=ac>2?atoi(av[2]):0, nl=ac>3?atoi(av[3]):0;
  for(int x=0;x<3;x++){int st=0;for(const char*d=INS[x];*d;d++){int k=*d-'0';for(int g:G[k])M[x].push_back(H[x].size()+g);for(char c:E[k])H[x]+=char('0'+(c-'0'+st)%3);st=(st+k)%3;}
    printf("H%d len %zu marks %zu distinct %zu endstate %d\n",x,H[x].size(),M[x].size(),set<int>(M[x].begin(),M[x].end()).size(),st);}
  int L=H[0].size();int P=0,Q=0;for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){int i=0;while(H[a][i]==H[b][i])i++;int j=0;while(H[a][L-1-j]==H[b][L-1-j])j++;P=max(P,i);Q=max(Q,j);}
  printf("lcp %d lcs %d\n",P,Q);
  vector<S> C;for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)C.push_back(H[a]+H[b]);
  // minimal synchronising length
  for(int len=600;len<=640;len++){map<S,int> mp;bool ok=true;for(auto&W:C)for(int i=0;i<L&&ok;i++){auto r=mp.emplace(W.substr(i,len),i);if(r.first->second!=i)ok=false;}if(ok){printf("least sync length (from 600) %d\n",len);break;}}
  int mxm=0;for(auto&W:C)for(auto&V:C)for(int i=0;i<L;i++){int r=0;while(r<30&&W[i+r]==V[i+1+r])r++;mxm=max(mxm,r);}printf("max match at shift +1: %d\n",mxm);
  long bad=0,ex=0;bool deep=S(av[ac-1])=="deep";for(int n=deep?5:1;n<=(deep?7:4);n++){vector<S>o;S s;gen(n,s,o);long t=0;for(auto&x:o)t+=test(x,n==2,bad,ex);printf("src len %d sources %zu edits %ld bad %ld, legal gaps without a mark (length 2 only) %ld\n",n,o.size(),t,bad,ex);fflush(stdout);}
  mt19937 rng(7);for(int k=0;k<nl;k++){S s;// random squarefree by backtracking
    while((int)s.size()<extraL){int c0=rng()%3;bool ok=false;for(int q=0;q<3&&!ok;q++){s+=char('0'+(c0+q)%3);if(srcsf(s))ok=true;else s.pop_back();}if(!ok)s.resize(max(0,(int)s.size()-8));}
    long t=test(s,false,bad,ex);printf("random src %s edits %ld bad %ld\n",s.c_str(),t,bad);fflush(stdout);}
  printf("%s\n",bad||ex?"FAILED":"no square found");return bad||ex;}
