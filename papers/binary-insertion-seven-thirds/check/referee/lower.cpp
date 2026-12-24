// (F5) again, with an exact test over all subsets on factor images and on long words, and direct tests on words of up to
// about 900,000 bits. Takes about seven minutes.
// With the argument quick it stops after the factor images (a few seconds).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<char> W;
// all-period test: a run of >=need matches at shift p covers some multiple of need
bool legal(const W&w,int*pp=0){int n=w.size();for(int p=1;;p++){int l=7*p/3+1;if(l>n)break;int need=l-p;
  for(int c=need-1;c+p<n;c+=need){ if(w[c]!=w[c+p])continue; int a=c,b=c;while(a>0&&w[a-1]==w[a-1+p])a--;while(b+1+p<n&&w[b+1]==w[b+1+p])b++;if(b-a+1>=need){if(pp)*pp=p;return false;}}}
 return true;}
bool legalnaive(const W&w){int n=w.size();for(int i=0;i<n;i++)for(int p=1;i+7*p/3+1<=n;p++){int l=7*p/3+1;bool ok=true;for(int j=i;j+p<i+l;j++)if(w[j]!=w[j+p]){ok=false;break;}if(ok)return false;}return true;}
// exact existence of an edited violation, over ALL subsets; dmax bounds the shift in runs
bool anyviol(const string&R,int dmax){int n=R.size();vector<int>al(3*0+4);
 for(int d=2;d<=dmax&&d<n;d+=2){vector<int>m(d),c(d);
  for(int i=0;i+2*d<n;i++){ // factor starts in run i
   fill(m.begin(),m.end(),3);fill(c.begin(),c.end(),0);
   int e=i+1; // interior runs i+1..e-1
   for(;e<n&&e<=i+3*d+3;e++){
     if(e>=i+2*d){ // e is last (partial) run
       ll sc=0;for(int r=0;r<d;r++){ll b=-1e9;for(int x=1;x<=2;x++)if(m[r]>>(x-1)&1){ll L=(ll)c[r]*x;
          if(i%d==r)L+=min(x,R[i]=='1'?1:2); if(e%d==r)L+=min(x,R[e]=='1'?1:2); b=max(b,3*L-7*x);}sc+=b;}
       if(sc>0)return true;}
     int r=e%d;m[r]&=R[e]=='1'?1:R[e]=='2'?2:3;c[r]++;if(!m[r])break;}
  }}
 return false;}
W expand(const string&R,const vector<char>&on){W w;int b=0;size_t k=0;for(char c:R){int l=c=='2'?2:1;if(c=='3')l+=on[k++];while(l--)w.push_back(b);b^=1;}return w;}
int main(int argc,char**){mt19937_64 g(12345);
 vector<string>T;{ifstream f("../blocks.txt");string s;while(f>>s)T.push_back(s);}
 // validate legal and anyviol
 {int v=0,nv=0;for(int t=0;t<6000;t++){int n=3+g()%28;string R;if(t%2){for(int i=0;i<n;i++)R+="123"[g()%3];}else{string A;for(int q=0;q<3;q++)A+=T[g()%3];int s=g()%(A.size()-n);R=A.substr(s,n);if(t%4==0){for(int q=0;q<2;q++)R[g()%n]="123"[g()%3];}}
   int k=count(R.begin(),R.end(),'3');if(k>11)continue;bool any=false;for(int m=0;m<(1<<k);m++){vector<char>on(k);for(int i=0;i<k;i++)on[i]=m>>i&1;W w=expand(R,on);bool a=legal(w);if(a!=legalnaive(w)){puts("LEGAL MISMATCH");return 1;}any|=!a;}
   // p=1 cannot occur: runs <=2
   if(any!=anyviol(R,n)){printf("MISMATCH %s %d\n",R.c_str(),any);return 1;}(any?v:nv)++;}
  printf("procedure = brute force on random strings: %d violating, %d clean\n",v,nv);}
 map<char,string>fI={{'0',"012"},{'1',"02"},{'2',"1"}},fS={{'0',"001"},{'1',"00111"}};
 auto fixp=[&](map<char,string>f,size_t n){string w="0";while(w.size()<n){string x;for(char c:w)x+=f[c];w=x;}return w;};
 string U=fixp(fI,60000),V=fixp(fS,60000);
 auto run=[&](const string&s,int off){string R;for(char c:s)R+=T[off+c-'0'];return R;};
 {set<string>F;for(size_t i=0;i+9<=U.size();i++)F.insert(U.substr(i,9));int bad=0;for(auto&s:F)bad+=anyviol(run(s,0),1<<20);printf("I: %zu factor images, all subsets, violating: %d\n",F.size(),bad);}
 {set<string>F;for(size_t i=0;i+18<=V.size();i++)F.insert(V.substr(i,18));int bad=0;ll tests=0;for(auto&s:F){string R=run(s,3);int k=count(R.begin(),R.end(),'3');vector<char>on(k);bad+=!legal(expand(R,on));tests++;for(int i=0;i<k;i++){on[i]=1;bad+=!legal(expand(R,on));on[i]=0;tests++;}}printf("S: %zu factor images, %lld tests, violating: %d\n",F.size(),tests,bad);}
 if(argc>1)return 0;
 // long range, exact over all subsets
 {string R=run(U.substr(0,500),0);printf("I prefix %zu runs, all shifts, all subsets: viol %d\n",R.size(),anyviol(R,1<<20));fflush(stdout);
  R=run(U.substr(31234,500),0);printf("I inner %zu runs: viol %d\n",R.size(),anyviol(R,1<<20));fflush(stdout);}
 // tests with random and extreme subsets on long words
 {int bad=0,t=0;for(int rep=0;rep<60;rep++){int len=rep<50?300+g()%1500:15000;string s=U.substr(g()%(U.size()-len),len);string R=run(s,0);int k=count(R.begin(),R.end(),'3');vector<char>on(k);
   double q[]={0,1,.5,.1,.9,.02,.98};int kind=rep%12;
   vector<int>tag;for(char c:s){int z=count(T[c-'0'].begin(),T[c-'0'].end(),'3');for(int i=0;i<z;i++)tag.push_back((c-'0')*7+i);}
   uint64_t mask=g();
   for(int i=0;i<k;i++)on[i]=kind<7?(g()%1000000<q[kind]*1000000):kind==7?i%2:kind==8?i%3==0:kind==9?(mask>>tag[i]&1):kind==10?(i<k/2):__builtin_popcount(i)%2;
   W w=expand(R,on);int p=0;if(!legal(w,&p)){bad++;printf("BAD kind %d p %d\n",kind,p);}t+=1;if(rep>=50)printf("  long %zu bits kind %d ok\n",w.size(),kind);}
  printf("I subset tests %d bad %d\n",t,bad);}
 {int bad=0,t=0;string s=V.substr(20000,60);string R=run(s,3);int k=count(R.begin(),R.end(),'3');vector<char>on(k);for(int i=0;i<k;i++){on[i]=1;bad+=!legal(expand(R,on));t++;on[i]=0;}
  s=V.substr(0,12000);R=run(s,3);k=count(R.begin(),R.end(),'3');on.assign(k,0);W w0=expand(R,on);bad+=!legal(w0);t++;for(int j=0;j<60;j++){int i=j<5?j:j<10?k-1-(j-5):g()%k;on[i]=1;bad+=!legal(expand(R,on));t++;on[i]=0;}
  printf("S single tests %d (long word %zu bits) bad %d\n",t,w0.size(),bad);
  int two=0;R=run(V.substr(0,40),3);k=count(R.begin(),R.end(),'3');on.assign(k,0);for(int i=0;i<k;i++)for(int j=0;j<i;j++){on[i]=on[j]=1;two+=!legal(expand(R,on));on[i]=on[j]=0;}printf("S pairs (not claimed) violating: %d of %d\n",two,k*(k-1)/2);}
}
