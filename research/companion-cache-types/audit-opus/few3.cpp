// cruel adversary on L+1 pages, online-controlled graph; is there a cycle with q-ratio below r?
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int main(int c,char**v){int n=atoi(v[1]);int m=atoi(v[2]);V ks(m),cs(m);for(int i=0;i<m;i++){ks[i]=atoi(v[3+i]);cs[i]=atoi(v[3+m+i]);}
 size_t cap=atoll(v[3+2*m]);
 vector<int> ty;for(int i=0;i<m;i++)for(int x=0;x<cs[i];x++)ty.push_back(i);int P=ty.size();
 vector<pair<int,int>> C; // shared mask, dedicated mask
 for(int s=0;s<1<<P;s++)if(__builtin_popcount(s)==n)for(int h=0;h<P;h++)if(!(s>>h&1)){int d=((1<<P)-1)&~s&~(1<<h);V k(m);for(int q=0;q<P;q++)if(d>>q&1)k[ty[q]]++;if(k==ks)C.push_back({s,d});}
 int N=C.size();map<pair<int,int>,int>ix;for(int i=0;i<N;i++)ix[C[i]]=i;
 vector<V> D(N,V(N));for(int i=0;i<N;i++)for(int j=0;j<N;j++)D[i][j]=__builtin_popcount(C[j].first&~C[i].first)+__builtin_popcount(C[j].second&~C[i].second);
 V H(N);for(int i=0;i<N;i++)H[i]=__builtin_ctz(((1<<P)-1)&~(C[i].first|C[i].second));
 vector<V> S(N);for(int i=0;i<N;i++){int h=H[i];for(int q=0;q<P;q++){if(C[i].first>>q&1)S[i].push_back(ix.at({C[i].first^(1<<q)^(1<<h),C[i].second}));else if((C[i].second>>q&1)&&ty[q]==ty[h])S[i].push_back(ix.at({C[i].first,C[i].second^(1<<q)^(1<<h)}));}}
 // page renamings inside types
 vector<V> perm;{V p(P);iota(p.begin(),p.end(),0);do{bool ok=1;for(int i=0;i<P;i++)ok&=ty[p[i]]==ty[i];if(ok)perm.push_back(p);}while(next_permutation(p.begin(),p.end()));}
 auto ap=[&](int s,const V&p){int r=0;for(int q=0;q<P;q++)if(s>>q&1)r|=1<<p[q];return r;};
 vector<V> pc;for(auto&p:perm){V r(N);for(int i=0;i<N;i++)r[i]=ix.at({ap(C[i].first,p),ap(C[i].second,p)});pc.push_back(r);}
 auto canon=[&](int o,const string&w){string b;for(auto&r:pc){string t(N+1,0);t[0]=(char)r[o];for(int i=0;i<N;i++)t[1+r[i]]=w[i];if(b.empty()||t<b)b=t;}return b;};
 unordered_map<string,int>id;vector<const string*>ord;vector<array<int,9>>E;vector<char>dd;
 auto get=[&](const string&s){auto it=id.emplace(s,(int)ord.size());if(it.second)ord.push_back(&it.first->first);return it.first->second;};
 for(int i=0;i<N;i++)get(canon(i,string(N,0)));
 for(size_t j=0;j<ord.size();j++){if(ord.size()>cap){puts("cap");return 0;}string s=*ord[j];int o=(unsigned char)s[0],h=H[o];string w(N,0);int mn=99;V nw(N,99);
  for(int i=0;i<N;i++)if(H[i]!=h)for(int k=0;k<N;k++)nw[k]=min(nw[k],s[1+i]+D[i][k]);for(int x:nw)mn=min(mn,x);for(int k=0;k<N;k++)w[k]=nw[k]-mn;
  array<int,9>e;e.fill(-1);int t=0;for(int x:S[o])e[t++]=get(canon(x,w));E.push_back(e);dd.push_back(mn);}
 printf("n=%d m=%d L=%d placements %d states %zu\n",n,m,P-1,N,E.size());fflush(stdout);
 for(int num=(P-1)*20;num>=(P-1)*20-40;num-=1){vector<int>X(E.size(),0);V par(E.size(),-1);bool conv=0;int it=0;for(;it<300;it++){bool ch=0;for(int j=(int)E.size()-1;j>=0;j--)for(int y:E[j])if(y>=0){int z=X[y]+num*dd[j]-20;if(z>X[j]){X[j]=z;ch=1;par[j]=y;}}if(!ch){conv=1;break;}}
  printf(" ratio %.2f %s it %d\n",num/20.,conv?"FORCED":"not forced (within iteration cap)",it);fflush(stdout);if(!conv){vector<int>col(E.size(),0);int found=0;for(size_t a=0;a<E.size()&&found<5;a++){int j=a;while(j>=0&&!col[j]){col[j]=a+1;j=par[j];}if(j>=0&&col[j]==(int)a+1){int st=j,l=0,sd=0;do{l++;sd+=dd[j];j=par[j];}while(j!=st);printf("  cycle: online %d offline %d\n",l,sd);found++;}}}if(conv)break;}
}
