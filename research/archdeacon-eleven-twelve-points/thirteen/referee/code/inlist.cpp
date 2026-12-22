// inlist rows.txt big.txt : is every class of rows.txt in big.txt (fixed-width sorted lex-min text)
#include "sys.hpp"
int main(int c,char**v){ unordered_set<Key,KH>S; for(auto&x:load(v[1]))S.insert(canon(x)); size_t n0=S.size(); ifstream f(v[2]); string L; vector<string>B; 
 auto run=[&]{ vector<char>h(B.size()); vector<Key>K(B.size());
#pragma omp parallel for schedule(static)
  for(size_t i=0;i<B.size();i++){Sys x;parse(B[i],x);K[i]=canon(x);h[i]=S.count(K[i]);} for(size_t i=0;i<B.size();i++)if(h[i])S.erase(K[i]); B.clear(); };
 while(getline(f,L)){B.push_back(L); if(B.size()==1<<18)run();} run(); printf("%zu classes, missing from big list: %zu\n",n0,S.size()); }
