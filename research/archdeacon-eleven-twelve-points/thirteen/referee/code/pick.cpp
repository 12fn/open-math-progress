// pick list.txt minS maxS [e] : rows of a "score even5 parent rows" list
#include "sys.hpp"
int main(int c,char**v){ ifstream in(v[1]); int lo=atoi(v[2]),hi=atoi(v[3]); bool ev=c>4; string L; while(getline(in,L)){stringstream ss(L);int s,e,p;ss>>s>>e>>p;string r;getline(ss>>ws,r);if(s>=lo&&s<=hi&&(!ev||e))cout<<r<<"\n";} }
