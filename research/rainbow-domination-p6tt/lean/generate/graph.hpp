// Temporary edge stream uses little-endian uint16, uint16, uint8.
#include <bits/stdc++.h>
using namespace std;
int k,q,n;
struct E{int a,b,c;};
vector<E> edges;
int rho(int a){return a/q+a%q*(n/q);}
int parse(string s){int a=0;for(int i=5;i>=0;i--)a=q*a+s[i]-'0'-(k==3);return a;}
int leanDigit(int c){return k==3?c:(c==0?2:(c<=2?c-1:c));}
void readEdges(char *arg){
 k=atoi(arg);q=k+3;n=pow(q,6);E z={};edges.reserve(k==2?7600000:35000000);
 while(fread(&z.a,2,1,stdin)){if(!fread(&z.b,2,1,stdin)||!fread(&z.c,1,1,stdin))abort();edges.push_back(z);}
}
