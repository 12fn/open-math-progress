#include<bits/stdc++.h>
using namespace std;
constexpr int N=24,R=23,E=276,H=E+N*R,V=R*E;
int A[E],B[E],idx[N][N],cost[N][N][R],c[V],inc[V][3],init[E];
void input(){
 int i,j,r,k,e=0;
 for(i=0;i<N;i++)for(j=i+1;j<N;j++)A[e]=i,B[e]=j,idx[i][j]=idx[j][i]=e++;
 for(int h=0;h<N*N*R;h++){cin>>k>>r>>i>>j; cost[i][j][r]=k;}
 for(int h=0;h<E;h++){cin>>i>>j>>r;init[idx[i][j]]=r;}
 for(int v=0;v<V;v++){
  r=v/E;e=v%E;i=A[e];j=B[e];
  c[v]=min(cost[i][j][r],cost[j][i][r]);
  inc[v][0]=e; inc[v][1]=E+r*N+i; inc[v][2]=E+r*N+j;
 }
}
void emit(const string &name,int *s){
 int val=0;for(int e=0;e<E;e++)val+=c[e+s[e]*E];
 ofstream out(name+".tmp");
 out<<"<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<Solution>\n  <MetaData>\n    <SolutionName>MinCost24_"<<val<<"</SolutionName>\n    <InstanceName>MinCost24</InstanceName>\n    <Contributor>Anonymous</Contributor>\n    <Date year=\"2026\" month=\"12\" day=\"19\"/>\n    <SolutionMethod>H</SolutionMethod>\n    <ObjectiveValue infeasibility=\"0\" objective=\""<<val<<"\"/>\n    <Remarks>Neighborhood search</Remarks>\n  </MetaData>\n  <Games>\n";
 for(int r=0;r<R;r++)for(int e=0;e<E;e++)if(s[e]==r){
  int i=A[e],j=B[e];if(cost[i][j][r]>cost[j][i][r])swap(i,j);
  out<<"    <ScheduledMatch home=\""<<i<<"\" away=\""<<j<<"\" slot=\""<<r<<"\"/>\n";
 }
 out<<"  </Games>\n</Solution>\n";out.close();rename((name+".tmp").c_str(),name.c_str());
}
