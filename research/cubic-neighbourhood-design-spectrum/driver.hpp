#include <string>
#include <cstring>
void validate(const Graph& g){
 for(int i=0;i<28;i++){
  assert(g[i]<=all && popcount(g[i])==3 && !(g[i]&bit(i)));
  each(j,g[i])assert((g[j]&bit(i)) && !(g[i]&g[j]));
  for(int j=0;j<i;j++)assert(popcount(g[i]&g[j])<2);
 }
}
int main(int argc,char** argv){
 assert(argc>=2);
 for(int k=1;k<argc;k++){
  FILE *in=fopen(argv[k],"r");assert(in);
  int n=0;
  uint64_t hash=0;
  int lo=0,hi=10000;
  if(getenv("LO"))lo=atoi(getenv("LO"));
  if(getenv("HI"))hi=atoi(getenv("HI"));
  Graph g;
  fill(nodes,nodes+44,0);
  auto start=clock();
  while(n<hi&&fscanf(in,"%u",&g[0])==1){
   for(int i=1;i<28;i++)assert(fscanf(in,"%u",&g[i])==1);
   if(n++<lo)continue;
   validate(g);
   for(auto u:g)hash=(hash^u)*1099511628211ULL;
   if(testp(g)){
    puts("FOUND");show(g);
    for(int i=0;i<42;i++){
     for(int x:rows[best[i]].v)printf("%d ",x);
     puts("");
    }
    fflush(stdout);return 1;
   }
  }
  assert(!ferror(in)&&n>lo&&(n==hi||feof(in)));
  fclose(in);
  printf("OK %s %d %d %016llx %lld %.3f\n",argv[k],lo,n,(unsigned long long)hash,accumulate(nodes,nodes+44,0LL),double(clock()-start)/CLOCKS_PER_SEC);
  fflush(stdout);
 }
}
