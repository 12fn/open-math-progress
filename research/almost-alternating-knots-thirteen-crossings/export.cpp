#define main unused_main
#include "search.cpp"
#undef main
int main(int argc,char**argv){
 string k;int n;
 map<string,Map> base;
 while(cin>>k>>n){
   Map d{};d.n=4*n;int p[50]={};
   for(int i=0;i<d.n;i++){
     int a;cin>>a;if(p[a])d.join(i,p[a]-1);else p[a]=i+1;
   }
   base[k]=d;
 }
 set<string> done;
 for(int i=1;i<argc;i++){
   ifstream f(argv[i]);string line;
   while(getline(f,line)){
     istringstream s(line);int steps,best;
     s>>k>>steps>>best;
     if(best>2||!done.insert(k).second)continue;
     Map d=base.at(k);
     cout<<k;
     char sep; Move m;
     do{
       cout<<" ";
       int a=2;
       for(int j=0;j<d.n/2;j++){
         if(j)cout<<",";
         cout<<a;a=d.e[a]^2;
       }
       assert(a==2);
       if(!(s>>m.t>>sep>>m.a>>sep>>m.b>>sep>>m.c))break;
       d=d.change(m);
     }while(true);
     cout<<endl;
   }
 }
}
