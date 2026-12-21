from pathlib import Path
src=Path('solve.cpp').read_text()
s=src[:src.index('int main')]+"""
int main(){
 int best=110;
 for(int len=1;len<=50;len++)
 for(int cycle=3;cycle<=min(16,len+8);cycle++)
 for(int mode=0;mode<=12;mode++){
   Graph G;
   int n=len+cycle;
   if(2*n+1>=best)continue;
   G.make(2,mode==0,len,cycle);
   if(mode==1)G.edge(1,n+1);
   if(mode==2)G.edge(1,n+2);
   if(mode==3)G.edge(2,n+2);
   if(mode==4)G.edge(0,2);
   if(mode==5)G.edge(0,3);
   if(mode==6)G.edge(0,4);
   if(mode==7)G.edge(0,5);
   if(mode==8){G.edge(1,n+1);G.edge(2,n+2);}
   if(mode>8){int u=0;for(int i=0;i<=mode-8;i++)u=G.node(u);if(mode>9)G.edge(u,0);}
   double db=G.solve(false);
   if(db<=0)continue;
   double bd=G.solve(true);
   if(bd<=0)continue;
   best=G.a.size();
   cerr<<len<<" "<<cycle<<" "<<mode<<" "<<best<<" "<<bd<<" "<<db<<"\\n";
 }
}
"""
Path('explore.cpp').write_text(s)
