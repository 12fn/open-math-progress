s=open('ext.hpp').read()
a=s.index(' vector<St>cur{{0,0,0,0}},nx;'); 
new=r''' u128 touch[12]; for(int i=0;i<n;i++){touch[i]=0;for(int j=0;j<n;j++)if(j!=i)touch[i]|=(u128)1<<id[i][j];}
 auto pc=[](u128 v){return __builtin_popcountll((u64)v)+__builtin_popcountll((u64)(v>>64));};
 // Depth first; S+x is reached only from S = (S+x) minus its member lying in most bad triples (ties: least label). Each solution is met once.
 int gp[12]; u128 psum[13]; 
 auto rec=[&](auto&&self,int s,int mask,const uint8_t*cy,int f,const int*inc,u128 PS)->void{
  if(s==n){ Sys X; X.n=n+1; for(int i=0;i<n;i++){ X.r[i][0]=n; for(int j=0;j<n-1;j++)X.r[i][j+1]=P.r[i][(gp[i]+j)%(n-1)]; } for(int i=0;i<n;i++)X.r[n][i]=cy[i]; out(X,f); return; }
  int np=s*(s-1)/2;
  for(int x=0;x<n;x++)if(!(mask>>x&1)){ u128 p1=0,p2=0; for(int i=0;i<n;i++)if(mask>>i&1){p1|=U1[i][gp[i]][x];p2|=U2[i][gp[i]][x];}
     u128 A=p1&~p2&PS,B=p2&~p1&PS; int un=np-pc(A|B); if(f+un>cap[s+1])continue; u128 V=0; for(int i=0;i<s;i++)for(int j=i+1;j<s;j++)if(cy[i]<cy[j])V|=(u128)1<<id[cy[i]][cy[j]];
     for(int q=0;q<max(1,s);q++){ if(q)V^=touch[cy[q-1]]&PS; 
       for(int g=0;g<n-1;g++){ u128 bad=PS&~((V&~Mx[x][g]&A)|(~V&Mx[x][g]&B)); int nb=pc(bad); if(f+nb>cap[s+1])continue; int ni[12]; bool ok=true; ni[x]=nb;
         for(int j=0;j<n&&ok;j++)if(mask>>j&1){ ni[j]=inc[j]+pc(bad&touch[j]); if(ni[j]>nb||(ni[j]==nb&&j<x))ok=false; } if(!ok)continue;
         uint8_t z[13]; z[0]=x; for(int i=0;i<s;i++)z[i+1]=cy[(q+i)%s]; gp[x]=g; u128 P2=PS; for(int j=0;j<n;j++)if(mask>>j&1)P2|=(u128)1<<id[x][j]; self(self,s+1,mask|1<<x,z,f+nb,ni,P2); } } } };
 int inc0[12]={0}; uint8_t c0[13]={0}; rec(rec,0,0,c0,0,inc0,0); }
'''
open('ext.hpp','w').write(s[:a]+new)
