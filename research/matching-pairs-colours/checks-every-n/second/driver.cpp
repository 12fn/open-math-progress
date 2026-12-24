// Exposes the bounds used in the certificates, so that check_def.py can compare them with values from the definition.
#include "../lemC.h"
#include <iostream>
#include <string>
#define main main_certZ
#define Bx BxZ
#include "../certZ.cpp"
#undef main
#undef Bx
#define main main_certS
#define one oneS
#define Bx BxS
#include "../certS.cpp"
#undef main
#undef one
#undef Bx
#define main main_certU
#define one oneU
#include "../certU.cpp"
#undef main
int main(){ Up up; std::string f; std::cout.precision(17); while(std::cin>>f){
  if(f=="C"){int n;D x,s,th;std::cin>>n>>x>>s>>th; std::cout<<ratioC(n,I(x),I(s),th,100000)<<std::endl;}
  if(f=="Z"){int m;D x;std::cin>>m>>x; std::cout<<Zlow(m,I(x))<<std::endl;}
  if(f=="Y1"){D a,x,B;std::cin>>a>>x>>B; std::cout<<Yone(I(a),I(x),I(B),false)<<std::endl;}
  if(f=="Yd"){D a,x,B;std::cin>>a>>x>>B; std::cout<<Yone(I(a),I(x),I(B),true)<<std::endl;}
  if(f=="YL"){D x,b;std::cin>>x>>b; std::cout<<Ylow(x,I(b))<<std::endl;}
  if(f=="DU"){int n;D x;std::cin>>n>>x; std::cout<<Dunif(n,x)<<std::endl;}
  if(f=="YU"){D a,x,b;int d;std::cin>>a>>x>>b>>d; std::cout<<YU(a,I(a),I(x),b,d)<<std::endl;}
  if(f=="rho"){D x,s;std::cin>>x>>s; std::cout<<rho(I(x),I(s))<<std::endl;} } }
