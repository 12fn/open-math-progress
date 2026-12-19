// Exact search for the sample. Parameterize by W throughout the suffix
// and solve one linear equation at a time. No exclusions or phase cutoffs.
#include <bits/stdc++.h>
using namespace std;
using I=long long;
using Z=__int128;
struct Expr{
    Z slope,intercept;
    Expr operator-(Expr x)const{return {slope-x.slope,intercept-x.intercept};}
    Expr twice()const{return {2*slope,2*intercept};}
};
Z floor_div(Z a,Z b){assert(b>0);return a/b-(a%b<0);}
struct Search{
    I m;int k,j;
    // For fixed m, select a digit now at remaining pair count f, or
    // consume the next bit of m and recurse with one fewer pair step.
    bool reach(I w,int t,int f){
        I d=1LL<<f,b=m&-d,count=(1LL<<t)-1;
        if(w<count*b||w>count*(b+d))return false;
        if(!f||!t)return true;
        return reach(w,t,f-1)||(!(w&1)&&(reach((w-b)/2,t-1,f)||reach((w-b-d)/2,t-1,f)));
    }
    bool after(array<Expr,3> st,int budget,Z low,Z high){
        if(low>high)return false;
        for(int i=0;i<3;i++){
            auto x=st[i],y=st[(i+1)%3],z=st[(i+2)%3];
            if(x.slope>y.slope)swap(x,y);
            Expr diff=y-x;
            Z a=diff.slope,b=diff.intercept;
            if(!a){
                // A whole line of ties would imply an initially dyadic x/n.
                if(!b){
                    for(I w=low;w<=high;w++)if(reach(w,j,k))return true;
                }else if(budget){
                    if(b<0)swap(x,y);
                    if(after({x.twice(),y-x,z},budget-1,low,high))return true;
                }
            }else if(a*low+b>0){
                if(budget&&after({x.twice(),diff,z},budget-1,low,high))return true;
            }else if(a*high+b<0){
                if(budget&&after({x-y,y.twice(),z},budget-1,low,high))return true;
            }else{
                Z root=floor_div(-b,a);
                bool integer=root*a==-b;
                if(integer&&reach(root,j,k))return true;
                if(budget&&(after({x.twice(),diff,z},budget-1,root+1,high)
                    ||after({x-y,y.twice(),z},budget-1,low,root-integer)))return true;
            }
        }
        return false;
    }
    bool safe(int M,I n,I a,I b){
        assert(M>=0&&M<=54&&a>0&&b>0&&a+b<n&&n>5*(1LL<<M)&&5*n<28*(1LL<<M));
        for(j=0;j<=M;j++){
            Z x=Z(a)<<j,t=n-x;
            if(t<2)break;
            for(k=0;k<=M-j;k++){
                int l=M-j-k;
                I T=1LL<<k, cap=((1LL<<j)-1)*T;
                for(I y:{b,n-a-b}){
                    Z raw=Z(y)*T;
                    // The three direct ties. Each gives an integer interval
                    // for m and then one value of W.
                    for(Z v:{x,t/2}){
                        if(v>t-1||(v!=x&&2*v!=t))continue;
                        I end=min<Z>(T-1,floor_div(raw-v,t));
                        for(m=max<Z>(0,-floor_div(v+a*Z(cap)-raw,t));m<=end;m++){
                            Z delta=raw-v-t*m;
                            if(delta%a==0&&reach(delta/a,j,k))return false;
                        }
                    }
                    if(!l)continue;
                    Z hi=min(x,t)-1;
                    I end=min<Z>(T-1,floor_div(raw-1,t));
                    for(m=max<Z>(0,-floor_div(hi+a*Z(cap)-raw,t));m<=end;m++){
                        Z Y=raw-m*t;
                        Z low=max<Z>(0,-floor_div(hi-Y,a)), high=min<Z>(cap,floor_div(Y-1,a));
                        if(after({Expr{a,x-Y},Expr{-2*a,2*Y},Expr{a,t-Y}},l-1,low,high))return false;
                    }
                }
            }
        }
        return true;
    }
};
int main(){
    int M;I n,a,b;
    while(cin>>M>>n>>a>>b)cout<<Search{}.safe(M,n,a,b)<<'\n';
}
