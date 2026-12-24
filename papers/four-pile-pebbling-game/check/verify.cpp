#include "automata.h"
const Linear a=var(0),b=var(1),c=var(2),d=var(3),k=var(4);
#include "rules.h"
int code(V q){return 1000*q[0]+100*q[1]+10*q[2]+q[3];}
DFA pairs(V q){
    if(q[0]!=q[1]||q[2]!=q[3]) return constant(false);
    return (a==b)&&(c==d);
}
DFA ordering(V q){
    DFA f=constant(true);
    for(int i=1;i<4;i++)if(q[i]==q[i-1]) f=f&&(var(i)<=var(i-1));
    return f;
}
// Extend from decreasing residue order within equal quotients.
DFA symmetric(V q,DFA f){
    for(int i=1;i<4;i++) for(int j=i;j>0&&q[j]==q[j-1];j--){
        V p{0,1,2,3};
        swap(p[j-1],p[j]);
        f=f||substitute(f,p);
    }
    return f;
}
using Table=map<int,DFA>;
DFA nextP(V q,const Table &prev,DFA domain){
    for(int i=0;i<4;i++) if(q[i]>0) for(int j=0;j<4;j++)if(i!=j){
        for(bool wrap:{false,true}){
            V t=q;
            t[i]--;
            if(!wrap)t[j]++;
            V p{0,1,2,3};
            sort(p.begin(),p.end(),[&](int l,int r){return t[l]>t[r];});
            sort(t.rbegin(),t.rend());
            auto &goal=prev.at(code(t));
            if(goal.empty_language())continue;
            DFA win=substitute(goal,p,j,wrap);
            if(wrap)win=win&&(var(j)==0);
            domain=domain&&!win;
            if(domain.empty_language())return domain;
        }
    }
    return domain;
}
// Test only totals of parity opposite to k in the explicit table.
DFA selected(V q,bool odd){
    int sum=accumulate(q.begin(),q.end(),0);
    return even(a+b+c+d+(odd?0:sum+1));
}
V decode(int t){return V{t/1000,t/100%10,t/10%10,t%10};}

// Independent regression test of both automata against literal moves.
// Keep previous P layer by (b,c,d), since the total supplies a.
bool accepts(const DFA &f,V x,int K){
    int state=0;
    for(int bit=1;bit<=K;bit*=2){
        int z=(K&bit)?16:0;
        for(int i=0;i<4;i++) if((x[i]%(K+1))&bit)z|=1<<i;
        state=f[state].next[z];
    }
    return f[state].accept;
}
void regress(int K,const Table &S,const Table &T){
    assert(K<=15);
    static bool P[2][100][70][50];
    int n=0;
    for(int m=0;m<=7*(K+1)+4*K;m++)
    for(int w=0;4*w<=m;w++)for(int z=w;3*z<=m-w;z++)
    for(int y=z;2*y<=m-z-w;y++){
        V x{m-w-z-y,y,z,w},q=x;
        for(int &i:q)i/=K+1;
        if(accumulate(q.begin(),q.end(),0)>7)continue;
        bool loss=true;
        for(int i=0;i<4;i++)if(x[i]>K)for(int j=0;j<4;j++)if(i!=j){
            V u=x;
            u[i]-=K+1;
            u[j]+=K;
            sort(u.rbegin(),u.rend());
            if(P[1-m%2][u[1]][u[2]][u[3]])loss=false;
        }
        P[m%2][y][z][w]=loss;
        assert(accepts(((m+K)%2?S:T).at(code(q)),x,K)==loss);
        n++;
    }
    cout<<"raw comparison k "<<K<<" positions "<<n<<endl;
}

void check(bool odd){
    Table S,T;
    DFA domain=(4<=k)&&(odd?!even(k):even(k))&&(a<=k)&&(b<=k)&&(c<=k)&&(d<=k);
    cout<<(odd?"odd":"even")<<" k, quotient pattern and state counts for S and T"<<endl;
    for(int s=0;s<=7;s++)
    for(int i=0;i<=s;i++)for(int j=0;j<=i;j++)for(int l=0;l<=j;l++){
        int h=s-i-j-l;
        if(h<0||h>l)continue;
        V q{i,j,l,h};
        int t=code(q);
        auto ep=domain&&selected(q,odd)&&ordering(q)&&(cases(t,odd)||pairs(q));
        S[t]=symmetric(q,ep);
    }
    assert(S.size()==38);
    for(auto &[t,ep]:S){
        V q=decode(t);
        T[t]=nextP(q,S,domain&&!selected(q,odd));
        cout<<t<<" "<<ep.size()<<" "<<T[t].size()<<endl;
    }
    for(auto &[t,ep]:S){
        V q=decode(t);
        auto sorted=ep&&ordering(q);
        DFA pred=nextP(q,T,domain&&selected(q,odd)&&ordering(q));
        assert(product(pred,sorted,'^').empty_language());

        // Additional check of the two families above 7k+5.
        Linear total=a+b+c+d;
        for(int x:q)for(int z=0;z<x;z++)total=total+k+1;
        Linear cut=k+k+k+k+k+k+k+5;
        DFA expected=constant(false);
        if(odd&&t==4000)expected=(b==a+2)&&(c==b)&&(d==b);
        if(odd&&t==3110)expected=(a==k-1)&&(b==k)&&(c==k)&&(d==0);
        DFA diff=product(sorted&&!pairs(q),domain&&ordering(q)&&expected,'^');
        assert((diff&&(cut<total)).empty_language());
    }
    cout<<"38 recurrence and 38 upper layer checks passed"<<endl;
    for(int K=odd?5:4;K<=15;K+=2)regress(K,S,T);
}
#ifdef NDEBUG
#error Assertions must be enabled
#endif
int main(){
    check(true);
    check(false);
}
