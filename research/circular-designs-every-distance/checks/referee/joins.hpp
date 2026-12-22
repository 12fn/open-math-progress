#pragma once
#ifdef NDEBUG
#error "Checks require assertions"
#endif
#include <bits/stdc++.h>
using namespace std;

// Codes use the constant coefficient first. Multiply as polynomials and
// divide by the monic modulus. No generator or logarithm is assumed.
struct Field {
    int q;
    vector<vector<int>> sum,prod;
    vector<int> opp,rec;
    vector<bool> square;
    Field(int p,const vector<int>& low) {
        assert(p>=3 && (p%2));
        for(int j=2;j*j<=p;++j) assert(p%j);
        int e=low.size();
        assert(e>0);
        q=1;
        for(int z:low){assert(0<=z && z<p); q*=p;}
        assert(q>=7 && q<=379);
        sum=prod=vector<vector<int>>(q,vector<int>(q));
        vector<vector<int>> digits(q,vector<int>(e));
        for(int i=0;i<q;i++){
            int h=i;
            for(int& z:digits[i]){z=h%p;h/=p;}
        }
        rec.assign(q,-1);opp=rec;square.assign(q,false);
        for(int i=0;i<q;i++) for(int j=0;j<q;j++){
            vector<int> c(2*e-1);
            for(int r=0;r<e;r++) for(int s=0;s<e;s++)
                c[r+s]+=digits[i][r]*digits[j][s];
            for(int h=2*e-2;h>=e;--h)
                for(int r=0;r<e;r++) c[h-e+r]-=(c[h]%p)*low[r];
            for(int r=e-1;r>=0;--r){
                sum[i][j]=sum[i][j]*p+(digits[i][r]+digits[j][r])%p;
                prod[i][j]=prod[i][j]*p+(c[r]%p+p)%p;
            }
            if(!sum[i][j]) opp[i]=j;
            if(prod[i][j]==1) rec[i]=j;
            if(i==j) square[prod[i][j]]=true;
        }
        for(int i=0;i<q;i++){
            assert(opp[i]>=0 && (!i || rec[i]>0));
            assert(prod[i][1]==i && sum[i][0]==i);
        }
        assert(count(square.begin(),square.end(),true)==(q+1)/2);
    }
    int add(int a,int b)const{return sum[a][b];}
    int sub(int a,int b)const{return sum[a][opp[b]];}
    int mul(int a,int b)const{return prod[a][b];}
    int inv(int a)const{assert(a);return rec[a];}
    int form(int dir,int state)const{
        int y=state/q;
        return dir==q ? y : add(state%q,mul(dir,y));
    }
};

using Six=array<int,6>;
struct Join {
    Field f;
    Six dirs;
    vector<int> step;
    vector<int> orbit()const{
        int n=step.size();
        vector<int> out;
        vector<bool> seen(n,false);
        int s=0;
        for(int i=0;i<n;i++){
            assert(0<=s && s<n && !seen[s]);
            out.push_back(s); seen[s]=true; s=step[s];
        }
        assert(s==0);
        return out;
    }
    void check()const{
        int q=f.q;
        assert(set<int>(dirs.begin(),dirs.end()).size()==6);
        for(int d:dirs) assert(d>=0 && d<q);
        assert(int(step.size())==q*q);
        orbit();
        for(int left=0;left<3;left++) for(int right=3;right<=3+left;right++){
            vector<int> bins(q*q,0);
            for(int s=0;s<q*q;s++)
                ++bins[f.form(dirs[left],s)+q*f.form(dirs[right],step[s])];
            for(int z:bins) assert(z==1);
        }
    }
    // Complete the six prescribed directions to an injection.
    vector<int> extend(int groups)const{
        vector<int> slopes(dirs.begin(),dirs.end());
        for(int j=f.q;j>=0 && int(slopes.size())<groups;--j)
            if(find(dirs.begin(),dirs.end(),j)==dirs.end()) slopes.push_back(j);
        assert(int(slopes.size())==groups);
        return slopes;
    }
};

inline Join construct(int p,const vector<int>& red,Six d,int alpha,int beta,int gamma,
                      int a,int b,int c1,int c2){
    Field F(p,red);
    int q=F.q;
    for(int z:d) assert(z>=0 && z<q);
    for(int z:{alpha,beta,gamma,a,b,c1,c2})assert(z>=0 && z<q);
    assert(set<int>(d.begin(),d.end()).size()==6);
    assert(alpha && beta && gamma && alpha!=beta && F.add(alpha,gamma));
    int delta=F.sub(F.add(alpha,gamma),beta);
    int kap=F.sub(delta,F.mul(F.mul(gamma,beta),F.inv(alpha)));
    for(int z:{F.mul(a,b),F.mul(F.add(a,kap),F.add(b,kap))})
        assert(z && F.square[z]);
    // Enumerate both charts; invert the right chart by a directory.
    vector<int> at(q*q,-1),step(q*q,-1);
    auto chart=[&](int s,int j){
        int x=d[j],y=d[j+1],z=d[j+2];
        int l=F.mul(F.sub(z,y),F.form(x,s));
        int r=F.mul(F.sub(y,x),F.form(z,s));
        assert(F.add(l,r)==F.mul(F.sub(z,x),F.form(y,s)));
        return pair<int,int>{l,r};
    };
    for(int s=0;s<q*q;s++){
        auto [u,v]=chart(s,3);
        assert(at[u+q*v]<0);at[u+q*v]=s;
    }
    for(int s=0;s<q*q;s++){
        auto [u,v]=chart(s,0);
        int l=F.add(c1,F.add(F.mul(alpha,u),F.mul(beta,v)));
        int slope=F.add(delta,F.square[v]?a:b);
        int r=F.add(c2,F.add(F.mul(gamma,u),F.mul(slope,v)));
        step[s]=at[l+q*r];
    }
    return {move(F),d,move(step)};
}

inline vector<int> listed(){
    ifstream in("three-distances-explicit.md");
    string row;
    while(getline(in,row) && row.find("17, 19, 23, 25, 27,")!=0){}
    assert(in && row.back()=='.');
    row.pop_back();
    replace(row.begin(),row.end(),',',' ');
    istringstream parser(row);
    vector<int> result;
    int v;
    while(parser>>v) result.push_back(v);
    assert(parser.eof() && result.size()==67 && is_sorted(result.begin(),result.end()));
    return result;
}

inline map<int,Join> inputs(){
    ifstream input("checks/params.txt");
    map<int,Join> data;
    string row;
    while(getline(input,row)){
        istringstream parse(row);
        int p,e;
        parse>>p>>e;
        assert(parse && 1<=e && e<=5);
        vector<int> red(e);
        for(int& z:red)parse>>z;
        Six d;
        for(int& z:d)parse>>z;
        int al,be,ga,a,b,c1,c2;
        parse>>al>>be>>ga>>a>>b>>c1>>c2;
        assert(parse);
        string extra; assert(!(parse>>extra));
        Join j=construct(p,red,d,al,be,ga,a,b,c1,c2);
        j.check();
        int q=j.f.q;
        assert(!data.count(q));
        data.emplace(q,move(j));
    }
    vector<int> actual;
    for(auto& [q,j]:data) if(q>=17) actual.push_back(q);
    assert(actual==listed() && data.size()==71);
    return data;
}

inline Join fast(){
    // Codes of the proof, T^2 = 2, distinct from the parameter file's order 25.
    ifstream in("checks/p25.txt");
    Six a{0,1,2,3,4,5};
    int x;
    for(int z:a){in>>x; assert(in && x==z);}
    vector<int> images;
    while(in>>x)images.push_back(x);
    assert(in.eof());
    Join result{Field(5,{3,0}),a,move(images)};
    result.check();
    return result;
}
