// Sections 3-5. Count exact histories by moving one coordinate at a
// time. Bound the rest on the bin grid, evaluating four test points
// per rectangle and computing the parity transitions independently.
#include <bits/stdc++.h>
using namespace std;
using Z=__int128;
using I=long long;
using V=array<int,3>;
constexpr int B=120,D=13;
map<pair<int,int>,int> endpoints[D+1];
I counts[1<<17];
void enumerate(int x,int w,int d){
    if(d<=D)endpoints[d][{x,w}]++;
    if(2*w-x>(2<<d)&&x%2)counts[2*w-x]+=2;
    if(d==15)return;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
        V v{0,x,w};v[i]+=v[i]-v[j];sort(v.begin(),v.end());
        if(v[2]-v[0]>(2<<d)&&((v[1]-v[0])%2||(v[2]-v[0])%2))
            enumerate(v[1]-v[0],v[2]-v[0],d+1);
    }
}
// Rank of updated entry is fixed on each allowed branch.
// For an inverse move the indicated endpoint is averaged, then all
// three coordinates are doubled. Both possible orders are tested.
struct Rule{int i,j,to;
    pair<int,int> apply(int x,int w,bool inverse)const{
        V v{0,x,w};
        int n=inverse?v[i]+v[j]:2*v[i]-v[j];
        if(inverse)for(auto& a:v)a*=2;
        V out;
        out[to]=n;
        for(int r=0,s=0;r<3;r++)if(r!=i){if(s==to)s++;out[s++]=v[r];}
        return {out[1]-out[0],out[2]-out[0]};
    }
};
Rule fwd[]={{0,1,0},{0,2,0},{2,0,2},{2,1,2},{1,2,0},{1,0,2}};
Rule rev[]={{0,1,0},{2,1,2},{0,2,1},{2,0,2},{0,2,0},{2,0,1}};
struct Cell{
    int x,w;
    array<vector<int>,6> after,before;
    I n[4]={};
    int mult=0;
};
vector<Cell> cells;
int ix[121][121],par[6][4],mx[14][121];
I histogram[14][121];
int parity(int x,int w){return (x&1)+2*(w&1);}
void init(){
    for(int w=60;w<=120;w++)for(int x=0;x<=w;x++){
        ix[w][x]=cells.size();
        Cell c{};c.x=x;c.w=w;cells.push_back(c);
    }
    for(int d=0;d<=13;d++)for(auto [y,n]:endpoints[d]){
        auto [x,w]=y;
        int b=x*120/(2<<d),j=w*120/(2<<d);
        histogram[d][j]+=n;
        mx[d][j]=max(mx[d][j],n);
        if(d==13){
            Cell& c=cells[ix[j][b]];
            c.n[parity(x,w)]+=n;
            c.mult=max(c.mult,n);
        }
    }
    for(int h=0;h<6;h++){
        for(int p=1;p<4;p++){
            auto [x,w]=fwd[h].apply(p&1,p>>1,false);
            par[h][p]=parity(x,w);
        }
        for(auto& c:cells)for(bool inv:{false,true}){
            int bmin=10000,bmax=-10000,jmin=bmin,jmax=bmax;
            for(int r:{0,7})for(int s:{0,7}){
                auto [x,w]=(inv?rev[h]:fwd[h]).apply(8*c.x+r,8*c.w+s,inv);
                x>>=inv?3:4;w>>=inv?3:4;
                bmin=min(bmin,x);bmax=max(bmax,x);
                jmin=min(jmin,w);jmax=max(jmax,w);
            }
            for(int j=max(jmin,inv?c.w:60);j<=min(jmax,inv?120:c.w);j++)
              for(int i=max(bmin,0);i<=min(bmax,j);i++)
                (inv?c.before:c.after)[h].push_back(ix[j][i]);
        }
    }
}
Z sums[3][46],peaks[3][46];
void tables(int mode){
    int width=mode==1?100:60;
    int n=cells.size();
    vector<array<Z,4>> forward(n);
    vector<Z> back(n);
    for(int i=0;i<n;i++){
        for(int p=1;p<=3;p++)forward[i][p]=cells[i].w>=width;
        back[i]=mode==2?1:cells[i].mult;
    }
    for(int d=0;d<13;d++)for(int j=width;j<=120;j++)
        peaks[mode][d]=max(peaks[mode][d],Z(mx[d][j]));
    int start=mode==2?0:13,end=mode==2?30:45;
    for(int d=start;d<=end;d++){
        Z sum=0,peak=0;
        for(int i=0;i<n;i++){
            auto& c=cells[i];
            if(c.w>=width)peak=max(peak,back[i]);
            for(int p=1;p<=3;p++)
                if(mode==2)sum=max(sum,forward[i][p]);
                else sum+=forward[i][p]*c.n[p];
        }
        sums[mode][d]=sum;peaks[mode][d]=peak;
        if(d==end)break;
        vector<array<Z,4>> next(n);
        vector<Z> prior(n);
        for(int i=0;i<n;i++){
            auto& c=cells[i];
            Z best[6]={};
            for(int h=0;h<6;h++){
                for(int j:c.before[h])best[h]=max(best[h],back[j]);
                for(int p=1;p<=3;p++){
                    Z m=0;
                    for(int j:c.after[h])m=max(m,forward[j][par[h][p]]);
                    next[i][p]+=m;
                }
            }
            prior[i]=max({best[0],best[1],best[2]+best[3],best[4]+best[5]});
        }
        back.swap(prior);forward.swap(next);
    }
}
string dec(Z x){
    if(x<10)return string(1,char(48+x));
    return dec(x/10)+char(48+x%10);
}
int main(){
    enumerate(1,2,0);init();
    for(int m=0;m<3;m++)tables(m);
    ostringstream out;
    I slack=LLONG_MAX;
    for(int t=3;t<=89;t++){
        I L=3+2*((t+3)/4);
        if(t<=16){
            I worst=0;
            for(int p=(1<<t)+1;p<(2<<t);p+=2){
                I n=counts[p]*(3*p>(5<<t)?L:1);
                assert(n<p-1);slack=min(slack,p-1-n);worst=max(worst,n);
            }
            out<<"exact "<<t<<" "<<worst<<"\n";
        }else{
            int h=(t+1)/2,g=t-h-1;
            out<<"split "<<t;
            for(int mode=0;mode<=1;mode++){
                Z z=0;
                if(h<=D)for(int j=60;j<=120;j++){
                    int best=0;
                    for(int w=60;w<=120;w++)
                        if((j+1)*(w+1)>(mode?12000:7200))best=max(best,mx[g][w]);
                    z+=histogram[h][j]*best;
                }else z=sums[mode][h]*peaks[mode][g];
                z*=(mode?L:1)*(t%2?2:4);
                assert(2*z<Z(2+mode)<<t);
                out<<" "<<dec(z);
            }
            out<<"\n";
        }
    }
    Z f=sums[2][30],b=peaks[2][30];
    assert(3*f*b<(Z(1)<<60));
    out<<"block "<<dec(f)<<" "<<dec(b)<<"\n";
    ifstream file("../divisor.txt");
    string got((istreambuf_iterator<char>(file)),{});
    assert(out.str()==got);
    cout<<"88 rows identical, min direct slack "<<slack<<", block "<<dec(f)<<" "<<dec(b)
        <<", block slack "<<dec((Z(1)<<60)-3*f*b)<<"\n";
}
