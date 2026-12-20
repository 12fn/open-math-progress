#include <array>
struct Trip {
    using W=long long;
    using T=array<int,3>;
    using Z=array<W,2>;
    V orig;
    vector<Z> col[66];
    vector<Z> chosen;
    int branches;
    bool dfs(W x,W y){
        if(!x)return true;
        if(++branches>2000)return false;
        int best=INT32_MAX,w=-1;
        for(int i=0;i<66;i++){
            if(!(((i<33?x:y)>>(i%33))&1))continue;
            int options=0;
            for(auto z:col[i])if((z[0]&x)==z[0]&&(z[1]&y)==z[1]){
                if(++options>=best)break;
            }
            if(options<best){best=options;w=i;}
            if(!options)return false;
        }
        for(auto z:col[w])if((z[0]&x)==z[0]&&(z[1]&y)==z[1]){
            chosen.push_back(z);
            if(dfs(x^z[0],y^z[1]))return true;
            chosen.pop_back();
        }
        return false;
    }
    bool run(V& w,int c){
        orig=w;
        int X=c<f?H:L;
        vector<vector<W>> lb(3*q+1);
        for(int h=0;h<2;++h)for(int i=0;i<33;i++)for(int j=i+1;j<33;j++)for(int k=j+1;k<33;k++){
            int b0=3+h*33;
            int u=w[b0+i]+w[b0+j]+w[b0+k];
            W z=(1LL<<i)|(1LL<<j)|(1LL<<k);
            if(!h)lb[u].push_back(z);
            else if(u<X&&X-u<=3*q)for(W v:lb[X-u]){
                Z pair={v,z};
                for(int side=0;side<2;side++)for(W p=pair[side];p;p&=p-1)
                    col[33*side+__builtin_ctzll(p)].push_back(pair);
            }
        }
        for(auto& g:col)shuffle(g.begin(),g.end(),gen);
        branches=0;
        if(!dfs((1LL<<33)-1,(1LL<<33)-1))return false;
        for(int h=0;h<2;h++){
            int req=h?C:H+L-X;
            T z[11][6];
            for(int j=0;j<11;j++){
                W p=chosen[j][h];
                T pre;
                for(int i=0;i<3;++i){
                    pre[i]=orig[3+33*h+__builtin_ctzll(p)];p&=p-1;
                }
                sort(pre.begin(),pre.end());
                for(int t=0;t<6;t++){z[j][t]=pre;next_permutation(pre.begin(),pre.end());}
            }
            using P=pair<long long,int>;
            vector<P> before;
            auto key=[&](int start,int end,int mask,bool reverse){
                int x=0,y=0;
                for(int j=start;j<end;j++){
                    auto vv=z[j][mask%6];mask/=6;
                    x+=vv[0];y+=vv[1];
                }
                if(reverse){x=req-orig[0]-x;y=req-orig[1]-y;}
                return x*(100LL*q)+y;
            };
            for(int k=0;k<7776;k++)before.push_back({key(0,5,k,false),k});
            sort(before.begin(),before.end());
            int mask=-1;
            for(int k=0;k<46656;k++){
                auto v=key(5,11,k,true);
                auto it=lower_bound(before.begin(),before.end(),P(v,0));
                if(it!=before.end()&&it->first==v){
                    mask=it->second+k*7776;
                    break;
                }
            }
            if(mask==-1)return false;
            for(int j=0;j<11;j++){
                for(int i=0;i<3;i++)w[3+33*h+11*i+j]=z[j][mask%6][i];mask/=6;
            }
        }
        return true;
    }
};
