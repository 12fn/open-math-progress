int trial;
vector<vector<pair<int,int>>> adj;
V mark;
bool rec(int cc,int steps,int cost){
    if(cost==0)return 1;
    if(steps<=0||steps*8<cost||--trial<0)return 0;
    int pick=-1,smallest=99999;
    for(int i=cc*M;i<(cc+1)*M;i++)if(err[i]){
        int ct=adj[2*(i%M)+(err[i]>0)].size();
        if(ct<smallest){smallest=ct;pick=i;}
    }
    for(auto [i,j]:adj[2*(pick%M)+(err[pick]>0)]){
        if(mark[i]||mark[j])continue;
        int d=diff(i,j);
        if(cost+d<=12){
            mark[i]=mark[j]=1;
            if(rec(cc,steps-1,cost+d))return 1;
            mark[i]=mark[j]=0;
        }
        diff(i,j);
        if(trial<0)break;
    }
    return 0;
}
int local(int cc,int limit){
    int l=cc*p,h=(cc+1)*p;
    vector<V> B(b);
    V at(q,-1);
    auto idx=[&](int i){return (val[i]+n-1)/2+which[i]*n;};
    for(int i=l;i<h;++i)if(partner[i]<0){
        B[which[i]].push_back(i);
        at[idx(i)]=i;
    }
    int cost=0,tot=0;
    for(int j=cc*M;j<(cc+1)*M;j++){cost+=abs(err[j]);tot+=err[j];}
    if (tot)abort();
    auto repair=[&](int cost){
        adj=vector<vector<pair<int,int>>>(2*M);
        mark=V(q);
        for(int i=l;i<h;i++)if(partner[i]<0&&val[i]+2<n){
            int j=at[idx(i)+1];if(j<0)continue;
            for(int v:{from1[i],to1[i]})if(v!=from1[j]&&v!=to1[j])adj[2*(v%M)+1].push_back({i,j});
            for(int v:{from1[j],to1[j]})if(v!=from1[i]&&v!=to1[i])adj[2*(v%M)].push_back({i,j});
        }
        trial=3000;
        return rec(cc,8,cost);
    };
    int best=cost;double starttemp=cost<10&&r(6)?1.7:n*.22;
    double temp=10;
    for(int k=0;k<limit&&cost;++k){
        int i=l+r(p);
        if(r(4))for(int j=0;j<10&&!err[from1[i]]&&!err[to1[i]];j++)i=l+r(p);
        if(partner[i]>=0)continue;
        V& L=B[which[i]];
        int j=L[r(L.size())];
        if(r(4)){
            int step=(1+r(max(1,int(2*temp))))*2;
            if(r(2))step=r(2)?err[from1[i]]:err[to1[i]];
            if(!step)step=2;
            if(r(3)==0)step=-step;
            if(r(8)==0)step=2*(1+r(6))*(r(2)?1:-1);
            if(abs(val[i]+step)<n&&at[idx(i)+step/2]>=0)j=at[idx(i)+step/2];
        }
        if(j==i)continue;
        int dc=diff(i,j);
        if(k%100==0){
            double t=k*1./limit;
            temp=t<.72?.6+starttemp*pow(.00018,t/.72):.495+1.02*pow(1.-(k%70000)/70000.,2);
        }
        if(dc>0&&gen()>=4294967296.*exp(-dc/temp))diff(i,j);
        else{
            cost+=dc;
            swap(at[idx(i)],at[idx(j)]);
        }
        if(cost<best)best=cost;
        if(cost>0&&cost<=8&&dc<0&&r(cost==4?4:120)==0&&repair(cost))return 0;
    }

    return best;
}
bool partition(){
    int K=0;
    V ids(a);iota(ids.begin(),ids.end(),0);shuffle(ids.begin(),ids.end(),gen);
    for(auto& B:blocks){
        V low(n/2);iota(low.begin(),low.end(),0);
        vector<int>Z,cols;
        if(tw){
            int t=n/4; vector<int> mid(low.begin()+t-2*a,low.begin()+t+2*a);
            shuffle(mid.begin(),mid.end(),gen);
            low.clear();for(int j=0;j<t-2*a;j++)low.push_back(j);
            for(int j=t+2*a;j<n/2;j++)low.push_back(j);
            low.insert(low.end(),mid.begin(),mid.end());
            for(int i:B)if((i/p)%2==0&&i%p<3*b&&i%b<2){
                int j=i+p;
                int x=low.back();low.pop_back();
                partner[i]=j;partner[j]=i;
                int up=i%p>=b;
                val[i]=2*x+1-n+n*up;
                val[j]=val[i]+(up?-n:n);
            }
        }
        sort(low.begin(),low.end());
        for(int i:low)Z.push_back(2*i+1-n);
        for(int i:low)Z.push_back(2*i+1);
        // two intervals at varying distances from the centre
        vector<V> arr(a);
        int per=Z.size()/a;
        int cut=min(5,per/2);
        cols=V(a);iota(cols.begin(),cols.end(),0);
        shuffle(cols.begin(),cols.end(),gen);
        K++;
        int start=0;
        for(int i=0;i<a;++i){
            V& w=arr[cols[i]];
            for(int e=0;e<per/2-cut;++e){
                w.push_back(Z[start]);w.push_back(Z[Z.size()-1-start]);start++;
            }
        }
        shuffle(cols.begin(),cols.end(),gen);
        for(int i=0;i<a;++i){
            V& w=arr[cols[i]];
            for(int e=0;e<cut;++e){
                w.push_back(Z[start]);w.push_back(Z[Z.size()-1-start]);start++;
            }
        }
        if(per%2)for(int i=0;i<a;i++)arr[i].push_back(Z[start++]);
        for(int i=0;i<a;i++)shuffle(arr[i].begin(),arr[i].end(),gen);
        for(int i:B)if(partner[i]<0){
            val[i]=arr[i/p].back();arr[i/p].pop_back();
        }
    }
    V e(a);
    for(int i=0;i<M*a;++i)e[i/M]+=target[i];
    for(int& t:e)t/=2;
    for(int i=0;i<q;++i)e[i/p]-=val[i];
    long long cost=0;for(int x:e)cost+=abs(x);
    V ats(q);
    auto ind=[&](int i){return which[i]*n+(val[i]+n-1)/2;};
    for(int j=0;j<q;++j)ats[ind(j)]=j;
    for(int step=0;step<q*300&&cost;++step){
        int i=r(q);auto& B=blocks[which[i]];int j=B[r(n)];
        if(r(4)){
            int d=e[i/p];
            if(!d||r(2))d=r(2)?2:-2;
            if(abs(val[i]+d)<n)j=ats[ind(i)+d/2];
        }
        int u=i/p,v=j/p;
        if(u==v||partner[i]>=0||partner[j]>=0)continue;
        int d=val[j]-val[i];
        int dc=abs(e[u]-d)+abs(e[v]+d)-abs(e[u])-abs(e[v]);
        if(dc>0)continue;
        cost+=dc;
        e[u]-=d;e[v]+=d;
        swap(ats[ind(i)],ats[ind(j)]);swap(val[i],val[j]);
    }
    return !cost;
}
