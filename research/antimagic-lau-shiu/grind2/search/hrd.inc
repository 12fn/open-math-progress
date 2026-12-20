bool divide(){
    V e(3*a);
    for(int c=0;c<a;++c){
        int u=b*T[c*M],v=b*T[c*M+b],x=m*T[c*M+2*b+1]+tw*n*2*(1-2*(c%2));
        int t=(u+v-x)/2;
        e[3*c]=t;e[3*c+1]=u-t;e[3*c+2]=v-t;
    }
    for(auto& g:B){
        vector<V> slots(3*a);
        V avail,ord(3*a);
        iota(ord.begin(),ord.end(),0);
        for(int i:g)if(!fix(i)){
            slots[cls[i]].push_back(i);
            avail.push_back(R[i]);
        }
        sort(avail.begin(),avail.end());shuffle(ord.begin(),ord.end(),rng);
        int k=0;
        for(int j:ord){
            V &z=slots[j];shuffle(z.begin(),z.end(),rng);
            for(int h=0;h<int(z.size())/2;h++){
                R[z[2*h]]=avail[k];R[z[2*h+1]]=avail[avail.size()-1-k];k++;
            }
        }
        for(int j:ord)if(slots[j].size()%2)R[slots[j].back()]=avail[k++];
    }
    for(int i=0;i<q;i++)e[cls[i]]-=R[i];
    int cost=0;
    for(int z:e)cost+=abs(z);
    V at(q);
    auto index=[&](int i){return G[i]*n+(R[i]+n-1)/2;};
    for(int i=0;i<q;i++)at[index(i)]=i;
    for(int step=0;step<500*q&&cost;++step){
        int i=r(q);if(r(3)==0)i=(r(a)*p+r(b));
        int j=B[G[i]][r(n)];
        if(r(2)){
            int v=e[cls[i]];
            if(!v||r(3)==0)v=r(2)?2:-2;
            if(abs(R[i]+v)<n)j=at[index(i)+v/2];
        }
        int u=cls[i],v=cls[j];
        if(fix(i)||fix(j)||u==v)continue;
        int d=R[j]-R[i],dc=abs(e[u]-d)+abs(e[v]+d)-abs(e[u])-abs(e[v]);
        if(dc>0)continue;
        e[u]-=d;e[v]+=d;
        cost+=dc;swap(at[index(i)],at[index(j)]);swap(R[i],R[j]);
    }
    if(cost)cerr<<"x"<<cost;
    return !cost;
}
int local(int c,int limit){
    int start=c*p;
    vector<V> A(L);
    V at(q,-1);
    auto index=[&](int i){return G[i]*n+(R[i]+n-1)/2;};
    for(int i=start;i<start+p;i++)if(!fix(i)){A[G[i]].push_back(i);at[index(i)]=i;}
    int cost=0;for(int j=c*M;j<(c+1)*M;j++)cost+=abs(C[j]);
    int best=cost;double temp=2;
    for(int step=0;step<limit&&cost;++step){
        int i=start+r(p);
        if(r(4))for(int t=0;t<10&&!C[fr[i]]&&!C[to[i]];++t)i=start+r(p);
        if(fix(i))continue;
        V& ar=A[G[i]];
        int j=ar[r(ar.size())];
        if(r(5)){
            int h=(1+r(max(1,int(2*temp))))*2;
            if(r(2))h=r(2)?C[fr[i]]:C[to[i]];
            if(!h)h=2;
            if(r(3)==0)h=-h;
            if(abs(R[i]+h)<n&&at[index(i)+h/2]>=0)j=at[index(i)+h/2];
        }
        if(i==j||(cls[i]!=cls[j]))continue;
        int dc=calc(i,j);
        if(step%100==0){
            double h=step*1./limit;
            temp=h<.3?.9+n*.3*pow(.0003,h/.3):.46+1.25*pow(1.-(step%20000)/20000.,2);
        }
        if(dc>0&&rng()>=4294967296.*exp(-dc/temp))calc(i,j);
        else{
            cost+=dc;swap(at[index(i)],at[index(j)]);
        }
        best=min(best,cost);
    }
    return best;
}
