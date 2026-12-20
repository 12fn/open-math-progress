bool adjust(V &w, int c, int steps){
    int l=2*b*m; V e(2*b+m),p(q+1,-1);
    int X=c<f?H:L;
    fill(e.begin()+2*b,e.end(),-X);
    for(int i=0;i<2*b;++i)e[i]=w[i%b]-(i<b?H+L-X:C);
    int *A=&w[b];
    for(int i=0;i<l;++i){e[i/m]+=A[i];e[2*b+i%m]+=A[i];}
    int cost=0;
    for(int x:e)cost+=abs(x);
    V mask(40*q+1),when(40*q+1,-1);
    for(int k=0;k<steps&&cost;++k){
        int row=r(2);
        int len=row?m:2*b;
        int cnt=row?2*b:m;
        int stride=row?1:m;
        int ds=row?m:1;
        int offset=row?0:2*b;
        int x=r(cnt);
        if(r(5))for(int h=0;h<40&&!e[x+offset];++h)x=r(cnt);
        int y=r(cnt-1);y+=y>=x;
        int &u=e[x+offset],&v=e[y+offset];
        int *B=A+x*ds,*D=A+y*ds;
        int ns=min(len,18);
        int ids[128],d[20];
        for(int i=0;i<len;++i)ids[i]=i*stride;
        for(int i=0;i<ns;++i){
            swap(ids[i],ids[i+r(len-i)]);
            d[i]=D[ids[i]]-B[ids[i]];
        }
        int h=ns/2,base=20*q;int sums[512]={};
        when[base]=k;mask[base]=0;
        for(int t=1;t<(1<<h);++t){
            int s=sums[t]=sums[t&(t-1)]+d[__builtin_ctz(t)];
            when[base+s]=k;mask[base+s]=t;
        }
        int selected=-1,score=1000000;
        for(int t=0;t<(1<<(ns-h));++t){
            int s=sums[t]=t?sums[t&(t-1)]+d[h+__builtin_ctz(t)]:0;
            int low=min(-u,v),hi=max(-u,v);
            int center=r(2)?low:hi;
            for(int j=-3;j<=3;++j){
                int d=center+j,z=base+d-s;
                if(z<0||z>40*q||when[z]!=k)continue;
                int cand=(t<<h)|mask[z];
                if(!cand)continue;
                int dc=abs(u+d)+abs(v-d)-abs(u)-abs(v);
                int sc=dc*1000+r(1000);
                if(sc<score){score=sc;selected=cand;}
            }
        }
        double T=(k%500>440?.1:0.4);
        if(selected<0||(score>=1000&&U()>exp(-floor(score/1000.)/T)))continue;
        int z=0;
        for(int i=0;i<ns;++i)if((selected>>i)&1){
            z+=d[i];swap(B[ids[i]],D[ids[i]]);
        }
        cost+=abs(u+z)+abs(v-z)-abs(u)-abs(v);
        u+=z;v-=z;
    }
    return cost==0;
}
