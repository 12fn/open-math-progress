bool subset_rows(V &w, int c){
 int l=2*b*m;V e(2*b+m);
 int X=c<f?H:L;
 fill(e.begin()+2*b,e.end(),-X);
 for(int i=0;i<2*b;++i)e[i]=w[i%b]-(i<b?H+L-X:C);
 int *A=&w[b];
 for(int i=0;i<l;++i){e[i/m]+=A[i];e[2*b+i%m]+=A[i];}
 int base=13*q;
 static V mask;
 if(mask.size()<2*base+1)mask.assign(2*base+1,-1);
 for(int cls=0;cls<3;cls++){
    int row=cls<2,len=row?m:2*b,cnt=row?b:m;
    int stride=row?1:m,ds=row?m:1, offset=b*cls;
    for(int attempt=0;attempt<2000;++attempt){
        V hi,lo;
        for(int i=0;i<cnt;i++){
            if(e[i+offset]>0)hi.push_back(i);
            if(e[i+offset]<0)lo.push_back(i);
        }
        if(hi.empty()&&lo.empty())break;
        if(hi.empty()||lo.empty())return false;
        int x=hi[r(hi.size())],y=lo[r(lo.size())];
        int &u=e[x+offset],&v=e[y+offset];
        int *B=A+(row?offset:0)*ds+x*ds,*D=A+(row?offset:0)*ds+y*ds;
        int ns=min(len,24);
        int ids[128],d[24];
        for(int i=0;i<len;++i)ids[i]=i*stride;
        for(int i=0;i<ns;++i){
            swap(ids[i],ids[i+r(len-i)]);
            d[i]=D[ids[i]]-B[ids[i]];
        }
        int h=ns/2,sums[4096]={},sums2[4096]={};
        mask[base]=0;
        for(int t=1;t<(1<<h);++t){
            int s=sums[t]=sums[t&(t-1)]+d[__builtin_ctz(t)];
            mask[base+s]=t;
        }
        int selected=-1;
        for(int t=0;t<(1<<(ns-h));++t){
            int s=sums2[t]=t?sums2[t&(t-1)]+d[h+__builtin_ctz(t)]:0;
            for(int z:{base-u-s,base+v-s}){
                if(z<0||z>2*base||mask[z]<0)continue;
                selected=(t<<h)|mask[z];break;
            }
            if(selected>=0)break;
        }
        for(int t=0;t<(1<<h);t++)mask[base+sums[t]]=-1;
        if(selected<0)continue;
        int z=0;
        for(int i=0;i<ns;++i)if((selected>>i)&1){
            z+=d[i];swap(B[ids[i]],D[ids[i]]);
        }
        u+=z;v-=z;
    }
 }
 for(int v:e)if(v)return false;
 return true;
}
