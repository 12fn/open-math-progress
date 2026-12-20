#include <array>
struct Exact {
    V sum[6], w;
    int X, branch=0;
    int block[6][4], rs[6], at[6],answer[6][4];
    bool col(int c,int i,int left) {
        if(c==3) {
            for(int j=0;j<6;j++)answer[j][c]=block[j][3];return true;
        }
        if(i==6)return left==0 && col(c+1,0,X);
        if(++branch>1000000)return false;
        for(int j=c;j<(i?4:c+1);j++){
            swap(block[i][c],block[i][j]);answer[i][c]=block[i][c];
            if(col(c,i+1,left-block[i][c]))return true;
            swap(block[i][c],block[i][j]);
        }
        return false;
    }
    bool row(int i,int avail){
        if(i==6){
            branch=0;
            return col(0,0,X);
        }
        int r=at[i],left=0;
        for(int z:sum[r])if((z&avail)==z){
            int y=z;
            for(int j=0;j<4;++j){
                block[r][j]=w[3+__builtin_ctz(y)];y&=y-1;
            }
            if(row(i+1,avail^z))return true;
        }
        return false;
    }
    bool run(V& Z,int c){
        w=Z;X=(c<f?H:L);
        for(int i=0;i<6;i++){
            rs[i]=(i<3?H+L-X:C)-w[i%3];
            at[i]=i;
        }
        for(int x=15;x<(1<<24);){
            int s=0;
            for(int y=x;y;y&=y-1)s+=w[3+__builtin_ctz(y)];
            for(int i=0;i<6;i++)if(s==rs[i])sum[i].push_back(x);
            int h=x&-x,l=x+h;
            x=l+(((x^l)/h)>>2);
        }
        sort(at,at+6,[&](int i,int j){return sum[i].size()<sum[j].size();});
        if(!row(0,(1<<24)-1))return false;
        for(int i=0;i<6;i++)for(int j=0;j<4;j++)Z[3+i*4+j]=answer[i][j];
        return true;
    }
};
