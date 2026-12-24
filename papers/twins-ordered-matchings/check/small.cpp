// Largest twins and the block method of Lemma 3 in all words with three copies of n <= 5 letters, up to renaming.
#include <cassert>
#include <cstdio>
#include <algorithm>
int w[15], freq[5], n;
long long hist[3][3];
int optimum() {
    if (n<4) return n/2;
    // Every two-letter induced word starts with its smaller label.
    // Encode by all six bits. Test every disjoint pair of such restrictions.
    int last[64]={};
    for(int x=0;x<n;x++) for(int y=x+1;y<n;y++){
        int mask=(1<<x)|(1<<y), code=0;
        for(int i=0;i<3*n;i++) if(mask&(1<<w[i]))
            code=2*code+(w[i]==y);
        // Store the set of all two-letter masks that gave this code.
        for(unsigned p=last[code];p;p&=p-1)
            if(!(mask & __builtin_ctz(p))) return 2;
        last[code] |= 1u<<mask;
    }
    return 1;
}
int greedy(int k){
    int support[5]={}, sig[5]={};
    int j=0;
    for(int a=0;a<k;a++) {
        int size=3*n/k+(a<3*n%k);
        for(int b=0;b<size;b++) {
            int x=w[j++];
            support[x]|=1<<a;
            sig[x]=k*sig[x]+a;
        }
    }
    int used=0, cnt=0, left[5]={}, right[5]={};
    for(int x=0;x<n;x++) for(int y=x+1;y<n;y++)
        if(sig[x]==sig[y] && !(support[x]&used)){
            used |= support[x];
            left[x]=right[y]=++cnt;
        }
    // Compare all symbols after the proposed renaming.
    int a[15], b[15], s=0, t=0;
    for(int i=0;i<j;i++){
        if(left[w[i]]) a[s++]=left[w[i]];
        if(right[w[i]]) b[t++]=right[w[i]];
    }
    assert(s==3*cnt && t==s && std::equal(a,a+s,b));
    return cnt;
}
void generate(int i,int seen) {
    if(i==3*n){
        int opt=optimum(), best=0;
        for(int k=1;k<=n;k++) best=std::max(best,greedy(k));
        assert(best<=opt);
        hist[opt][best]++;
        return;
    }
    for(int a=0;a<std::min(seen+1,n);a++) if(freq[a]<3){
        freq[a]++; w[i]=a;
        generate(i+1,seen+(a==seen));
        freq[a]--;
    }
}
int main(){
    const int expected[]={0,1,10,280,15400,1401400};
    puts("r=3  n  largest  by_blocks  words");
    for(n=1;n<=5;n++) {
        generate(0,0);
        int sum=0;
        for(int i=0;i<3;i++) for(int j=0;j<3;j++){
            if(hist[i][j]) printf("     %d     %d          %d       %lld\n",n,i,j,hist[i][j]);
            sum+=hist[i][j]; hist[i][j]=0;
        }
        assert(sum==expected[n]);
    }
}
