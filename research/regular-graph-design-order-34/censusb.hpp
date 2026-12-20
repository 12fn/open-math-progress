// Number of unordered sets of 14 linear triples on 14 labelled points,
// each point on three triples. Process the points in order. "fresh"
// labels have never occurred. Within each row, take the old points
// used as partners in increasing order (the partner pair is unordered).
using Mask = unsigned;
using Count = unsigned long long;
constexpr Mask flag(int j) {return 1u<<j;}
Mask met[14];
int remaining[14];
int freshChoices(int n, int singles, int doubles) {
    int a=1;
    for (int i=0;i<singles;i++) a*=n--;
    for (int i=1;i<=doubles;i++) {a*=n*(n-1)/2;n-=2;}
    for (int i=1;i<=doubles;i++) a/=i;
    return a;
}
Count triples(int x,int end,int first,int need,int singles) {
    Count result=0;
    // 'end' at entry to this row is end-singles.
    int old=end-singles;
    if (end+2*need<=14) {
        // Fill remaining pairs with two fresh points each.
        int next=end+2*need;
        for(int y=end;y<next;y++) {
            remaining[y]=2;
        }
        for(int y=end;y<next;y+=2) {met[y]=flag(y+1);met[y+1]=flag(y);}
        int ways=freshChoices(14-old,singles,need);
        if(x==13)result=ways;
        else {
            if(x+1==next){met[next]=0;remaining[next]=3;next++;}
            result=ways*triples(x+1,next,x+2,remaining[x+1],0);
        }
    }
    if (!need)return result;
    for(int a=first;a<old;a++)if(remaining[a]&&!(met[x]&flag(a))){
        remaining[a]--;
        met[x]|=flag(a);
        for(int b=a+1;b<old;b++)
            if(remaining[b]&&!((met[x]|met[a])&flag(b))){
                remaining[b]--;
                met[x]|=flag(b);met[a]|=flag(b);
                result+=triples(x,end,a+1,need-1,singles);
                met[x]^=flag(b);met[a]^=flag(b);
                remaining[b]++;
            }
        if(end<14){
            remaining[end]=2;
            met[end]=0;
            met[a]|=flag(end);
            result+=triples(x,end+1,a+1,need-1,singles+1);
            met[a]^=flag(end);
        }
        met[x]^=flag(a); remaining[a]++;
    }
    return result;
}
