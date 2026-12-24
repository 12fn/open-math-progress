// Sorted positions with total of opposite parity to k, k >= 4.
// odd means k is odd. Also include all paired positions separately.
DFA cases(int q,bool odd){
    switch(q){
    case 0: return constant(true);
    case 1000: return (a<d);
    case 1100:
        if(!odd) return ((a<d)&&(!even(c)||(a+b+3<=d)||(c==d)))||
                        ((d<=a)&&(((a==b)&&((c<=b)||(even(d)&&(b+2<=c))))||
                        ((b<a)&&(a+2<=c)&&!even(c)&&(a<=b+d))));
        return ((a+b<=d) && (((a+b+1==d)&&(c==d)) ||
                (!(a+b+1==d)&&(a+2<=b+c)))) ||
               ((d<a+b) && (((a==b)&&((c<=b)||(even(d)&&(b+2<=c)))) ||
                ((b<a)&&(((a+2<=c)&&((even(c)&&(a<=b+d))||(c==d))) ||
                         ((c<=a+1)&&(a<d))))));
    case 2000:
        return ((a<=c)&&((a==b)||(even(b+(odd?0:1))&&(c<=a+d+1)&&(c<b)&&(a+2<=b)))) ||
               ((c<a)&&(!(a+1==b))&&((c+d<=a)||(b<=a)||even(b+(odd?0:1))));
    case 1110:
        return (a+b+c+4<=d) || ((a==b)&&(c==d)&&
            (((a==k-1)&&(c==0))||((a==k)&&(c==1))));
    case 2100:
        if(!odd) return (b+c+d<a)&&(((a<=k-2)&&(b<d))||
                       ((a==k-1)&&(c+d<=b))||
                       ((a==k)&&(0<d)&&(c+d<b)));
        return (b+c+d<a)&&(((a<=k-2)&&(b<d)) ||
                 ((k-1<=a)&&(c<=b+d+1)&&((a<k)||((0<b)&&(0<d)))));
    case 3000:
        if(!odd) return (a+c+2<=b+d)||(k+a<=b+d)||((c==k)&&(d==0)&&(a<k))||
                       ((a==k-1)&&(b==k)&&(c==1)&&(d==0));
        return (a+c+2<=b+d)||(k+a<=b+d)||((c==k)&&(d==0))||
               ((k-1<=a)&&(a-k+1<=d)&&(b+c+d<=k)&&(b<=c+d+a-k+1))||
               ((a==k-1)&&(b==k)&&(c==1)&&(d==0));
    case 1111:
        return (a+b+c-d<=k-3)||((c==d)&&(a-b+c+d<=k-3));
    case 2110:
        return (a==k-1)&&(b+c+d==0);
    case 2200:
        return ((a-b+c+d<=k-1)&&
                (((a+b-c-d<=k-1)&&
                 (((b<d)&&(a==b))||((d<=b)&&(!(a+d==k-2)||(c<=b)))))||
                ((k<=a+b-c-d)&&(c==d)))) ||
               ((k<=a-b+c+d)&&
                (((a==b)&&((a+b+c-d<=k-3)||((d<=1)&&(d<b)&&(b+d<c))))||
                 ((b<a)&&(a-b+d<=1)&&(a+2<=c))));
    case 3100:
        return ((k==5)&&(a==2)&&(b==2)&&(c==5)&&(d==5))||
               ((b<=a)&&(b<d)&&(a+b+c-d<=k-3))||
               ((b<=1)&&(b<a)&&(c==k)&&(d==a+b+1))||
               ((a==2)&&(b==0)&&(c==k)&&(d==1))||
               ((a==k-1)&&(b==0)&&(c==1)&&(d==1))||
               (constant(odd)&&(a==k)&&(b==0)&&(c==k)&&(d==0))||
               ((a+2<=b)&&(a+2<=d)&&(b+c+d<=k+a-1)&&(odd?(c<=a+b+d+2):(a+c+d+3<=b)));
    case 4000:
        if(!odd) return (a==k)&&(3<=b)&&(c+d==0);
        return ((a+2<=d)&&(((b+c+d<=k+a+1)&&(b<=a+c+d+2))||
                           ((b==c)&&(c==d)&&(d==a+2))))||
               ((a==k)&&(((c+d==0)&&(3<=b))||((b==k)&&(c==1)&&(d==1))));
    case 3110:
        if(!odd) return (a<k)&&(2<=a)&&(b+c+d==0);
        return ((k==5)&&(a==5)&&(b==1)&&(c==1)&&(d==1))||
               ((2<=a)&&(b+c+d==0))||((a==k-1)&&(b==k)&&(c==k)&&(d==0))||
               ((a==k)&&(b+c==0)&&(d==1));
    case 5000:
        if(!odd) return ((c+d==0)&&(((b==0)&&(a<k))||(a==b)||(a+4<=b)))||
                        ((a==2)&&(b==1)&&(c==1)&&(d==0))||
                        ((a==3)&&(b==1)&&(c==1)&&(d==1));
        return ((c+d==0)&&((b==0)||(a==b)||(a+4<=b)||((a==k)&&(b==1))))||
               ((a==2)&&(b==1)&&(c==1)&&(d==0))||
               (((a==3)||(a==k))&&(b==1)&&(c==1)&&(d==1));
    case 3111: case 4110: return a+b+c+d==0;
    case 5100: return (a+b==0)&&(c==1)&&(d==1);
    default: return constant(false);
    }
}
