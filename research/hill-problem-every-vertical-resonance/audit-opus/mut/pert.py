import sys
f,row,col,shift=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
L=open(f).read().split('\n');w=L[row].split();w[5+2*col]=str(int(w[5+2*col])+(1<<shift));L[row]=' '.join(w);open(f,'w').write('\n'.join(L))
