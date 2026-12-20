import sys,json
def pick():
 data={}
 for file in sys.argv[1:]:
    for l in open(file):
        b,m,A,L,f,x,d,t,lo,hi,e,*z=map(int,l.split())
        data[b,m,A,e]=[b,m,A,L,e,z[:len(z)//2],z[len(z)//2:]]
 for key,arr in sorted(data.items()): print(json.dumps(arr,separators=(',',':')))
pick()
