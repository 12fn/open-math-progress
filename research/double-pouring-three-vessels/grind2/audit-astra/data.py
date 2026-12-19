"""Decode the certificates as data and assign each exceptional formula its band."""
from pathlib import Path
from phases import cases4,cases8
def records():
    for name,mode,cases,div in [('chains',0,None,0),('affine',4,cases4,16),('five',5,cases8,64),('edge',0,None,0)]:
        for line in Path('../'+name+'.txt').read_text().splitlines():
            *key,a,p,d=map(int,line.split())
            case=None
            if cases:
                case,=key
                A,B,u=cases[case]
                # Integer immediately below limiting slope (from the correct side).
                L=(10000*A*2**35+10000*div*B)//(div*2**35)
                assert abs(B)*10000*div<2**(30 if mode==4 else 35)
                R=L+1
            elif name=='edge':
                assert not key
                L,R=55999,56000
            else:
                L,R=key
            if not p:assert d==0 and 3<=a<=255 and a%2
            yield name,case,(mode,L,R,a,p,d)
if __name__=='__main__':
    for _,_,row in records():
        if row[4]:print(*row)
