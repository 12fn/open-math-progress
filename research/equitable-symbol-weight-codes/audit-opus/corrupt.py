"""Referee's own corruptions, run on a scratch copy. argv[1] = copy with check.py, cert/."""
import sys; sys.path.insert(0,sys.argv[1]); from check import read,verify
R=sys.argv[1]+'/cert/'
def t(name,k,q,w):
    try: verify(k,q,w); print('ACCEPTED',name)
    except ValueError as e: print('rejected',name,'->',e)
w=read(R+'P12.txt'); 
for r in w: r[20]=r[0]                              # duplicate a column
t('P12 duplicate column','P',12,w)
w=read(R+'P13.txt'); a=[r[:] for r in w]
c=[r[5] for r in w]; three=[x for x in set(c) if c.count(x)==3][0]; two=(three+1)%13
i=c.index(three); w[i][5]=two; t('P13 move the point of a triple to another cell (sizes stay 2..2,3)','P',13,w)
w=read(R+'D20.txt'); 
for r in w: r[7]=(r[7]+1)%20                         # cyclic relabelling of one column: distances intact, row counts not
t('D20 relabel one column (all pair counts intact)','D',20,w)
w=read(R+'D61.txt')                                  # swap whole blocks between rows in one column
for r in w: r[100]={3:4,4:3}.get(r[100],r[100])
t('D61 swap two cells of one column','D',61,w)
w=read(R+'D27.txt') if False else read(R+'C27.txt'); t('C27 passed off as simple','D',27,w)
