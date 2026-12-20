R = [[52452,86882,89113,107209,108822,26453,27322,38362,39725,79015],
     [131071,127,3971,29068,46640,63555,72404,77160,115121,116238]]
X = [[1-2*(x>>k&1) for row in R for x in row] for k in range(17)]
if __name__=='__main__':
 for k,x in enumerate(X):
    print(k,' '.join(''.join('+-'[v<0] for v in x[t:t+5]) for t in range(0,20,5)),sum(x[:5]))
    assert sum(x[:10])==sum(x[10:])==sum(x[:5]+x[10:15])==0
    for y in X[:k]: assert sum(a*b for a,b in zip(x,y))==0
