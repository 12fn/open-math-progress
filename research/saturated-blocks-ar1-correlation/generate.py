"""Find integer witnesses by iterating on the central block only."""
import json

def find(k, p):
    c = (k - 1) // 2
    a = [p**i * 100**(k-1-i) for i in range(k)]
    G = [[a[0] - a[abs(i-c)] - a[abs(j-c)] + a[abs(i-j)]
          for j in range(k)] for i in range(k)]
    x = [int(i != c) for i in range(k)]
    for _ in range(5000):
        y = [sum(t*v for t,v in zip(row,x)) for row in G]
        scale = max(y)
        y = [(u*10**54 + scale//2)//scale for u in y]
        if max(abs(u-v) for u,v in zip(x,y)) <= 2:
            break
        x = y
    else:
        raise ArithmeticError((k,p))
    z = y[:]
    z[c] = -sum(y)
    trials = []
    for s in range(c):
        w = z[:]
        for i in range((s+c+1)//2):
            j = s+c-i
            w[i],w[j] = sorted([z[i],z[j]])
        trials.append(w)
    return [k,p,z,trials]

if __name__ == '__main__':
    with open('grid.jsonl','w') as out:
        for k in (5,6,9,12,20,31):
            for p in range(1,100):
                print(json.dumps(find(k,p), separators=(',',':')), file=out)
