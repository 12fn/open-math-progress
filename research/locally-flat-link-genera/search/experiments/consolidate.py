import json
C=json.load(open('certificates.json'))
movies={n:c.pop('movie') for n,c in C.items() if 'movie' in c}
for f in ['rest5.json','plus.json']:
    X=json.load(open(f));assert movies.keys().isdisjoint(X)
    movies.update(X)
assert C.keys()==movies.keys()
for name,data in [('movies',{n:movies[n]for n in C}),('certificates',C)]:
    json.dump(data,open(name+'.json','w'),separators=(',',':'))
