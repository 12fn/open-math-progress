from check import check, readcert
from auxiliary import strong, join, load, align, ordinary, FIELD, RING, slopes

def reject(f,*args):
    try:
        f(*args)
    except ValueError:
        return
    raise RuntimeError(f"damaged input accepted by {f.__name__}")

for n,row in readcert("rows.txt",17,33):
    check(n,row)
    row[1]=row[0]
    reject(check,n,row)
s,p,r = load()
strong(s)
join(9,p)
join(27,r)
align(s,ordinary())
o=ordinary()
o[675]=o[676]
reject(align,s,o)
slopes(FIELD,RING)
reject(slopes,FIELD,[1]+RING[1:])
s[2]=s[1]
reject(strong,s)
p[1],p[2]=p[2],p[1]
reject(join,9,p)
r[0],r[3]=r[3],r[0]
reject(join,27,r)
print("Rejected every mutation")
