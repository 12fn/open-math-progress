"""Corrupt well-formed strategy data, keeping the syntax parseable."""
from check import files, Invalid, verify

for q,lower,name,raw in files():
    head,tail = raw.split(b'\n',1)
    fields = head.split()
    # At the initial lower-bound node, point 1 cannot answer point 0.
    # At an upper-bound node, the first index beyond the board is illegal.
    fields[2] = b'1' if lower else str(2*(q*q+q+1)).encode()
    for label,corrupt,expect in (
        ('wrong move', b' '.join(fields)+b'\n'+tail, 'illegal reply' if lower else 'illegal indication'),
        ('missing last node', raw.rstrip().rsplit(b'\n',1)[0], 'missing strategy node')):
        try:
            verify(q,lower,corrupt)
        except Invalid as err:
            if str(err)!=expect:
                raise
            print(name,label,'rejected',flush=True)
        else:
            raise RuntimeError(f'{name}: corruption accepted ({label})')
