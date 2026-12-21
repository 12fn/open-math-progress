#!/usr/bin/env python3
"""Reject structurally readable false certificates, testing distinct failure modes."""
from copy import deepcopy
from check import load,verify,require
def test(i,j):
    obj=load(i,j)
    verify(obj,i,j)
    def reject(message,bad):
        try:
            verify(bad,i,j)
        except ValueError as exc:
            require(str(exc)==message, 'unexpected failure '+repr(exc))
        else:
            raise RuntimeError(f'accepted {message} mutation')
    bad=deepcopy(obj)
    bad['diameter']+=1
    reject('wrong diameter',bad)
    bad=deepcopy(obj)
    bad['rows'].pop()
    reject('incomplete source orbits',bad)
    bad=deepcopy(obj)
    s,code=bad['rows'][0]
    a=bytearray.fromhex(code)
    a[-1]=0
    bad['rows'][0]=[s,a.hex()]
    reject('distance equation',bad)
    bad=deepcopy(obj)
    bad['rows'][0][0]=s+1
    reject('size or root',bad)
    bad=deepcopy(obj)
    bad['ij']=[i,j+1]
    reject('indices',bad)
    print((i,j),'rejected changes to diameter, orbit coverage, distance, source and indices')

if __name__=='__main__':
    for i,j in [(1,2),(2,4),(2,6),(3,6),(5,11)]:
        test(i,j)
