"""Negative tests on in-memory copies. Fail if any corruption escapes."""
from audit import orbit,frame,read
from check import check,ROWS
from pathlib import Path

def reject(message,fn,*args):
    try:
        fn(*args)
    except ValueError as err:
        if message in str(err): return
        raise
    raise RuntimeError('corruption accepted: '+message)

def main():
    count=0
    for v in ROWS:
        for s in range(v,2*v,2):
            path=Path(f'certs/double{v}-{s}.txt')
            lines=path.read_text().splitlines()
            lines[1]=lines[0]
            reject('repeated coordinate pair',check,v,s,lines)
            b=read(Path(f'bases/{v}-{s}'))
            b[2]=b[1]
            reject('pair collision',orbit,v,s,b)
            count+=1
    for n in range(5,11):
        for a in range(n+1):
            q=read(Path(f'frames/{n}-{a}'))
            q[1]=q[0]
            reject('frame collision',frame,n,a,q)
    for p in Path("bases").iterdir():
        v,s=map(int,p.name.split("-"))
        b=read(p)
        reject("orbit count",orbit,v,s,b[:-1])
    reject("size",check,5,7,Path("five-seven.txt").read_text().splitlines()[:-1])
    for root in ['certs']:
        for v in (23,27):
            for s in range(v,2*v,2):
                L=Path(f'{root}/double{v}-{s}.txt').read_text().splitlines()
                reject('size',check,v,s,L[:-1])
                reject('weight',check,v,s,['0 0 0 1']+L[1:])
                reject('bounds',check,v,s,[f'0 1 0 {s}']+L[1:])
                # Two distinct words sharing just a cross pair
                reject('repeated coordinate pair',check,v,s,['0 1 0 1','2 0 2 0']+L[2:])
                reject('repeated coordinate pair',check,v,s,['0 1 0 1','1 0 2 3']+L[2:])
                reject('repeated coordinate pair',check,v,s,['0 1 0 1','2 3 1 0']+L[2:])
    print('Rejected duplicates for',count,'full codes and their bases, 51 frames, and all extra mutations')
if __name__=='__main__':
    main()
