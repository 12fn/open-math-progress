"""Altered copies of the two integer certificates must be rejected."""
from check_two_knots import PD,read,check
from copy import deepcopy

def run(name):
    d = read(name)
    check(name,d)
    # The rejection must come from the intended test, not from a crash.
    for path,delta,reason in [
        (['pd',0,0],1,'diagram'),
        (['mask'],1 if not d['mask'] else -1,'nonorientable state of rank 4'),
        (['faces',0,0,1,0],4,'pairing'),
        (['l'],d['m'],'basis index'),
        (['centers',0,0],10**60,'root inclusion'),
        *([(['height'],-1,'opposite face')] if name=='11n_179' else []),
        (['height'],-200,'corner collision'),
        (['height'],200,'height bounds'),
        (['charts',0,3],1,'Wirtinger relation'),
        (['sign'],-2*d['sign'],'Wirtinger relation')]:
        bad = deepcopy(d)
        t = bad
        for j in path[:-1]:
            t = t[j]
        if isinstance(delta,list):
            t[path[-1]] = delta
        else:
            t[path[-1]] += delta
        try:
            check(name,bad)
        except ValueError as exc:
            print(name,path,'rejected',str(exc))
            if reason not in str(exc):
                raise
        else:
            raise RuntimeError(f"accepted altered data {path}")

if __name__=='__main__':
    for name in PD:
        run(name)
