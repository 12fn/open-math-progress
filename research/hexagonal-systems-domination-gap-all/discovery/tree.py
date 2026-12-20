"""Find all reachable pairs of normalized vectors by closure under gluing."""
from itertools import product
from functools import cache

states = 'uu uc cu cc xc cx xx'.split()
exits = {'A':[1], 'S':[2], 'R':[3], 'F':[1,3], 'E':[]}


def steps(ind, z):
    out = exits[z]
    deferred = {j for k in out for j in (k,k+1)}
    for s,port in enumerate(states[:7-ind]):
        for bits in product([0,1], repeat=4):
            take = [port[0]=='x', *bits, port[1]=='x']
            if ind and any(take[j] and take[j-1] for j in range(6)):
                continue
            covered = [take[j-1] or take[(j+1)%6] for j in range(6)]
            covered[0] |= port[0]=='c'
            covered[5] |= port[1]=='c'
            row = ['x' if x else 'c' if c else 'u' for x,c in zip(take,covered)]
            if any(c=='u' and j not in deferred for j,c in enumerate(row)):
                continue
            send = tuple(states.index(''.join(row[j:j+2])) for j in out)
            yield s, send, sum(bits)


opts = {(i,z):list(steps(i,z)) for i in range(2) for z in exits}


@cache
def apply(i,z,*children):
    row = [float('inf')]*(7-i)
    for s,ports,cost in opts[i,z]:
        row[s] = min(row[s],cost+sum(v[j] for v,j in zip(children,ports)))
    assert all(type(x)==int for x in row)
    charge = min(row[3:6])
    return tuple(x-charge for x in row),charge


def transition(z,*children):
    return tuple(apply(i,z,*(x[i] for x in children))[0] for i in range(2))


leaf = transition('E')


def closure():
    todo = [leaf]
    seen = {leaf}
    for j,p in enumerate(todo):
        # Both orders of every pair are processed when the later state is reached.
        successors = [transition(z,p) for z in 'ASR']
        successors.extend(transition('F',p,q) for q in todo[:j+1])
        successors.extend(transition('F',q,p) for q in todo[:j])
        for q in successors:
            if q not in seen:
                seen.add(q)
                todo.append(q)
    return seen
