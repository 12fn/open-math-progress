"""Compute potentials by minimizing tree weight for each compact state pair."""
from itertools import product

def potential(modes, price, factor, branch):
    pairs = list(product(range(8),range(11)))
    rules = []
    for a,b in pairs:
        for z in range(3):
            u,g = modes[0]['unary'][a][z]
            v,h = modes[1]['unary'][b][z]
            dest = modes[0]['labels'].index(u), modes[1]['labels'].index(v)
            rules.append((((a,b),), dest, factor-price*(h-g)))
        for c,d in pairs:
            u,g = modes[0]['binary'][a][c]
            v,h = modes[1]['binary'][b][d]
            dest = modes[0]['labels'].index(u), modes[1]['labels'].index(v)
            rules.append((((a,b),(c,d)), dest, factor-price*(h-g)-branch))
    costs = {(0,0):factor}
    for _ in range(len(pairs)):
        update = costs.copy()
        for children,parent,fee in rules:
            if all(x in costs for x in children):
                candidate = fee + sum(costs[x] for x in children)
                update[parent] = min(update.get(parent,candidate),candidate)
        if update == costs:
            return [[costs[a,b] for b in range(11)] for a in range(8)]
        costs = update
    raise ValueError('no stabilization')
