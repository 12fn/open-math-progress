"""Exact checks for the proofs, including the two distinct update orders."""
from fractions import Fraction as Rat
from itertools import product
from math import prod


def require(truth, context):
    if not truth:
        raise ArithmeticError(context)


def solve(rows):
    # Row i gives Pr(i -> i+1), Pr(i -> i-1). Eliminate from the top
    # boundary h(n)=1 towards h(0)=0, then substitute in ascending order.
    intercept, slope = 1, 0
    relations = []
    for up, down in reversed(rows):
        pivot = down + up * (1 - slope)
        intercept, slope = up * intercept / pivot, down / pivot
        relations.append((intercept, slope))
    values = [0]
    for constant, factor in reversed(relations):
        values.append(constant + factor * values[-1])
    return values[1:]


def transitions(game, n, rule, strength):
    # Compute payoffs from individual opponents. Use pre-death scores
    # throughout. For exp and Fermi, strength denotes w/log(2).
    rows = []
    for count in range(1, n):
        types = [0] * count + [1] * (n - count)
        def score(i):
            return Rat(sum(game[2*types[i] + t] for j, t in enumerate(types)
                           if i != j), n-1)
        x, y = score(0), score(n-1)
        if rule in ('birth', 'death'):
            f, g = (1 + strength * (z-1) for z in (x, y))
        else:
            u, v = x * strength, y * strength
            require(u.denominator == v.denominator == 1, (x, y))
            f, g = Rat(2)**int(u), Rat(2)**int(v)
        p = Rat(count, n)
        if rule == 'death':
            up = (1-p) * count*f / (count*f + (n-count-1)*g)
            down = p * (n-count)*g / ((count-1)*f + (n-count)*g)
        elif rule == 'fermi':
            pair = Rat(count*(n-count), n*(n-1))
            up = pair / (1 + Rat(2)**int(v-u))
            down = pair / (1 + Rat(2)**int(u-v))
        else:
            parent = p*f / (p*f + (1-p)*g)
            up, down = parent*(1-p), (1-parent)*p
        require(up > 0 and down > 0 and up+down <= 1, (up, down))
        rows.append((up, down))
    return rows


def compare(game, n, scale, exponential):
    # The rational weights below use the two components of a path with
    # the edge j cut. All states below the cut move down, all above move up.
    vectors = []
    for size in [n, n+1]:
        rule = 'exp' if exponential else 'birth'
        moves = transitions(game, size, rule, scale)
        values = solve(moves)
        if exponential:
            require(values == solve(transitions(game, size, 'fermi', scale)), game)
        weights = [prod(d if i < cut else u for i, (u,d) in enumerate(moves))
                   for cut in range(size)]
        require(all(h * sum(weights) == sum(weights[:i+1])
                    for i,h in enumerate(values)), (game, size))
        vectors.append((values, [v/weights[0] for v in weights]))
    (old, t), (new, z) = vectors
    require(all(x > y for x,y in zip(old, new)), (game, n, scale))
    q = [x/y for x,y in zip(z,t)]
    shifted = [x/y for x,y in zip(z[1:],t)]
    a,b,c,d = game
    m = n-1
    if exponential:
        gap = (c-a)-(d-b)
        hump = gap > 0
        for j in range(n):
            exponent = -scale*(gap*j*(j+1)//2 + (a-b)*j)//(n*m)
            require(q[j] == Rat(2)**exponent, (game,n,j))
            if gap <= 0 and a >= b:
                require(shifted[j] >= 1, (game,n,j))
    else:
        a,b,c,d = [1+scale*(x-1) for x in game]
        det = b*c-a*d
        hump = a < b and det > 0
        for j in range(1,n):
            if hump and j*det > d*(b-a):
                require(shifted[j-1] > max(q) and shifted[j] > shifted[j-1], (game,n,j))
    if hump:
        for i,j in product(range(n),repeat=2):
            if i < j and q[i] > q[j]:
                require(max(q[j:]) < q[i] < shifted[j], (game,n,i,j))
    else:
        require(sum(z)>sum(t), (game,n))
        low = q.index(min(q))
        require(q[:low] == sorted(q[:low],reverse=True)
                and q[low:] == sorted(q[low:]), (game,n))
    return n-1


def games(entries):
    for a,b,c,d in product(entries,repeat=4):
        if a <= c and b <= d:
            yield (a,b,c,d)


def coverage():
    total = 0
    for a,b,c,d in games(range(1,10)):
        one = (b<a and c<=d) or (a<=b and b*c<=a*d)
        two = c>=d>=b>=a or (c<d and b*c>=a*d and c+d>=2*b)
        gap = (a>b and c>d) or (a<=b and c<d and b*c>a*d and c+d<2*b)
        require(gap != (one or two), (a,b,c,d))
        require(2*c*(c+d) > (c-d)*(a+b), (a,b,c,d))
        total += 1
    print(total, 'games checked for prior coverage and the 2 to 3 step')


def examples():
    cases = [
        ((3,1,4,2), 3, 'birth', [Rat(1,10), Rat(7,127)]),
        ((1,100,2,101), 2, 'death', [Rat(1,2), Rat(14000,25413)]),
        ((13,Rat(1,2),3,1), 2, 'birth', [Rat(1,7), Rat(9,61)]),
        ((2,4,3,1), 4, 'birth', [Rat(192,391), Rat(56,111)])
    ]
    for game, n, rule, expected in cases:
        pair = [solve(transitions(game,size,rule,1))[0] for size in (n,n+1)]
        print(rule, n, 'to', n+1, *pair)
        require(pair == expected, pair)
        if rule == 'death':
            require(transitions(game,3,rule,1) == [
                (Rat(400,909), Rat(1,3)), (Rat(1,3), Rat(8,315))], game)
        require((pair[0] > pair[1]) if n == 3 else (pair[0] < pair[1]), pair)


if __name__ == '__main__':
    coverage()
    examples()
    print(sum(compare(g,n,s,False) for g in games([1,2,6,31,99])
              for n in range(2,10) for s in (0,Rat(2,7),1)), 'linear comparisons')
    print(sum(compare(g,n,s,True) for g in games([-4,-1,0,1,5])
              for n in range(2,9) for s in (0,n*(n-1))),
          'exponential and Fermi comparisons')
