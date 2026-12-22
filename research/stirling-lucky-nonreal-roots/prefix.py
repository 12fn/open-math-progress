"""Independent prefix-excess calculation of P and derivatives at -32."""
from collections import defaultdict

N = 15
# The profile at a cut is the largest excess of a suffix of labels.
# Once that excess is >= N-k, no continuation can make that cut lucky.
states = {(0,): (1,0,0)}
for k in range(1,N+1):
    layer = defaultdict(lambda: [0,0,0])
    for profile, (a,b,c) in states.items():
        for cut in range(2*k-1):
            hit = cut < len(profile) and profile[cut] == 0
            updated = []
            for length in range(2*k+1):
                copies = min(2,max(0,length-cut))
                old = length-copies
                if old == len(profile):
                    break
                excess = max(0,profile[old]+copies-1)
                if excess >= N-k:
                    break
                updated.append(excess)
            dst = layer[tuple(updated)]
            if hit and k>1:  # omit the certain first hit, giving P
                dst[0] -= 32*a
                dst[1] += a-32*b
                dst[2] += 2*b-32*c
            else:
                dst[0] += a
                dst[1] += b
                dst[2] += c
    states = layer

a,b,c = states[()]
print(a,b,c,b*b-a*c)
assert b*b-a*c<0
