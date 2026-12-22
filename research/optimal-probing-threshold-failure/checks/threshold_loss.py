"""What a threshold rule loses, and how delicate the two-state example is.

Floating point with a cap on the age, so this is numerical evidence and not a proof.
Needs numpy, takes about a minute, and is not part of verify.sh. The best threshold
rule may choose its cutoff separately for every state (E,T,tau,Cprev,H). Conjecture 5
allows less freedom than that, so the losses printed are lower estimates.
"""
import numpy as np


def solve(P, p, a, B, h12, h21, arr, cap, threshold=False, average=False):
    """Value iteration for equation (7) with Ep = Es = 1 and p in increasing order.

    Returns (values, action costs, average cost). Arrays have axes E, T, tau, Cprev.
    """
    p = np.array(p, float)
    m = len(p)
    law = [np.array(P, float)]
    while len(law) < cap:
        law.append(law[-1] @ law[0])
    law = np.array(law)
    T = np.arange(1., cap + 1)
    up = np.minimum(np.arange(1, cap + 1), cap - 1)
    J = np.zeros((2, B + 1, cap, cap, m))            # first axis: 0 dry, 1 harvesting
    rate = 0.
    for _ in range(6000):
        on = h12 * J[0] + (1 - h12) * J[1]
        nxt = [(1 - h21) * J[0] + h21 * J[1],
               sum(w * on[np.minimum(np.arange(B + 1) + u, B)] for u, w in arr.items())]
        new, costs = np.empty_like(J), []
        for h in (0, 1):
            F = a * nxt[h]
            wait = T[None, :, None, None] + F[:, up][:, :, up]
            older = T[None, :, None] + F[:, up][:, :, 0]
            skip = older[1:B]
            send = (1 - p) * older[:B - 1] + p * F[:B - 1, :1, 0]
            if threshold:
                after = [np.where(np.arange(m) >= cut, send, skip) for cut in range(m + 1)]
            else:
                after = [np.minimum(skip, send)]
            probe = np.min([np.einsum('kci,eti->etkc', law, x) for x in after], axis=0)
            new[h] = wait
            new[h, 2:] = np.minimum(wait[2:], probe)
            costs.append((wait[2:], probe, skip, send))
        d = new - J
        J = new
        if average:
            rate = d.min()
            J = J - J[1, B, 0, 0, 0]
            if d.max() - d.min() < 1e-9:
                break
        elif abs(d).max() < 1e-10:
            break
    else:
        raise RuntimeError('value iteration has not settled')
    return J, costs, rate


P3, p3 = [[.8, .2, 0], [.1, .1, .8], [0, .1, .9]], [.4, .5, .9]
PAPER = dict(B=9, h12=.3, h21=.3, arr={0: .6, 1: .4})
SLOW = dict(B=2, h12=.5, h21=.05, arr={1: 1.})


def two(s):
    return [[1 - s, s], [s, 1 - s]]


def loss(name, P, p, a, cap, state, **kw):
    J, K = (solve(P, p, a, cap=cap, threshold=t, **kw)[0] for t in (False, True))
    E, T, k, c, H = state
    at = (2 - H, E, T - 1, k - 1, c)
    r = 100 * (K - J) / J
    start = r[:, kw['B'], 0, 0]
    old = np.array([[k <= t for k in range(25)] for t in range(25)])
    print(f'{name}: optimum {J[at]:.4f}, best threshold rule {K[at]:.4f}, loss {K[at] - J[at]:.4f} = {r[at]:.4f}%')
    print(f'   from a full battery at age 1: {start.min():.4f}% to {start.max():.4f}%;'
          f' largest over all states with tau <= T <= 25: {r[:, :, :25, :25][:, :, old].max():.4f}%')


def two_state_gap(switch=.01, a=.9, h12=.5, h21=.05, arrive=1.):
    """Smallest of the three gaps at (2,2,2,bad,H1); positive means a reversal."""
    _, c, _ = solve(two(switch), [.4, .9], a, 2, h12, h21, {0: 1 - arrive, 1: arrive}, 80)
    wait, probe, skip, send = c[1]
    return min(wait[0, 1, 1, 0] - probe[0, 1, 1, 0], skip[0, 1, 0] - send[0, 1, 0], send[0, 1, 1] - skip[0, 1, 1])


def edge(name, inside, outside):
    assert two_state_gap(**{name: inside}) > 0 > two_state_gap(**{name: outside})
    for _ in range(11):
        mid = (inside + outside) / 2
        if two_state_gap(**{name: mid}) > 0:
            inside = mid
        else:
            outside = mid
    return inside


if __name__ == '__main__':
    print('Discounted cost')
    loss('three states, 9/10, (3,6,6,g,H2)', P3, p3, .9, 120, (3, 6, 6, 2, 2), **PAPER)
    loss('three states, 4/5, (3,4,4,y,H2)', P3, p3, .8, 80, (3, 4, 4, 1, 2), **PAPER)
    loss('three states, 1/2, (3,2,1,x,H2)', P3, p3, .5, 50, (3, 2, 1, 0, 2), B=3, h12=.3, h21=0., arr={1: 1.})
    loss('two states, 9/10, (2,2,2,bad,H1)', two(.01), [.4, .9], .9, 120, (2, 2, 2, 0, 1), **SLOW)
    # the five states of five-state.md in increasing order of p: b, l, r, x0, g
    P5 = [[.002] * 5 for _ in range(5)]
    for i, js in enumerate(((0,), (0,), (4,), (1, 2), (4,))):
        for j in js:
            P5[i][j] += .99 / len(js)
    loss('five states, 1/2, (3,2,1,0,H2)', P5, [.01, .25, 1 / 3, .5, .99], .5, 50, (3, 2, 1, 3, 2),
         B=3, h12=.01, h21=.01, arr={1: 1.})

    print('Two states: range with a reversal at (2,2,2,bad,H1), one value changed at a time')
    for name, inside, outs in (('switch', .01, (.05,)), ('a', .9, (.8, .96)), ('h12', .5, (.2, .9)),
                               ('h21', .05, (.005, .15)), ('arrive', 1., (.8,))):
        print(f'   {name}: ends at', ', '.join(f'{edge(name, inside, o):.4f}' for o in outs))

    print('Long-run average cost, ages capped at 45 and 60')
    for name, P, p, kw in (('three states, B=2', P3, p3, dict(B=2, h12=.3, h21=.3, arr={1: 1.})),
                           ('three states, settings of VI-C', P3, p3, PAPER),
                           ('two states, h12=.04, h21=.1', two(.01), [.4, .9], dict(B=2, h12=.04, h21=.1, arr={1: 1.}))):
        for cap in (45, 60):
            x, y = (solve(P, p, 1., cap=cap, threshold=t, average=True, **kw)[2] for t in (False, True))
            print(f'   {name}, cap {cap}: optimum {x:.5f}, best threshold rule {y:.5f}')
