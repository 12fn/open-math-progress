import sys, numpy as np, json
from robust import *
from scipy.stats import unitary_group
which = sys.argv[1]
rng = np.random.default_rng(1)
def best_state(B):
    w, v = np.linalg.eigh(B); return w[-1], v[:, -1]
def qubit_strat(game, z, rot=True, k=2):
    As = []
    for i in range(game.n):
        U = unitary_group.rvs(k, random_state=rng) if rot else np.eye(k)
        if k == 2: A0, A1 = X(1), X(z[i])
        else:
            A0 = np.zeros((k, k), complex); A1 = np.zeros((k, k), complex)
            A0[:2, :2] = X(1); A1[:2, :2] = X(z[i])
            for j in range(2, k): A0[j, j] = 1; A1[j, j] = -1 if j % 2 else 1
        As.append([U @ A0 @ U.conj().T, U @ A1 @ U.conj().T])
    return As
def two_block_strat(game, z0, z1):
    # local C^4 = block0 (C^2) + block1 (C^2); state = (psi_top(z0) on block labels 0..0 + psi_top(z1) on 1..1)/sqrt2
    n = game.n; As = []; Us = []
    for i in range(n):
        A0 = np.kron(np.eye(2), X(1)); A1 = np.diag([1, 0]).astype(complex)
        A1 = np.kron(np.diag([1, 0]), X(z0[i])) + np.kron(np.diag([0, 1]), X(z1[i]))
        U = unitary_group.rvs(4, random_state=rng); Us.append(U)
        As.append([U @ A0 @ U.conj().T, U @ A1 @ U.conj().T])
    def top(z):
        B = bell(game.f, n, [[X(1), X(zz)] for zz in z], 2); return best_state(B)[1]
    t0, t1 = top(z0), top(z1)
    psi = np.zeros(4 ** n, complex)
    for idx in range(2 ** n):
        bits = [(idx >> (n - 1 - j)) & 1 for j in range(n)]
        i0 = sum((0 * 2 + bits[j]) * 4 ** (n - 1 - j) for j in range(n))
        i1 = sum((1 * 2 + bits[j]) * 4 ** (n - 1 - j) for j in range(n))
        psi[i0] += t0[idx] / np.sqrt(2); psi[i1] += t1[idx] / np.sqrt(2)
    psi = kron_list(Us) @ psi
    return As, psi
def report(game, label, As, psi, k, K, restarts=4):
    B = bell(game.f, game.n, As, k)
    sc = np.real(np.vdot(psi, B @ psi)); eps = game.M - sc
    E = extract(game, As, psi, k, K, restarts=restarts)
    lb = lower_bound(game, As, psi, k)
    print(json.dumps(dict(label=label, k=k, K=K, eps=eps, E=E, lb=lb)), flush=True)
    return eps, E, lb

if which == "chsh":
    f = {(0, 0): 1, (0, 1): 1, (1, 0): 1, (1, 1): -1}
    g = Game(f, 2, [1j, 1j]); print("M", g.M, 2 * np.sqrt(2))
    # Hessian worst direction: find numerically by scanning directions
    for h in [0.2, 0.1, 0.05, 0.025, 0.0125, 0.00625]:
        for dname, dv in (("dir(1,1)", (1, 1)), ("dir(1,-1)", (1, -1))):
            z = [1j * np.exp(1j * h * dv[0]), 1j * np.exp(1j * h * dv[1])]
            As = qubit_strat(g, z); B = bell(f, 2, As, 2); _, psi = best_state(B)
            report(g, f"qubit settings {dname} h={h}", As, psi, 2, 2)
        # state perturbation at ideal settings
        As = qubit_strat(g, [1j, 1j]); B = bell(f, 2, As, 2); _, psi = best_state(B)
        phi = rng.normal(size=4) + 1j * rng.normal(size=4); phi -= np.vdot(psi, phi) * psi; phi /= np.linalg.norm(phi)
        report(g, f"qubit state-perturbed d={h}", As, (psi + h * phi) / np.linalg.norm(psi + h * phi), 2, 2)
        # qutrit embedded: settings + state leakage into level 3
        z = [1j * np.exp(1j * h), 1j * np.exp(-1j * h)]
        As = qubit_strat(g, z, k=3); B = bell(f, 2, As, 3); _, psi = best_state(B)
        phi = rng.normal(size=9) + 1j * rng.normal(size=9); phi -= np.vdot(psi, phi) * psi; phi /= np.linalg.norm(phi)
        report(g, f"qutrit settings+leak h={h}", As, (psi + h * phi) / np.linalg.norm(psi + h * phi), 3, 3)
        # two-block C^4 strategy with opposite displacements
        As, psi = two_block_strat(g, [1j * np.exp(1j * h), 1j * np.exp(-1j * h)], [1j * np.exp(-1j * h), 1j * np.exp(1j * h)])
        report(g, f"two-block C4 h={h}", As, psi, 4, 4, restarts=3)
elif which.startswith("383"):
    f = {}
    # 4P = -(z1+z2+z3) - 3 z4 - z1z2z3 + (z1z2+z1z3+z2z3) z4
    for s, c in {(1,0,0,0): -1, (0,1,0,0): -1, (0,0,1,0): -1, (0,0,0,1): -3, (1,1,1,0): -1,
                 (1,1,0,1): 1, (1,0,1,1): 1, (0,1,1,1): 1}.items(): f[s] = c / 4
    g = Game(f, 4, [1j] * 4); print("M", g.M)
    # also check independently that the W-W formula f_N reproduces this polynomial (some bit order)
    kappa = (4 / 3) ** 0.25
    hs = [0.4, 0.28, 0.2, 0.14, 0.1, 0.07, 0.05]
    if which == "383q":
        for h in hs:
            z = [1j * np.exp(1j * h)] * 3 + [1j * np.exp(-1j * h)]
            As = qubit_strat(g, z); B = bell(f, 4, As, 2); _, psi = best_state(B)
            e, E, lb = report(g, f"qubit flat dir best state h={h}", As, psi, 2, 2)
            print("   E/eps^1/4 =", E / e ** 0.25, " kappa/2 =", kappa / 2, " lb/eps^1/4 =", lb / e ** 0.25, flush=True)
            dv = rng.normal(size=4); dv /= np.linalg.norm(dv)
            z = [1j * np.exp(1j * h * dv[j]) for j in range(4)]
            As = qubit_strat(g, z); B = bell(f, 4, As, 2); _, psi = best_state(B)
            report(g, f"qubit random dir h={h}", As, psi, 2, 2)
    elif which == "383k":
        for h in hs[:6]:
            z = [1j * np.exp(1j * h)] * 3 + [1j * np.exp(-1j * h)]
            As = qubit_strat(g, z, k=3); B = bell(f, 4, As, 3); _, psi = best_state(B)
            e, E, lb = report(g, f"qutrit-embedded flat dir h={h}", As, psi, 3, 3, restarts=2)
            print("   E/eps^1/4 =", E / e ** 0.25, flush=True)
    elif which == "383b":
        for h in hs[:6]:
            z0 = [1j * np.exp(1j * h)] * 3 + [1j * np.exp(-1j * h)]
            z1 = [1j * np.exp(-1j * h)] * 3 + [1j * np.exp(1j * h)]
            As, psi = two_block_strat(g, z0, z1)
            e, E, lb = report(g, f"two-block C4 flat +-h h={h}", As, psi, 4, 4, restarts=2)
            print("   E/eps^1/4 =", E / e ** 0.25, flush=True)
