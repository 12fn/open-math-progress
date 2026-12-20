"""Audit: exact check of the lower-bound constants in proof.md and Bukh-Cox formula."""
import sympy as sp
s = sp.sqrt(3); t = sp.symbols('t', real=True)
b = 1/s
c = 1/(2*b*(1+b)**2)
A = c*b**2*(1+2*b)
B = 1+c-A
lhs = A+B*t**2-c*t**4-t
rhs = c*(1-t)*(t-b)**2*(t+1+2*b)
print("identity A+Bt^2-ct^4-t == c(1-t)(t-b)^2(t+1+2b):", sp.simplify(sp.expand(lhs-rhs)) == 0)
print("A - c/3 =", sp.nsimplify(sp.simplify(A-c/3)), float(A-c/3), ">0:", float(A-c/3) > 0)
print("B =", float(B), ">0:", float(B) > 0, " c =", float(c), ">0")
val = sp.simplify(2*A-2*c/3+B)
print("2A-2c/3+B =", sp.radsimp(val), " target (1+s)/2 :", sp.simplify(val-(1+s)/2) == 0)
# resulting bound mu >= 2/(N(1+s)/2-2)
for r in (2, 3):
    N = 4*r
    mu = 2/(N*(1+s)/2-2)
    print(f"r={r}: bound", sp.radsimp(mu), "== 1/(r(1+s)-1):", sp.simplify(mu-1/(r*(1+s)-1)) == 0, float(mu))
    # Bukh-Cox Thm 3(b), k=2, d=N-2: 1/(alpha*(d+k)-1), alpha*=((k-1)sqrt(k+1)+1)/k^2
    k = 2; d = N-2
    alpha = ((k-1)*sp.sqrt(k+1)+1)/sp.Integer(k**2)
    print("   Bukh-Cox value:", sp.simplify(1/(alpha*(d+k)-1)-mu) == 0, " d mod k^2 =", d % 4, "(need", (-k) % 4, ")")
# Sanity: random complex Gram of N unit vectors in C^{N-2} never beats the bound (quick probe)
import numpy as np
rng = np.random.default_rng(1)
for r in (2, 3):
    N = 4*r; best = 1
    for _ in range(2000):
        V = rng.normal(size=(N-2, N))+1j*rng.normal(size=(N-2, N))
        V /= np.linalg.norm(V, axis=0)
        G = V.conj().T@V
        best = min(best, np.max(np.abs(G-np.diag(np.diag(G)))))
    print(f"random probe N={N}: best coherence {best:.4f} >= {1/(r*(1+3**.5)-1):.4f}")
