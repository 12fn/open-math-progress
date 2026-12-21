"""Evaluate the authors' explicit phase prescription (proof.md section 3) at 50 digits
using my own Walsh coefficients and an explicit 16x16 GHZ computation."""
import json, mpmath as mp
mp.mp.dps = 50
C = json.load(open("../certificates.json"))
ROOT = {"22": [-5,-5,51,-45], "279": [1,-6,3], "319": [4,-17,-49,31,-5], "360": [1,-3,-1,5]}
BOX = {"22": (-.24637,-.24635), "279": (.18349,.18351), "319": (.16488,.16490), "360": (.37380,.37382)}
for N in ("22","279","319","360"):
    f = [(-1)**((int(N)>>j)&1) for j in range(16)]
    beta = [mp.mpf(sum(f[j]*(-1)**bin(j&s).count("1") for j in range(16)))/16 for s in range(16)]
    pol = lambda r: sum(c*r**i for i,c in enumerate(ROOT[N]))
    r = mp.findroot(pol, (mp.mpf(BOX[N][0]), mp.mpf(BOX[N][1])), solver="anderson")
    assert BOX[N][0] <= r <= BOX[N][1]
    z = r + 1j*mp.sqrt(1-r**2)
    A = sum(mp.mpf(c)*z**k for k,c in enumerate(C[N]["8A"]))
    Bv = sum(mp.mpf(c)*z**k for k,c in enumerate(C[N]["8B"]))
    t = A*mp.conj(Bv)/(abs(A)*abs(Bv))
    zs = [z,z,z,t] if N != "319" else [-1/t, z, z, -1/z]
    P = sum(beta[s]*mp.fprod([zs[i]**((s>>i)&1) for i in range(4)]) for s in range(16))
    # explicit GHZ: X_i(0)=D(1), X_i(1)=D(z_i); <B> = Re(conj(tau) P) = |P|
    tau = P/abs(P)
    # build expectation directly from matrix elements: <0000|B|1111> etc
    val = 0
    for s in range(16):
        prod01 = mp.fprod([ (zs[i] if (s>>i)&1 else 1) for i in range(4)])  # <1111|X|0000>
        val += beta[s]*(mp.conj(tau)*prod01 + tau*mp.conj(prod01))/2
    print(N, "r =", mp.nstr(r, 20), " <B> =", mp.nstr(mp.re(val), 40), " |P| =", mp.nstr(abs(P), 40))
