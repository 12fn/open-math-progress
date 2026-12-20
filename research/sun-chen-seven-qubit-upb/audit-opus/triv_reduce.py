"""INFO: trivial orthogonality-preserving elimination test on random complex faithful realizations.
For a cut with larger side L: if some restriction a_r (on L) is outside span{a_j, j!=r}, the 2-outcome
measurement {P_r, I-P_r} (P_r = projector on the component of a_r orthogonal to the others) is nontrivial and
orthogonality preserving, so the set is locally reducible on that cut (Halder et al. sense)."""
import itertools, numpy as np
from audit_a import T, N, SITES, load
ax1 = load("../certificate.json"); rng = np.random.default_rng(7)
cnt = {4: [0, 0], 5: [0, 0]}
for trial in range(200):
    axr = [{k: rng.normal(size=2)+1j*rng.normal(size=2) for k in ax1[c]} for c in SITES]
    def cv(i, c):
        s = T[i][c]; x, y = axr[c][abs(s)]
        return np.array([x, y]) if s > 0 else np.array([-np.conj(y), np.conj(x)])
    for k in (4, 5):
        for L in itertools.combinations(SITES, k):
            rows = []
            for i in range(N):
                v = np.array([1+0j])
                for c in L: v = np.kron(v, cv(i, c))
                rows.append(v)
            rows = np.array(rows); full = np.linalg.matrix_rank(rows, 1e-8)
            red = any(np.linalg.matrix_rank(np.delete(rows, r, 0), 1e-8) < full for r in range(N))
            cnt[k][0] += red; cnt[k][1] += 1
print("larger side 4 qubits: reducible cuts", cnt[4], " larger side 5 qubits:", cnt[5])
