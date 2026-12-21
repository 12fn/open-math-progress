# Y patterns and evidence

* **Proved analytically.** The equivalent in [TARGET.md](TARGET.md) holds for all fixed r ≥ 4. Theorem 1 of [proof.md](proof.md) also gives a two-sided error bound and a real witness.
* **Proved with certified computation.** The Y extension proposed after Eq. (29) in [the source](https://arxiv.org/pdf/2302.01695#page=11) holds strictly at every admissible length for these r. Theorem 2 proves the stronger cap \(M_N-1/2 < NB_N^2 < \lambda_N\). The two X endpoints have overlap exactly 1/2, so the X endpoint-optimality pattern fails here.
* **Proved with the same certificate.** The symmetric optimizing rays form an inversion pair. The member with smaller absolute coordinate is real, has sign \((-1)^{\ell+1}\) in the original X chart and is determined by the first positive stationary root in the sign-adjusted chart. See §§3–7.

* **Proved via Theorem 2.** If \(N/D^2\to\infty\) the leading term remains valid, with the negative second term in (11). In particular it is eventually an overestimate. A global one-sided version using that leading term in place of \(NB_N^2\) fails. At \(D=N=32\) the ratio of the gain to the leading term exceeds 1.225, whereas at \(D=N=16\) it is below .823, by [exact intervals](checks/values.txt).

No conjecture is needed for these conclusions.
