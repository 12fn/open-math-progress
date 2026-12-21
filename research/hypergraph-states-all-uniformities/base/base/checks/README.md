# Optional exact cross-checks

The theorem has no computer-enumerated prefix. These separate calculations test the normalization, signs, optimizer and extension to larger uniformities. From the project root run

```sh
systemd-run --user --scope -q -p MemoryMax=6G checks/replay.sh
```

This regenerates the certificate on a pipe for byte comparison, runs two stand-alone readers on the original and calls both on eight deliberately damaged variants. Python 3 and its standard library suffice. To run a single reader without the generator use either command.

```sh
python3 checks/check.py checks/cert.json
python3 checks/spectral.py checks/cert.json
```

The JSON list contains one record \([r,N,m_*,[A_0,\ldots,A_N]]\) per case in increasing lexicographic order of \((r,N)\). It covers **all** \(4\le r\le8\) and \(N=2^r\ell+2^{r-1}\le400\), \(\ell\ge1\). There are no larger \(r\) in the theorem with a length at most 400. The per-string X coefficient is \(C_m=2^{-N}A_m\), without a multiplicity factor. The maximizing endpoint has \(m_*\) minus signs, so the certified value is \(1-A_{m_*}^2/4^N\). Both readers compute their own expected index sets and validate every field, including zero coefficients.

* **Generation** in `make.py` successively replaces a factor \(1+z\) by \(1-z\) in \((1+z)^N\) via synthetic division. Pair its coefficient vector at step \(m\) with the bit-mask signs to get \(A_m\). Indeed, for a fixed X string, at each minus site choosing the computational bit one contributes an extra minus sign. The script selects a largest absolute entry.
* **Krawtchouk verification** in `check.py` starts from the actual integer \(\binom t k\) with \(k=2^{r-1}+1\). Fixing the computational string instead and summing over all X strings of weight \(m\) yields \(K_m(t)=[z^m]\,(1+z)^{N-t}(1-z)^t\). For this polynomial \(F\), \((1-z^2)F'=(N-2t-Nz)F\), giving the implemented recurrence from \(K_{-1}=0,K_0=1\). Thus \(\sum_t\binom Nt s(t)K_m(t)=\binom Nm A_m\). This reader also tests the palindrome, parity, endpoint sum, winning sign and strict interior bound (3) of [the proof](../proof.md). The latter uses \(P_u P_v/P_{u+v}=\binom{u+v}v/\binom{2u+2v}{2v}\) by cancelling factorials.
* **Spectral verification** in `spectral.py` uses neither binomial coefficients nor that recurrence. Set \(D=2^r,h=D/2,X=e^{2\pi i/D}\). Reduce integer polynomials modulo \(X^h+1\). The initial polynomial \(-4X^{h/2}\sum_{t=0}^{h/2-1}X^{2t+1}\) evaluates to \(D w_1\), by summing the geometric series. Under substitution \(X\mapsto X^j\) for odd \(j\), it evaluates to \((-1)^{(j-1)/2}D w_j\) for \(j<h\). Multiply it by \((2+X+X^{-1})^u(2-X-X^{-1})^v\). This supplies \(2^N\cos^{2u}(a_j)\sin^{2v}(a_j)\) at the same substitution. The sum over **all** odd \(j<D\) of a reduced polynomial's evaluations equals \(h\) times its constant term, since the geometric sum of every positive power below \(h\) vanishes. The evaluations for \(j,D-j\) are equal by reality. Thus the constant term divided by four is exactly \(2^N\) times the alternating sum in (1). The reader restores the common phase sign and both endpoint offsets. Odd weights are set to zero by symmetry.
* **Mutations** in `mutate.py` change each of the first state's two endpoints, an odd entry, an interior even entry, the winner and the length in separate runs, then delete or duplicate that state. A deliberate rejection with status 1 and the rejection marker is required. A crash, timeout or accidental success would not suffice.

The generator and readers have no common project imports. Both checks use exact integers throughout. These programs illustrate and independently test the theorem. The proof and Lean verification depend on none of them.
