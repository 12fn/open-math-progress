# Double pouring with three vessels

> **Verification and scope (20 December 2026).** Two independent referee audits ([Opus](audit-opus/AUDIT.md), [Astra](audit-astra/AUDIT.md)), both SOUND WITH GAPS. Both confirm the **exact values h(N,3) = 5·2^(N−1) for every N ≤ 55**; the Opus referee independently replayed the witnesses and checked the reduction case by case. Status of the other claims:
> - The O(U^0.689) exception count depends on computer-checked coverage at e ≤ 11 and is not a pure paper proof.
> - **Not independently verified:** the stronger upper bound (Theorem 19/21). Astra found a local gap there and gave a short repair.
> - **Not independently verified:** the "bounded interval at every fixed valuation" claim (§20), which imports identities nobody re-derived.
>
> **Prior work:** exact values for N ≤ 9 are published (Jäger–Lehtilä), and N ≤ 17 is implied by Desfontaines's OEIS A256001 data. The all-N conjecture remains open. Unpublished; no human mathematician has checked it.

This is a partial solution of Lemma X for Jäger–Lehtilä Conjecture 17.
It extends [grind2](../grind2/RESULT.md) in the supplied
`research/double-pouring-three-vessels/` tree. The baseline commit
identified there is `4b4bab0f0285435e5f7a6cb89e4187e816a97a47`.
See [the proof](proof.md) for the arguments and verifier specifications.

**Exact values.** For $1\le N\le55$,
$$
                  h(N,3)=5\cdot2^{N-1}.
$$
The new exact values are $N=50,51,52,53,54,55$. The conjecture for all
$N$ remains open.

Put $M=N-1$, $U=2^M$, $n=2^e q$ with $q$ odd, $K=M-e$,
$\nu=n/U$. In the open band $5<\nu<5.6$, we seek a positive
integer triple of sum $n$ with no tie through depth $M$. The
reductions outside the band and for nonresidual sums are from
the [parent proof](../proof.md), [lemmaX](../lemmaX/proof.md)
and [grind2](../grind2/proof.md).

## New structural bounds

* **A power saving across all valuations.** At fixed $M$, the
  number of possible exceptions is $O(U^{0.689})$, improving
  $O(U/\log U)$ from grind2. Theorem 9 proves a uniform estimate
  for one explicit triple at $e\ge12$, $M\ge3e+18$. It uses
  a projection bound on reversal segments and a count of distinct
  weighted sums of binary digits. These steps are paper proofs.
* **A bounded interval at every fixed valuation.** Write $f=e-2$ and $R=f+2\lceil\log_2(f+2)\rceil+30$.
  For $e\ge12$, $K\ge32R/5$, Theorem 20 leaves only
  $$
   q=5\cdot 2^K+\delta,\qquad 1\le\delta<2^{\lceil27R/5\rceil}.
  $$
  For $K\ge10R$, Theorem 22 further requires
  $q/2^K\bmod7\in\{1,3,4,5\}$, hence $\delta\not\equiv1\pmod7$.
  For each fixed $e$ the
  number of possible exceptions at each $M$ is $O_e(1)$, and their
  distances from $5U$ are bounded independently of $M$. Theorems
  13–14 first reduce the possible slopes to a finite list. The
  argument in §20 uses first vessel $2^e$ and a progression of
  second vessels to remove every remaining slope above five. The
  interval bound is a paper argument. Theorems 15, 17 and 22 use a
  first vessel with odd part seven for the residue restriction,
  including the whole family $q=5\cdot2^K+1$. Theorem 16 gives a
  separate proof above $5.5U$ with odd parts three and five.
  These residue and upper-band arguments include finite checks.
  Theorem 10 gives a separate explicit bound on
  the odd part of $\delta-1$ for $M\ge\max(3e+18,2R)$ and
  $\delta=q-5\cdot2^K>1$.
* **The upper bound has an unbounded additive saving.** For $N\ge51$,
  $$
      h(N,3)<\frac{28}{5} U-\max\{2^{49},1001\sqrt U\}.
  $$
  Theorems 3 and 19 give moving slopes valid at arbitrarily
  large valuations. Theorem 19 combines this with the earlier
  offset bound, giving the same estimate with $525000000000$
  in place of $2^{49}$ starting at $N=50$. Theorem 21 gives
  the displayed improvement using eleven additional strips. The
  leading coefficient remains $5.6$.

## New complete cases

* **The former uniform gap is closed** for $q=688650664411$ at
  every valuation (Theorem 1). Take first entry 163 and second
  entry the unique integer congruent to $123n$ modulo 163 in
  $(8265n/114688-163,8265n/114688]$.
* **All prime chains with $q<2^{44}$ are covered**, uniformly
  in $e$ (Theorems 5 and 18). This adds $K=38,39,40,41$ to
  the completed coverage through $K=37$. At $K=42,\ldots,52$
  Theorem 21 also covers all $q$ with $0<5.6\cdot2^K-q\le2^{36}$.
* **All residual sums at valuations 10, 11 and 12 are covered**
  (Theorems 2, 7 and 11). The five classes left at valuation
  10 in grind2 have no remaining restriction on $M$. The argument
  for very large $M$ uses a gap between binary ranks to allow
  slopes with no prescribed short period. At valuations 11 and
  12 a calculation for powers of two reduces the problem to
  39 and 56 affine families respectively. Odd first entries
  eliminate them all.

## Reproduction

Run these commands in this directory, one at a time.

```sh
python3 -B verify_constants.py
python3 -B test.py
python3 -B verify_mixed.py
python3 -B verify_bands.py 38 41 4
python3 -B verify_bands.py 42 52 4
python3 -B verify_powers.py 11
python3 -B verify_affine.py 11
python3 -B verify_powers.py 12
python3 -B verify_affine.py 12
```

The constants test uses exact fractions for the numerical margins
in §§10 and 19–22 and rejects three altered bounds.
The scripts require Python 3.10 or newer and a C++20 compiler
(`g++` with signed 128-bit integers). They build in temporary
directories here, check the certificate files and require
rejection of mutations. The band test uses the indicated number
of workers and reads the original grind2 family tables and verifier.
The other tests are single-worker. The C++ and Python sources
and certificates here suffice for the new calculations together
with the cited earlier work. The exploratory search is unnecessary
for replay. These are computer-assisted paper proofs with no
Lean formalization.

## Remaining gap

An exception requires a residual sum in the open band with
$M\ge55$, $e\ge13$, $K\ge42$ and $q>2^{44}$ prime.
The inherited exclusions still apply, including Proposition 3 of
grind2 for $\nu>5.25$ with $n/U\equiv2\pmod3$ and
$n/U\not\equiv0,1\pmod5$, using modular division. When
$\nu\ge5.5999$, the deficit $D=5.6U-n$ must satisfy
$D\ge2^{23}2^e$ and $D>0.11958 U/2^e$ and must escape Theorem 3.
For $42\le K\le52$ it must also have $5.6\cdot2^K-q>2^{36}$.
The structural restrictions above apply in their stated ranges.
The interval in Theorem 20 grows rapidly with $e$. We do
not know how to eliminate its members in general, or how to
rule out every exception when $K$ is small relative to $e$.
No counterexample was found. See [CONJECTURES.md](CONJECTURES.md)
for the evidence on a possible uniform construction.
