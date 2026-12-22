# Andrews–Uncu, Conjectures 6.1–6.3

> **Scope and prior work.** These results are for the series the paper actually uses, its equation (1.3), $\sum \mathcal{EO}_u(2t)x^t=\prod_{s\ge1}(1+x^s)^2$ (Andrews 2018, p. 3). The paper's prose definition gives a different function (21 versus 22 at $n=12$); under that literal reading all three conjectures are **false** (kernel-checked: `Literal.literal_6_1_false`, `literal_6_2_false`, `literal_6_3_false`), and so is the paper's own Theorem 5.2. **Conjecture 6.1 already follows from Tang (2025), Theorem 1.6**, which also gives 6.2 and 6.3 for individual primes. We independently confirm the uniform statements. The Lean theorem `AndrewsUncu.all_three` is conditional on the modular-forms step `ExactBound`, which is a paper proof. Two independent automated referee audits ([audit-opus](audit-opus/AUDIT.md), [audit-astra](audit-astra/AUDIT.md)) both return SOUND. No human has checked the argument line by line.


**Independent confirmation.** All three hold for the sequence used in equations (1.3) and (3.2) of [Baruah, Das, Saikia and Sarma, arXiv:2609.37920v1](https://arxiv.org/pdf/2609.37920v1). There is a complete [paper proof](proof.md) with two independently checkable finite reductions. **All three fail for the literal partition description after (1.3)**. The two definitions disagree even at even arguments.

**Prior work (audited 19 December 2026).**

**Product interpretation.** Our result is an independent confirmation; priority belongs to [Qianghao Wu, 18 December 2026, Zenodo 25368013](https://zenodo.org/records/25368013) for the uniform treatment of 6.1–6.3. [Corollary 2](https://zenodo.org/api/records/25368013/files/tang-distinct-partition-pairs.pdf/content#page=2) of the unreviewed manuscript dated 15 December covers every allowed prime and progression for the same product. [Tang’s Theorem 1.6](https://cdm.ucalgary.ca/article/download/77692/58513/271796#page=4) (2025) already implies 6.1 and individual prime cases of 6.2 and 6.3.

**Literal interpretation.** The remaining contribution is our observation that the prose definition gives a different sequence and counterexamples to all three conjectures and Theorem 5.2. Wu treats the product only.

## Exact statements

The main conjecture as printed on [p. 15](https://arxiv.org/pdf/2609.37920v1#page=15), with typography normalized, is

> **Conjecture 6.2.** For all $n,k\geq 0$, prime $p>3$ with $p\equiv 3\pmod 4$ and $1\leq r\leq p-1$, we have
> ```math
> \mathcal{EO}_u\left(2p^{2k+2}n+2p^{2k+1}r+\frac{p^{2k+2}-1}{6}\right)
> \equiv0\pmod{64}.
> ```

For **6.1** on the same page, with $n,k\ge0$ and $1\le r\le10$, we prove
```math
\mathcal{EO}_u\left(2\times11^{2k+2}n+2\times11^{2k+1}r+
\frac{11^{2k+2}-1}{6}\right)\equiv0\pmod{16}.
```
For **6.3** on [p. 16](https://arxiv.org/pdf/2609.37920v1#page=16), for primes $p>3$ with $p\equiv3\pmod4$, $\lambda_p=p^2+3p+3$ and all $n,k\ge0$, we prove
```math
\mathcal{EO}_u\left(2p^{2k}n+\frac{p^{2k}-1}{6}\right)
\equiv\lambda_p^k\mathcal{EO}_u(2n)\pmod{64}.
```

Here $n,k,r$ are integers and (1.3) gives $\mathcal{EO}_u(2t)=[x^t]\prod_{s\ge1}(1+x^s)^2$. Write $a(12t+1)=\mathcal{EO}_u(2t)$ and set $a$ to zero elsewhere. The key result is the simultaneous congruence
```math
\sum_{d\mid(m,n)}d^{15}a(mn/d^2)\equiv0\pmod{64}
\quad(m,n\ge1,\ m\equiv7,11\bmod12).
```
The eta quotient $\eta(z)^{62}/\eta(2z)^{30}$ supplies an integral modular lift. Four leading terms per relevant residue class determine each Hecke transform. Checking a square through 48 and using symmetry twice reaches every prime and every column. The two terms in a prime row then give the vanishing and scaling laws. An alternative proof uses the ordinary level-288 Sturm bound 768. See [proof.md §§1–6](proof.md).

## Definition conflict

The literal description counts ordinary partitions in which each even part is smaller than every odd part, with no repeated even part. Call this count $L$. The following witnesses are certified in [§7](proof.md#7-the-partition-description-in-the-introduction).

| Conjecture | Parameters | Failure for $L$ |
|---|---|---|
| 6.1 | $n=k=0,\ r=1$ | $L(42)=1768\equiv8\bmod16$ |
| 6.2 | $n=k=0,\ p=7,\ r=1$ | $L(22)=118\equiv54\bmod64$ |
| 6.3 | $n=0,\ k=1,\ p=11$ | $L(20)=87\equiv23\bmod64$ while $157L(0)\equiv29\bmod64$ |

For comparison the product gives $\mathcal{EO}_u(22)=128$. The paper's formulas and earlier literature support the product interpretation.

## Trust and limits

* **Product interpretation.** Complete mathematical proof using classical modular-form theorems and exact integer calculations. The first route uses the eta-quotient transformation and cusp criteria and compactness of the modular curve. It does not require the general Sturm theorem or any prior fixed-prime congruences. The second route uses the standard Hecke and Sturm theorems. The computations are reproducible, with independent verification and mutation tests.
* **Lean coverage.** The small calculation, its connection to the product, the mod-64 lift, interpolation, symmetry, and the implications for the exact conjecture statements were checked in Lean 4.33.1. The combined theorem takes one explicit hypothesis, ExactBound, concerning equality of series over the integers. It is proved in §§2–3 on paper. The analytic modular proof of this hypothesis is **not formalized**. See [the definition map and boundary](lean/faithfulness.md). The alternative large certificate is checked in Python only.
* **Literal interpretation.** Independent exhaustive enumeration and a dynamic program agree. Lean also proves the counting recurrence faithful to a finite set of nonincreasing lists, verifies the counts, and refutes the three statements unconditionally under this interpretation.
* **Prior work.** [Tang (2025), Theorem 1.6, (1.18)](https://cdm.ucalgary.ca/article/download/77692/58513/271796#page=4) already implies 6.1 modulo 1024 and individual prime cases of 6.2 and 6.3. [§8](proof.md#8-relation-to-a-published-fixed-prime-result) explains this and how Tang's results can supply the small square. The [earlier search](PRIOR.md) missed Wu’s deposit.

## Reproduction

Run in this directory with Bash and Python 3.9 or newer. No third-party Python packages are needed. With the supplied Lean installation, the whole offline verification is

~~~sh
FC=~/lean/formal-conjectures ./verify.sh
~~~

The [saved output](verification.log) includes the allowed-axiom audit. To run the parts separately use

~~~sh
python3 checks/check_small.py
python3 checks/check_large.py
python3 checks/check_literal.py
python3 -B checks/mutate.py
FC=~/lean/formal-conjectures ./lean/verify
~~~

Each checker also accepts a certificate path as its sole argument. The mutation test checks valid originals first, then requires rejection of every altered copy in memory.

| Certificate | Construction | Independent verification |
|---|---|---|
| [small.txt](checks/small.txt) | Two Euler series divisions, exact. Lines A give the index and value. Lines C give both indices and exact sum. | [Direct product multiplication](checks/check_small.py), all 8 × 48 entries, 32 stored sums and table arithmetic |
| [large.bin](checks/large.bin) | Same divisions mod 64. Byte $j$ is the even-index coefficient at $2j$ reduced mod 64. | [Theta convolution](checks/check_large.py) for all 49,153 bytes and every entry of 128 × 768 |
| [literal.txt](checks/literal.txt) | Largest-even-part generating functions. Each line gives the argument, total and successive counts by maximum even part starting at 0. | [All ordinary partitions](checks/check_literal.py), filtered and grouped independently |

To regenerate the certificates, overwriting just these three files, and compare them with the supplied digests, run

~~~sh
python3 checks/generate.py
python3 checks/make_literal.py
sha256sum -c checks/digests.txt
FC=~/lean/formal-conjectures ./verify.sh
~~~

The hashes check reproducibility only. The verifiers recompute the mathematics from the definitions. The optional public HTML portion of the prior-work search can be repeated with `python3 refs/prior.py`. Network results may change.

