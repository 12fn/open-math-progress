# A274721 from an explicit abc bound

Target: for n > 1, a(n) = r(n) or 5^n - r(n), r = A034939.
Input from an earlier agent's kernel-checked file (included in A274721_abc.lean): `Fourth.from_window`: the target holds if for
n > 105000000 there is no x with 4.27413^n < x < L(n), 17^n || x^2+1, where L(n) < 5^n (`limit_spec`).

Hypothesis ABC85(K): every coprime a + b = c has c^5 < K rad(abc)^8 (abc with exponent 8/5, constant K^(1/5)).

Let n >= 1, 17^n | x^2+1, x < 5^n; write x^2+1 = 17^n m. Then x >= 1.
1. Triple (1, x^2, x^2+1). Every prime dividing x^2 (x^2+1) divides 17 x m, so rad <= 17 x m.
2. ABC85: (x^2+1)^5 < K (17 x m)^8. Multiply by 17^(8n) and use 17^n m = x^2+1:
   17^(8n) < K 17^8 x^8 (x^2+1)^3 <= 8 K 17^8 x^14 < 8 * 17^8 * K * 5^(14n).
3. 7 * 17^8 >= 8 * 5^14 and 8^18 >= 10 * 7^18. Hence for n >= 18 q: 17^(8n) >= (8/7)^n 5^(14n) >= 10^q 5^(14n).
   With n > 105000000 >= 18 * 5000011 and 8 * 17^8 * K <= 10^11 * 10^5000000 this contradicts step 2.
So no such x exists when K <= 10^5000000, and `from_window` gives the target. (The lower bound 4.27413^n < x is
not needed.) In general an exceptional n satisfies n <= 105000000 or (17^8/5^14)^n < 8 * 17^8 * K.

Real form: c < kappa rad^(1+3/5) with kappa <= 10^1000000 gives ABC85(K) with K = 10^5000000.

Relation to named conjectures (mathematics only, not in Lean):
- The checkout's ABC.abc gives some kappa with no bound, hence only finitely many exceptions.
- Baker's explicit abc (c < (6/5) N (log N)^omega / omega!) implies, by Laishram-Shorey Theorem 1:
  c < N^(7/4) always, and c < N^(19/12) when N >= e^204.75. So c < e^359 N^(8/5) for all triples
  (if N < e^204.75 then c < N^(7/4) < e^358.4), i.e. the hypothesis with kappa = e^359 < 10^156.
  Hence Baker's explicit abc conjecture implies A274721.
- Known triples force kappa >= 1.69 (K >= 14), far below the allowed constant (check-output.txt).

Lean: A274721_abc.lean, namespace OMA.A274721.Conditional (`core`, `size`, `no_root`, `main_of_abc85`,
`abc85_of_bound`, `main_of_abc`). No gaps beyond the stated hypothesis.
