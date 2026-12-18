# Triage: open statements vs. standard hypotheses (2026-12-18)

Verdict key: WRITTEN = reduction written and kernel-checked here; COMPLETE = H gives a full proof, not written;
REJECT = H does not give a complete proof (reason given). "N0" is the point from which the analytic argument
works; "finite check" is what is left below it.

## The six dead ends of today

| Problem | Hypothesis tried | Explicit N0 | Finite check | Verdict |
|---|---|---|---|---|
| A274721 (least k with max exponent of k^2+1 equal n) | abc with eps = 3/5 and an explicit constant kappa <= 10^1000000 (implied by Baker's explicit abc via Laishram-Shorey) | n > 105000000 | n <= 105000000, already kernel-checked in an earlier agent's file (included in A274721_abc.lean) | WRITTEN. Not provable from the non-effective abc of the checkout: that only gives "finitely many exceptions", which Ridout already gives unconditionally. |
| A277312 (k - lambda(k) = p) | RH / GRH | none | none | REJECT: lower-bound sieve at the sifting limit (parity barrier); no zero-free region changes that. |
| A268298 (a(N) = 1 iff N power of 3) | any | none | none | REJECT: non-vanishing of a signed sum of binomial coefficients; not a statement about primes or S-units. |
| A262954.R1.H2 (x^4 + T_y + z^2 representations, every n) | GRH | none | none | REJECT: needs prime factors of 8n+1-8x^4 in fixed classes mod 8 for every n; GRH gives averages over n only. |
| A275345.R1.H2 (distinct radii over partitions) | any | none | none | REJECT: irreducibility / root separation of a polynomial family; no arithmetic hypothesis applies. |
| A240886.R1.H2 (base-3 digit sums of primes) | GRH | about 3^70 at best | 2^31 < N < about 10^25 at least | REJECT: GRH errors sqrt(qN) log^3 N give the needed 2-6% only for N far beyond 10^25; enumerating primes there is infeasible. |

## Number-theory items from the queue and the checkout

| Problem | Hypothesis | Explicit N0 | Finite check | Verdict |
|---|---|---|---|---|
| A060199 (>= 4 primes in (n^3,(n+1)^3), all n >= 1; queue item oeis-a060199.R1.H2) | RH + Schoenfeld 1976 Thm 10 | n >= 9 (n^3 >= 599) | n = 1..8, in the Lean kernel | WRITTEN |
| Mills.lower_bound_of_RH (checkout: Mills' constant in (1.3063778838, 1.3063778839)) | RH + Schoenfeld | as above | primality of 2521008887 and three gap checks, in the kernel | WRITTEN |
| A101349 (at most one cube between consecutive primes) | RH + Schoenfeld | as above | none | COMPLETE, corollary of the cubes result (two cubes k^3 < (k+1)^3 between consecutive primes would leave (k^3,(k+1)^3) prime-free); not formalized. |
| A076427 (Pillai: finitely many pairs of perfect powers with difference n) | ABC.abc verbatim | none (finiteness) | none | WRITTEN |
| A053289 (Pillai, quadruple form) | ABC.abc verbatim | none | none | WRITTEN |
| mo-504376 (gaps between perfect powers tend to infinity) | ABC.abc | none | none | COMPLETE mathematically (same bound); not formalized (Nat.nth bookkeeping). |
| mo-338593 (pi(x)-Li(x)-(theta(x)-x) = O(sqrt x log^2 x)) | RH + Schoenfeld (theta, x >= 599; pi, x >= 2657) | x0 = 2657 | none | COMPLETE and trivial under RH (triangle inequality); the statement is equivalent to RH, so nothing new. Not written. |
| wp-de-bruijn-newman (Lambda = 0) | RH | none | none | COMPLETE and known (RH iff Lambda <= 0; Rodgers-Tao Lambda >= 0). Not formalizable today. |
| Cramer conditional_rh, Erdos 233 upper bound (checkout) | RH | none | none | COMPLETE and classical (Cramer 1920/1936); Lean needs the explicit formula, not attempted. |
| Erdos 393 variants.luca (checkout) | ABC.abc | none | none | Known (Luca 2002); marked as formally proved in the checkout. |
| A007491, A014085, A053001, A056927, A077766/7, A143224/5/6, A191858, A224363, A279931, A397263, arxiv-2511.05603 (Legendre and variants) | RH | none | none | REJECT: RH gives gaps O(sqrt p log p), Legendre needs 2 sqrt p. |
| A002620, A220492, A065382, A285786, A159802, A050216, A166678, A228098(ii) (intervals of length about c sqrt x) | RH | none | none | REJECT: same reason. |
| A058188, A124129, A127441, A189024, A189025, A220095 (prime in (x, x+sqrt x) or (x-2sqrt x, x]) | RH | none | none | REJECT: same reason. |
| A078508, A195100 (primes between n^1.5 and (n+1)^1.5) | RH | none | none | REJECT: interval length x^(1/3). |
| A143898, A194362 (least exponent log 1151/log 95) | RH | none | none | REJECT: interval length x^0.354. |
| A188542, A216266 (n^3 +- n), A217721, A275235 (Cramer-type) | RH | none | none | REJECT: far below sqrt x. |
| A274605 (no prime between consecutive perfect powers, last term) | RH | none | none | REJECT: contains Legendre. |
| A182134, A246781/2, A246810 (Firoozbakht-type) | RH | none | none | REJECT: Cramer-strength gaps. |
| A079296 (sqrt p_{n+1} - sqrt p_n -> 0) | RH | none | none | REJECT: RH gives O(log p) for that difference. |
| A035050, A057778 (k 2^n + 1 prime with k < 2^n) | GRH | none | none | REJECT, narrowly: GRH gives least prime = 1 mod q below (phi(q) log q)^2 (Lamzouri-Li-Soundararajan), which exceeds q^2 for n >= 3. |
| mo-425290 (least prime = 1 mod p^j below C q^(1+eps), stated under GRH) | GRH | none | none | REJECT: GRH gives exponent 2. |
| mo-324596 (prime character sum <= 2 sqrt p log p, p >= 10^9) | GRH | unknown | unknown | NOT DECIDED: right order of magnitude under GRH, but needs an explicit psi(x,chi) bound with a small constant; no published bound checked. |
| A063790, A091592, A187563, A071558, A204065, A230362, A237453, A261628 (twin primes / two simultaneous primes in short ranges) | GRH | none | none | REJECT: parity barrier. |
| mo-145084 (infinitely many Euclidean real quadratic fields) | GRH | none | none | REJECT: Weinberger reduces to class number one for infinitely many d, open under GRH. |
| mo-468771, A060355, A076445 (no three consecutive powerful numbers) | abc | none | none | REJECT: abc gives finitely many; "none" needs eps < 1/3 explicitly, where Baker/Laishram-Shorey needs N >= e^63727. |
| mo-403619 (no coprime a+b=c with average power >= 4 each) | explicit abc | none | infeasible | REJECT: needs c < rad^(4/3) with constant 1, false for known triples (quality 1.63); with a constant the leftover range is astronomically large. |
| mse-1348354 (Brocard n = 4, 5, 7 only) | abc | none | none | REJECT: abc gives finiteness only. |
| A117581, A145606, A181471 (stated as EffectiveABC -> values of smooth-neighbour sequences) | c < rad^2 | k < about 10^109 | 2^33 Pell equations | REJECT for now: finite check is days of bignum work and not kernel-checkable; the values are the published conditional data. |
| mo-500007 (non-Wieferich primes in every residue class) | abc | none | none | REJECT: known under abc only for p = 1 mod k (Graves-Murty). |
| A002587 (P(2^n+1) >= c n^2 infinitely often) | abc | none | none | REJECT: abc gives n^(2-eps) (Murty-Wong). |
| A010846 (Granville's refinement of abc) | abc | none | none | REJECT: stronger than abc. |
| A085152, A085153 (n, n+1 both 5- or 7-smooth: finite) | none needed | none | none | Unconditional (Stormer); out of scope here. |
| A240568 (n p_n > 2 sum p_i for n > 8) | none needed | - | - | Should be unconditional from explicit prime number theorem bounds; out of scope here. |

## Literature

- Prime between consecutive cubes under RH: Caldwell and Cheng, J. Integer Seq. 8 (2005), Lemma 5, from Schoenfeld,
  Math. Comp. 30 (1976), Theorem 10. Unconditionally only for n >= exp(exp(33.3)) (Dudek 2016), improved to
  exp(exp(32.537)) (Cully-Hugill), and checked for n^3 <= 1.649e40 (Johnston, Sorenson, Thomas, Webster, arXiv
  2601.15564). "At least four primes" (A060199) under RH was not found stated anywhere; it is the same argument
  with the count kept, so it is a routine strengthening, not a new idea.
- Mills' constant 1.3063778838... under RH: Caldwell and Cheng 2005. Known; the Lean proof is new.
- abc implies Pillai's conjecture: standard (see the Wikipedia article on Catalan's/Pillai's conjecture). Known; the
  Lean proof from the checkout's ABC.abc is new.
- A274721: the OEIS entry gives only a heuristic. No conditional result found. Baker's explicit abc conjecture and
  the bound used here: Laishram and Shorey, Acta Arith. 155 (2012), arXiv 1112.2461, Theorem 1 and its table
  (eps = 7/12: omega = 49, N_eps = e^204.75; and c < N^(7/4) always). The reduction of A274721 to explicit abc
  appears to be new.
