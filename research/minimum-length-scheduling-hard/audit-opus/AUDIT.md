SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

# Audit: minimum length scheduling is strongly NP-hard (first draft of the proof)

Source read: arXiv 2002.00586, problem (3a)-(3f) on p. 7, complexity section pp. 8-9, Lemmas 1-5. Status: **proved** for the scheduling problem the paper means; **proved with a gap I closed** for the program as literally written (text below).

## 1. Fidelity

- (3b) W tau_i log2(1 + k_i P_i) >= D_i; (3c) B_i + C_i sum_{j=0..N} a_ji tau_j + (C_i - P_i) tau_i >= 0; (3e) P_i <= Pmax; objective sum_{i=0..N} tau_i, so the initial wait tau_0 is counted. The proof uses exactly this, with W = Pmax = k_i = 1. Leftover energy has no use in the model. Zero slots do not occur because D_i >= 1.
- **What the paper means:** an order. It says TDMA, "slots allocated for the previously scheduled users", "a_ij takes value 1 if user i is scheduled before user j", and section IV indexes users by their position in the order. The author's proof covers this.
- **What the program says:** (3d) only says a_ij + a_ji = 1. Nothing forces transitivity, so cyclic choices are feasible, and **they can beat every order**. Exact example: N = 3, D_i = W = Pmax = k_i = 1, C_i = 1/4, B_i = 1/2. Let 1 precede 2, 2 precede 3, 3 precede 1. With tau_0 = 0 and tau_i = P_i = 1, each user has energy 1/2 + 1/4 (1 + 1) = 1, so length 3 is feasible, and 3 is the trivial lower bound. In a genuine order the first user would have energy 3/4 in a unit slot starting at 0, so either the slot is longer or there is a wait: the length exceeds 3 (best order: 3.5155). The author's proof says nothing about these choices, and the minimum over cyclic choices is a different quantity (5 of my random test instances had a strictly better cyclic choice).
- Two loose ends in the program: a_0i is never defined (it must be 1), and a_ii is a free binary in (3f). If a_ii = 1 were allowed, user i would count its own slot's harvest twice. I take a_ii = 0. (With a_ii = 1 allowed, B_i = p_i - C_i(Q - d_i + 2 p_i) repairs the proof with 30 A^2 in place of 23 A^2 below.)
- C_i is a free rational input here. In the paper it is a logistic function of physical parameters. Harmless, but the page must say it.

## 2. The author's proof, checked line by line

- Positivity: B_i >= 1 - 2eVQ = 1 - 1/(30VQ) > 0. All numbers are rationals with numerators and denominators polynomial in V, Q. Correct.
- Step 1: correct (a user's earliest finish time is nondecreasing in its start time).
- Step 2: the energy formula, E/s = 1 - 2z, and "shortest slot when u ln 2 = -s ln(1-z)" are correct. Lower bound: u >= La/(1 + LC) >= La - L^2 C a, L^2 = 6.70 <= 7. Upper bound: a <= 1/60, so 20a <= 1/3; m <= 3.09a; 2m^2 <= 20a^2; s z^2 <= m^2 needs s >= 1, true since p_i >= 1; 20L = 51.8 <= 52. All correct.
- Step 3: a_i <= A, sum a_i <= A, C_i <= eV <= A, X <= 6A, 6L <= 16, and 75/L <= 29. All correct, including V = 1, Q = 1 and d_i = 0.
- Threshold: replace L by a rational L0 with |L - L0| <= 1/(100(K+1)). Then Le(K + 1/2) moves by less than Le/60, and L0 has polynomially bounded size, so "strongly" is right.
- FPTAS claim: correct. The optimum is at most Q + 1 and the two cases differ by Le/30, an inverse polynomial in V and Q. An FPTAS with that precision runs in time polynomial in the unary size.
- Equal harvesting rates: w_i = 1 for all i gives C_i = e for all i. Correct, from NP-hardness of total tardiness.

## 3. The cited complexity results

Bibliographic data confirmed through Crossref: Lawler 1977 (Ann. Discrete Math. 1, 331-342, 10.1016/s0167-5060(08)70742-8); Lenstra, Rinnooy Kan, Brucker 1977 (same volume, 343-362, 10.1016/s0167-5060(08)70743-x); Du and Leung 1990, "Minimizing Total Tardiness on One Machine is NP-Hard", Math. Oper. Res. 15(3), 483-495, 10.1287/moor.15.3.483, whose title is the statement used. I could not open the two 1977 papers, so their exact wording is unconfirmed. **It is not needed**: here is a complete proof of the weighted statement.

> **Lemma 0.** Total weighted tardiness on one machine is strongly NP-hard.
> Take a 3-PARTITION instance: x_1, ..., x_{3n} with sum nb and b/4 < x_i < b/2. Make element jobs with p = w = x_i, d = 0, and jobs E_1, ..., E_{n-1} with p = 1, w = 2, d_k = k(b+1). In a given order let beta_k be the total size of the elements before E_k and let r_k be the number of E's up to and including E_k, so E_k completes at beta_k + r_k. The elements contribute sum x_i^2 + sum_{i<j} x_i x_j + sum_k (nb - beta_k), where the first two sums (call them S0) do not depend on the order. Put theta_k = max(0, beta_k + r_k - k(b+1)). Then beta_k <= k(b+1) - r_k + theta_k, and since sum_k r_k = sum_k k, the total cost is at least
> S0 + sum_k (nb - kb) - sum_k theta_k + 2 sum_k theta_k >= K := S0 + sum_k (n-k) b.
> Equality forces theta_k = 0 and beta_k + r_k = k(b+1) for all k. Completion times then increase with k, so r_k = k and beta_k = kb: the E's cut the elements into n consecutive groups of sum b. Conversely such a partition attains K. QED

## 4. Required fix: cover the program as written

Replace Steps 1 and 3 by the following, which handles orders and cyclic choices together. (Step 2 stays.)

> **Setting.** For a choice a = (a_ij) satisfying (3d), with a_ii = 0 and a_0i = 1, put q_i = sum_j a_ji p_j, T_i = max(0, Q - q_i - d_i) and T(a) = sum_i w_i T_i. If a comes from an order, T(a) is the total weighted tardiness of the reversed order.
>
> **Lemma 1.** The least length l(a) for the choice a satisfies |l(a) - Q - L e T(a)| <= 52 A^2 < Le/2, where A = eVQ.
>
> *Upper bound.* Let tau_0 = 0 and tau_i = p_i + u_i, where u_i is the shortest excess from Step 2 for starting time q_i. In (3c) user i has harvested for at least q_i before its slot, and more energy never hurts, so this is feasible. With a_i = C_i T_i we have a_i <= A and sum a_i <= A, so the length is at most Q + L e T(a) + 52 A^2.
>
> *Lower bound.* Take any feasible point. The cap gives tau_i = p_i + u_i with u_i >= 0. Let X = tau_0 + sum u_i. If X > 6A we are done, because L e T(a) <= LA. Otherwise user i's harvesting time t_i before its slot satisfies t_i <= q_i + X, so g_i = max(0, Q - d_i - t_i) >= T_i - X. Step 2 gives u_i >= L C_i g_i - 7 C_i (C_i g_i). Since eV <= A and C_i <= A, summing gives X >= L e T(a) - 6LA^2 - 7A^2 >= L e T(a) - 23 A^2.
>
> Finally A^2/(Le) = eV^2Q^2/L = 1/(60L) < 1/155, and 52/155 < 1/2. QED
>
> **Theorem.** (i) With a restricted to orders, MLSP is strongly NP-hard. If all users have the same harvesting rate it is still NP-hard. (ii) With a restricted only by (3d), as in the paper's program, MLSP is strongly NP-hard, even if all users have the same harvesting rate. In both cases W = Pmax = k_i = 1, and there is no FPTAS unless P = NP.
>
> *Proof of (i).* Lemma 1 with Lemma 0, or with Du and Leung 1990 when all w_i = 1.
>
> *Proof of (ii).* Reduce from this strongly NP-complete problem (3-PARTITION is a special case): can positive integers x_1, ..., x_m with sum S = nb be split into n sets of sum b? We may take n odd (otherwise add one element b and one set). Let M = S + 1. Jobs: elements with p = x_i, d = (n-1)M + S; n bins with p = M, d = M + M(n-1)/2 + b; all w = 1. In the reversed choice, job i completes at c_i = p_i + (total length of the jobs preceding it). We ask whether T(a) = 0 is possible.
> An element is on time exactly when at most n-1 bins precede it: with n bins, c_i >= nM + x_i > d_i; with at most n-1, c_i <= (n-1)M + S. A bin preceded by more than (n-1)/2 bins is late, since M > b. The average number of bins preceding a bin is (n-1)/2, so if all are on time each is preceded by exactly (n-1)/2 bins and by elements of total size at most b. Every element precedes at least one bin, and the total is S = nb, so every element precedes exactly one bin and each bin receives exactly b. Conversely, given a partition, take a regular tournament on the n bins (it exists for n odd), let each element precede only its own bin, and order the elements arbitrarily; nobody is late. By Lemma 1 the length is below Q + Le/2 exactly in the yes case. QED

Also:
- State the example in section 1, so readers see that the two readings differ.
- Replace "cited from memory" by the references above, and Lemma 0.
- State plainly: decision form with a rational threshold; membership in NP not claimed; the uncapped case (Pmax so large that it never binds), which is where the paper's own heuristic argument lives, is **open here**; C_i is a free input.
- Mention arXiv 2002.05525 (discrete rates, ordinary NP-hardness) and arXiv 1910.13239 (polynomial on-off version).

## 5. Tests (own code, 50 digits, slots bracketed by bisection)

- 250 reduced instances, 2 to 5 users, all orders: scaled excess minus weighted tardiness between -0.0014 and 0.0163 (allowed: 29/60). The best MLSP order was always a best tardiness order. Random waiting never helped.
- All cyclic choices for up to 4 users (fixed point of the slot equations, a feasible point): same range.
- Slot inequality on 4000 extreme inputs: (u - La)/(aA) between -6.70 and 8.81, against -7 and 52 allowed.
- Lemma 0: 120 random instances by exact dynamic programming (19 no, 101 yes), no error. Gadget in (ii): 85 instances with n = 3 by exhaustive search (57 no, 28 yes), no error.

## 6. Strength

A genuine answer to the stated conjecture, and stronger than asked (strong hardness, no FPTAS). Technique: scale the harvesting so small that the problem linearises to weighted tardiness. A scheduling specialist would find it **neat but routine**. The risk is novelty, not correctness: "slot shrinks with start time up to a job-dependent date" is a known scheduling model. Before calling the reduction new, read the 1999 and 2003 Cheng-Ding papers listed in the novelty audit. The conjecture itself was found open there.

## Not checked

Full texts of the 1977 papers and of Du-Leung; the journal version of the source; hardness of the uncapped problem. Crossref returned 429 late in the session and I stopped using it.
