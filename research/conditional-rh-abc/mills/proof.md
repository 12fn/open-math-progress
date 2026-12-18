# Mills' constant under RH

Statement (checkout, Mills.lower_bound_of_RH): if A is the least real > 1 with floor(A^(3^n)) prime for all n >= 1,
then 1.3063778838 < A < 1.3063778839. Hypotheses: RH and Schoenfeld's theta bound, used only through
"every (n^3, (n+1)^3), n >= 1, contains a prime" (oeis-a060199).

Lower bound (no hypothesis): P_n = floor(A^(3^n)) is prime and P_{n+1} >= P_n^3. P_1 >= 2, so P_2 >= 11 (8, 9, 10
not prime), P_3 >= 1361 (no prime in 1331..1360), P_4 >= 2521008887 (none in 2521008881..2521008886), and
A^81 >= 2521008887 > 1.3063778838^81.
Upper bound: c_1 = 2, 11, 1361, 2521008887, then c_{k+1} a prime in (c_k^3, (c_k+1)^3). Since (c+1)^3 - 1 is
composite, c_{k+1} + 1 < (c_k+1)^3. u_k = c_k^(3^-k) increases, v_k = (c_k+1)^(3^-k) decreases, u_k <= v_m.
A0 = sup u_k satisfies c_k <= A0^(3^k) <= (c_{k+1}+1)^(1/3) < c_k + 1, so A0 is a Mills number, and
A0 <= 2521008888^(1/81) < 1.3063778839. Leastness gives A <= A0.

Lean: Mills.lean (`mem_Ioo_of_cubes`, `exists_isMills`, `cubes_of_RH`, `lower_bound_of_RH`). No gaps.
Not proved: existence of a least Mills number (`Mills.exists_least`); the theorem assumes `IsMinMills A` as the
checkout's statement does. Known result: Caldwell and Cheng 2005.
