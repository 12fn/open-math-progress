# A060199 under RH: at least four primes strictly between n^3 and (n+1)^3, n >= 1

Hypotheses: RH, and Schoenfeld's Theorem 10 (6.2): under RH, |theta(x) - x| < sqrt(x) log(x)^2 / (8 pi) for x >= 599.

1. For real k >= 1, E(k) := sqrt(k^3) log(k^3)^2 / (8 pi) <= (39/50) k^2.
   Put u = k^(1/4). Then sqrt(k^3) = k u^2 and log(k^3) = 12 log u. From log y <= y/e: log(u)^2 <= u^2/e^2, so
   sqrt(k^3) log(k^3)^2 <= 144 k u^4 / e^2 = (144/e^2) k^2, and 144/(8 pi e^2) < 144/(8 * 3.14 * 7.38) < 0.78.
2. Let n >= 9, so n^3 >= 729 >= 599. By Schoenfeld at n^3 and (n+1)^3 and step 1,
   theta((n+1)^3) - theta(n^3) > 3n^2 + 3n + 1 - (39/50)(n^2 + (n+1)^2) > 9(n+1)   (n >= 9; at n = 9: 129.8 > 90).
3. theta((n+1)^3) - theta(n^3) is the sum of log p over primes n^3 < p <= (n+1)^3; (n+1)^3 is not prime, so the
   primes lie in the open interval. Each log p <= 3 log(n+1) <= 3(n+1). With at most 3 primes the sum would be
   <= 9(n+1), contradicting step 2.
4. n = 1..8: explicit primes 2,3,5,7; 11,13,17,19; 29,31,37,41; 67,71,73,79; 127,131,137,139; 223,227,229,233;
   347,349,353,359; 521,523,541,547.

Lean: A060199.lean (`err_cube_le`, `theta_sub`, `large`, `small`, `main_of_RH`). No gaps.
Corollaries not formalized: A101349 (at most one cube between consecutive primes).
