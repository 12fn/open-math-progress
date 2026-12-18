# Pillai's conjecture (A076427, A053289) from abc

Hypothesis: the checkout's ABC.abc: for every eps > 0 only finitely many coprime triples a + b = c have
rad(abc)^(1+eps) < c. Take eps = 1/10; let M bound c over the exceptional triples.

Let u = x^a = y^b + n with x, y >= 1, a, b >= 2, n >= 1.
1. If a = b = 2: (x-y)(x+y) = n, so x <= n and u <= n^2.
2. Otherwise x^2 <= u, y^2 <= u and (x^3 <= u or y^3 <= u), so (xy)^6 <= u^5.
3. g = gcd(y^b, n) <= n; (A, B, C) = (y^b/g, n/g, u/g) is a pairwise coprime triple with A + B = C, and
   rad(ABC) divides x y n.
4. If the triple is exceptional, u = g C <= n M.
5. If not, C^10 <= rad^11 <= (x y n)^11, so u^60 <= n^60 C^60 <= n^126 ((xy)^6)^11 <= n^126 u^55 and u <= n^126.
So u <= M n + n^126 + n^2: finitely many pairs (u, v), and finitely many (x, y, p, q) with x, y, p, q >= 2.

Lean: A076427_abc.lean (`shape`, `bounded`, `a076427_of_abc`, `a053289_of_abc`);
A076427_ABC_verbatim.lean restates both with `type_of% @ABC.abc`. No gaps. The implication is classical.
