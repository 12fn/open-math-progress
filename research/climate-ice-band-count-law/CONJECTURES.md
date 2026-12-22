# Patterns and evidence

## Now proved

* The two sign-dependent scaled heights and the side of approach of the sea edge and area mean at the critical forcing (Conjecture 2 on the earlier page) follow from the turn map, arc integration and interval checks in [proof.md](proof.md) and [constants.py](constants.py).
* A single interval and one solution per prescribed high count and sign at each interior forcing are proved near the critical configuration. The scaled width has the same limit for either sign and the error for the even profiles is quadratic in the reciprocal count.
* Odd whole-continent counts come in reflected pairs and the equator is eventually icy in both at the critical forcing. This is proved by the central turn calculation. The [numerical check](shooting.txt) includes four such pairs.
* For small displacements the local ceiling grows inversely with the magnitude of the displacement. This is proved. The double-contact shooting examples use angular shift in radians.

## Open patterns

1. **Restricted census at 297.** [Conjecture 1 on the earlier page](../climate-equilibria-one-insolation/CONJECTURES.md) still has only its original finite and search evidence. The large-count proof does not give a neighborhood known to contain 297 or an index known to cover those counts.
2. **Signs of the next width term.** In the shooting table, $m$ times the even branch width lies below the limit for warm final land and above for icy final land. The predicted $O(m^{-2})$ scaled errors times $m^2$ appear to approach about $-3.94$ and $+1.88$ respectively. Evidence comes from even and odd hemisphere counts through 320, with certified contact separations for 40 and 41. The sign, existence of a next coefficient, and its dependence solely on final sign are conjectural here.
3. **Second central coefficients.** At $`Q_*`$ the scaled central error multiplied by $m^2$ appears positive and dependent on both central and final signs. For even $m$ the two values approach about 3.63 and 2.15 for warm and icy starts. For odd $m$ the values appear near 1.73 and 4.17. Evidence is the same table, with the four finite samples certified. The proof supplies boundedness of these quantities.
4. **Odd pair correction.** At $`Q_*`$ the magnitude of the scaled icy equatorial deviation appears to differ from its limit by about $`+3.80/N`$ for $`N\equiv1`$ and $`-3.80/N`$ for $`N\equiv3`$ modulo 4. Evidence is floating-point shooting through $`N=999`$. The proof gives the order bound only. (Corrected on 22 December 2026. The first version gave one sign for all odd $`N`$, because its four examples were all 1 modulo 4.)
5. **Forcing at angular double contact.** In the four examples with $N+2=41,81,161,321$ the forcing is below $`Q_*`$ and $`(N+1)^2(Q-Q_*)`$ is near $-14.43$. Evidence is floating-point shooting only. The interval intersection argument gives $`Q-Q_*=O(N^{-2})`$ for the cutoff but does not fix this coefficient.

No inference of stability, uniqueness at small counts or global uniqueness of the critical forcing is made from these data.
