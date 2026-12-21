# oeis-a274334

A274334: Numbers whose cube is the sum of 4 positive cubes.

[Left to Solve](https://lefttosolve.com/p/oeis-a274334) · [OEIS A274334](https://oeis.org/A274334)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T06:48:55Z
- Time spent · 149 min
- Outcome · capacity → released (gap)

**Approach.** Reduce the enumeration identity to representations of every integer at least 72; use multiplicative closure, finite exceptional products, and strong induction to isolate primes; certify bounded cases in the kernel; investigate affine, quadratic, conic-plane, paired-root, and polynomial constructions for the unbounded prime case.

**Where it broke.** The exact remaining hypothesis is: for every natural prime p with 1000000<p, there exist positive naturals w,x,y,z such that p^3=w^3+x^3+y^3+z^3. FourPositiveCubes.enumeration_iff_primes_above_1000000 proves this is equivalent to the full target. No construction or induction proves this hypothesis. The available positive polynomial families have restricted target values; seven_families_miss_progression gives a common congruence obstruction to seven quadratic targets.

**Salvage.** `FourPositiveCubes.enumeration_implies_all_terms`, `FourPositiveCubes.isTerm_mul`, `FourPositiveCubes.seven`, `FourPositiveCubes.exceptions_not_terms`, `FourPositiveCubes.terms_through_2000`, `FourPositiveCubes.terms_iff_through_2000`, `FourPositiveCubes.count_through_2000`, `FourPositiveCubes.enumeration_through_1979`, `FourPositiveCubes.exceptional_products`, `FourPositiveCubes.all_terms_of_large_primes`, `FourPositiveCubes.enumeration_of_large_primes`, `FourPositiveCubes.enumeration_iff_large_prime_case`, `FourPositiveCubes.nonterm_has_prime_at_most`, `FourPositiveCubes.minimal_nonterm_is_prime`, `FourPositiveCubes.nonterm_has_prime_above`, `FourPositiveCubes.all_terms_up_to`, `FourPositiveCubes.classification_up_to`, `FourPositiveCubes.count_up_to`, `FourPositiveCubes.enumeration_up_to`, `FourPositiveCubes.enumeration_iff_primes_above`, `FourPositiveCubes.primes_through_1000000`, `FourPositiveCubes.classification_through_1000000`, `FourPositiveCubes.enumeration_through_999979`, `FourPositiveCubes.enumeration_iff_primes_above_1000000`, `FourPositiveCubes.affine_rigidity`, `FourPositiveCubes.sum_affine_cube`, `FourPositiveCubes.affine_moments`, `FourPositiveCubes.affine_nonnegative_rigidity`, `FourPositiveCubes.no_primitive_affine_family`, `FourPositiveCubes.no_primitive_nonnegative_affine`, `FourPositiveCubes.cube_injective_mod_prime`, `FourPositiveCubes.divides_sum_of_divides_sum_cubes`, `FourPositiveCubes.no_complementary_pair`, `FourPositiveCubes.no_equal_pair_sums`, `FourPositiveCubes.plane_exclusion`, `FourPositiveCubes.no_integer_plane_101`, `FourPositiveCubes.plane_discriminant_square`, `FourPositiveCubes.integer_plane_discriminant`, `FourPositiveCubes.quadratic_identity`, `FourPositiveCubes.quadratic_terms`, `FourPositiveCubes.identity_7_5`, `FourPositiveCubes.identity_25_7`, `FourPositiveCubes.identity_49_47`, `FourPositiveCubes.positive_family_7_5`, `FourPositiveCubes.positive_family_25_7`, `FourPositiveCubes.positive_family_49_47`, `FourPositiveCubes.constant_coefficient_residual`, `FourPositiveCubes.pell_extension_constant_obstruction`, `FourPositiveCubes.quadratic_primary_rigidity`, `FourPositiveCubes.no_monic_quadratic_with_three_affine`, `FourPositiveCubes.norm_three_identity`, `FourPositiveCubes.norm_three_sector`, `FourPositiveCubes.quadratic_mod_obstruction`, `FourPositiveCubes.six_families_miss_progression`, `FourPositiveCubes.sector_two_mod521`, `FourPositiveCubes.seven_families_miss_progression`, `FourPositiveCubes.not_in_seven_families`, `FourPositiveCubes.seven_coverage_counterexample`, `FourPositiveCubes.arbitrarily_large_primes_outside_seven`, `FourPositiveCubes.not_eventually_seven_coverage`, `FourPositiveCubes.sixth_powers`, `FourPositiveCubes.sixth_power_divisor`, `FourPositiveCubes.nonterm_sixth_power_free`, `FourPositiveCubes.higher_powers`, `FourPositiveCubes.positive_sum_cube_strict`, `FourPositiveCubes.no_positive_decomposition_with_equal_total`, `FourPositiveCubes.roots_total_bounds`, `FourPositiveCubes.cube_mod_three`, `FourPositiveCubes.roots_total_mod_three`, `FourPositiveCubes.no_double_total_for_prime`, `FourPositiveCubes.term_201661`, `FourPositiveCubes.prime_201661`, `FourPositiveCubes.obstruction_residue_201661`, `FourPositiveCubes.cubic_target_identity`, `FourPositiveCubes.cubic_target_isTerm`

**Closeness (self-estimate).** The exact classification for 0<=k<=1000000, the enumeration identity for 51<=n<=999979, exceptional-factor products, and the reduction to primes greater than 1000000 are proved. Several infinite positive families and precise obstructions are proved. The unbounded prime-representation assertion remains unproved.

**Recorded Lean result.** The target check reports REJECTED: lint: forbidden: 'sorry'. The target remains unproved. The salvaged declarations elaborate without errors; the axiom audit reports only propext, Classical.choice, and Quot.sound.

**Dead-end summary.**

DEAD END: The universal prime-representation step remains unproved.

Lean proves the exact exceptional set
{0,1,2,3,4,5,6,8,9,10,11,15,16,17,19,22,27,29,47,58,61,71}
through 1000000, and a(n)=n+21 for 51<=n<=999979. Multiplicative closure,
finite exceptional products, strong induction, and counting prove that
the full target is equivalent to every prime p>1000000 having p^3 equal
to four positive cubes. That last assertion has no proof here.

The salvaged infinite families include the positive sectors of several
quadratic identities and every sixth power b^6 for b>=2, together with
all positive multiples of those powers. The affine-rigidity lemmas
exclude primitive affine constructions. Complementary pairs fail for
primes p=2 mod 3; equal pair sums fail for every prime p>3. The
integer-plane ansatz fails at 101, with a kernel-checked exclusion.

Seven quadratic target forms all miss k=204329 mod 367305. The prime
204329 is nevertheless a term, with witness (803,1521,4949,204328).
Dirichlet’s theorem gives arbitrarily large primes outside these forms.
Thus these formulas cannot cover the remaining prime cases. The
additional norm-three sector and sixth-power construction do not
remove the universal prime gap. Bounded identity searches and the
available almost-all, signed-cube, and five-cube results do not supply it.

salvage.lean and its certificate imports are kernel checked. The axiom
audit uses only propext, Classical.choice, and Quot.sound. The original
target still contains sorry and its check is rejected. No counterexample
to the target or implication to an independent well-known open problem
was established. See proof.md for the informal arguments and precise
limits of the approaches, and failure.json for the declaration list.

A final three-parameter identity gives N=u*t^2-9*u^3+12*v^3
as a target; cubic_target_isTerm proves the positive specializations.
No integral-solvability argument covers arbitrary primes with this
identity, so the same universal prime gap remains.

**Logged details.**

- 2026-12-09T06:49:17Z · released · 149m

**Lean files.** [`Affine.lean`](lean/Affine.lean), [`ArithmeticCertificates.lean`](lean/ArithmeticCertificates.lean), [`Bounded.lean`](lean/Bounded.lean), [`CertificateCore.lean`](lean/CertificateCore.lean), [`Complementary.lean`](lean/Complementary.lean), [`Counting.lean`](lean/Counting.lean), [`CubicFamily.lean`](lean/CubicFamily.lean), [`DirichletAudit.lean`](lean/DirichletAudit.lean), [`Discriminant.lean`](lean/Discriminant.lean), [`EqualPairs.lean`](lean/EqualPairs.lean), [`Exceptions.lean`](lean/Exceptions.lean), [`FamilyObstruction.lean`](lean/FamilyObstruction.lean), [`Finite.lean`](lean/Finite.lean), [`MoreFamilies.lean`](lean/MoreFamilies.lean), [`PrimeExtra000.lean`](lean/PrimeExtra000.lean), [`PrimeExtra001.lean`](lean/PrimeExtra001.lean), [`PrimeExtra002.lean`](lean/PrimeExtra002.lean), [`PrimeExtra003.lean`](lean/PrimeExtra003.lean), [`PrimeExtra004.lean`](lean/PrimeExtra004.lean), [`PrimeExtra005.lean`](lean/PrimeExtra005.lean), [`PrimeExtra006.lean`](lean/PrimeExtra006.lean), [`PrimeExtra007.lean`](lean/PrimeExtra007.lean), [`PrimeExtra008.lean`](lean/PrimeExtra008.lean), [`PrimeExtra009.lean`](lean/PrimeExtra009.lean), [`PrimeExtra010.lean`](lean/PrimeExtra010.lean), [`PrimeExtra011.lean`](lean/PrimeExtra011.lean), [`PrimeExtra012.lean`](lean/PrimeExtra012.lean), [`PrimeExtra013.lean`](lean/PrimeExtra013.lean), [`PrimeExtra014.lean`](lean/PrimeExtra014.lean), [`PrimeExtra015.lean`](lean/PrimeExtra015.lean), [`PrimeExtra016.lean`](lean/PrimeExtra016.lean), [`PrimeExtra017.lean`](lean/PrimeExtra017.lean), [`PrimeExtra018.lean`](lean/PrimeExtra018.lean), [`PrimeExtra019.lean`](lean/PrimeExtra019.lean), [`PrimeExtra020.lean`](lean/PrimeExtra020.lean), [`PrimeExtra021.lean`](lean/PrimeExtra021.lean), [`PrimeExtra022.lean`](lean/PrimeExtra022.lean), [`PrimeExtra023.lean`](lean/PrimeExtra023.lean), [`PrimeExtra024.lean`](lean/PrimeExtra024.lean), [`PrimeExtra025.lean`](lean/PrimeExtra025.lean), [`PrimeExtra026.lean`](lean/PrimeExtra026.lean), [`PrimeExtra027.lean`](lean/PrimeExtra027.lean), [`PrimeExtra028.lean`](lean/PrimeExtra028.lean), [`PrimeExtra029.lean`](lean/PrimeExtra029.lean), [`PrimeExtra030.lean`](lean/PrimeExtra030.lean), [`PrimeExtra031.lean`](lean/PrimeExtra031.lean), [`PrimeExtra032.lean`](lean/PrimeExtra032.lean), [`PrimeExtra033.lean`](lean/PrimeExtra033.lean), [`PrimeExtra034.lean`](lean/PrimeExtra034.lean), [`PrimeExtra035.lean`](lean/PrimeExtra035.lean), [`PrimeExtra036.lean`](lean/PrimeExtra036.lean), [`PrimeExtra037.lean`](lean/PrimeExtra037.lean), [`PrimeExtra038.lean`](lean/PrimeExtra038.lean), [`PrimeExtra039.lean`](lean/PrimeExtra039.lean), [`PrimeExtra040.lean`](lean/PrimeExtra040.lean), [`PrimeExtra041.lean`](lean/PrimeExtra041.lean), [`PrimeExtra042.lean`](lean/PrimeExtra042.lean), [`PrimeExtra043.lean`](lean/PrimeExtra043.lean), [`PrimeExtra044.lean`](lean/PrimeExtra044.lean), [`PrimeExtra045.lean`](lean/PrimeExtra045.lean), [`PrimeExtra046.lean`](lean/PrimeExtra046.lean), [`PrimeExtra047.lean`](lean/PrimeExtra047.lean), [`PrimeExtra048.lean`](lean/PrimeExtra048.lean), [`PrimeExtra049.lean`](lean/PrimeExtra049.lean), [`PrimeExtra050.lean`](lean/PrimeExtra050.lean), [`PrimeExtra051.lean`](lean/PrimeExtra051.lean), [`PrimeExtra052.lean`](lean/PrimeExtra052.lean), [`PrimeExtra053.lean`](lean/PrimeExtra053.lean), [`PrimeExtra054.lean`](lean/PrimeExtra054.lean), [`PrimeExtra055.lean`](lean/PrimeExtra055.lean), [`PrimeExtra056.lean`](lean/PrimeExtra056.lean), [`PrimeExtra057.lean`](lean/PrimeExtra057.lean), [`PrimeExtra058.lean`](lean/PrimeExtra058.lean), [`PrimeExtra059.lean`](lean/PrimeExtra059.lean), [`PrimeExtra060.lean`](lean/PrimeExtra060.lean), [`PrimeExtra061.lean`](lean/PrimeExtra061.lean), [`PrimeExtra062.lean`](lean/PrimeExtra062.lean), [`PrimeExtra063.lean`](lean/PrimeExtra063.lean), [`PrimeExtra064.lean`](lean/PrimeExtra064.lean), [`PrimeExtra065.lean`](lean/PrimeExtra065.lean), [`PrimeExtra066.lean`](lean/PrimeExtra066.lean), [`PrimeExtra067.lean`](lean/PrimeExtra067.lean), [`PrimeExtra068.lean`](lean/PrimeExtra068.lean), [`PrimeExtra069.lean`](lean/PrimeExtra069.lean), [`PrimeExtra070.lean`](lean/PrimeExtra070.lean), [`PrimeExtra071.lean`](lean/PrimeExtra071.lean), [`PrimeExtra072.lean`](lean/PrimeExtra072.lean), [`PrimeExtra073.lean`](lean/PrimeExtra073.lean), [`PrimeExtra074.lean`](lean/PrimeExtra074.lean), [`PrimeExtra075.lean`](lean/PrimeExtra075.lean), [`PrimeExtra076.lean`](lean/PrimeExtra076.lean), [`PrimeExtra077.lean`](lean/PrimeExtra077.lean), [`PrimeExtra078.lean`](lean/PrimeExtra078.lean), [`PrimeExtra079.lean`](lean/PrimeExtra079.lean), [`PrimeExtra080.lean`](lean/PrimeExtra080.lean), [`PrimeExtra081.lean`](lean/PrimeExtra081.lean), [`PrimeExtra082.lean`](lean/PrimeExtra082.lean), [`PrimeExtra083.lean`](lean/PrimeExtra083.lean), [`PrimeExtra084.lean`](lean/PrimeExtra084.lean), [`PrimeExtra085.lean`](lean/PrimeExtra085.lean), [`PrimeExtra086.lean`](lean/PrimeExtra086.lean), [`PrimeExtra087.lean`](lean/PrimeExtra087.lean), [`PrimeExtra088.lean`](lean/PrimeExtra088.lean), [`PrimeExtra089.lean`](lean/PrimeExtra089.lean), [`PrimeExtra090.lean`](lean/PrimeExtra090.lean), [`PrimeExtra091.lean`](lean/PrimeExtra091.lean), [`PrimeExtra092.lean`](lean/PrimeExtra092.lean), [`PrimeExtra093.lean`](lean/PrimeExtra093.lean), [`PrimeExtra094.lean`](lean/PrimeExtra094.lean), [`PrimeExtra095.lean`](lean/PrimeExtra095.lean), [`PrimeExtra096.lean`](lean/PrimeExtra096.lean), [`PrimeExtra097.lean`](lean/PrimeExtra097.lean), [`PrimeExtra098.lean`](lean/PrimeExtra098.lean), [`PrimeExtra099.lean`](lean/PrimeExtra099.lean), [`PrimeExtra100.lean`](lean/PrimeExtra100.lean), [`PrimeExtra101.lean`](lean/PrimeExtra101.lean), [`PrimeExtra102.lean`](lean/PrimeExtra102.lean), [`PrimeExtra103.lean`](lean/PrimeExtra103.lean), [`PrimeExtra104.lean`](lean/PrimeExtra104.lean), [`PrimeExtra105.lean`](lean/PrimeExtra105.lean), [`PrimeExtra106.lean`](lean/PrimeExtra106.lean), [`PrimeExtra107.lean`](lean/PrimeExtra107.lean), [`PrimeExtra108.lean`](lean/PrimeExtra108.lean), [`PrimeExtra109.lean`](lean/PrimeExtra109.lean), [`PrimeExtra110.lean`](lean/PrimeExtra110.lean), [`PrimeExtra111.lean`](lean/PrimeExtra111.lean), [`PrimeExtra112.lean`](lean/PrimeExtra112.lean), [`PrimeExtra113.lean`](lean/PrimeExtra113.lean), [`PrimeExtra114.lean`](lean/PrimeExtra114.lean), [`PrimeExtra115.lean`](lean/PrimeExtra115.lean), [`PrimeExtra116.lean`](lean/PrimeExtra116.lean), [`PrimeExtra117.lean`](lean/PrimeExtra117.lean), [`PrimeExtra118.lean`](lean/PrimeExtra118.lean), [`PrimeExtra119.lean`](lean/PrimeExtra119.lean), [`PrimeExtra120.lean`](lean/PrimeExtra120.lean), [`PrimeExtra121.lean`](lean/PrimeExtra121.lean), [`PrimeExtra122.lean`](lean/PrimeExtra122.lean), [`PrimeExtra123.lean`](lean/PrimeExtra123.lean), [`PrimeExtra124.lean`](lean/PrimeExtra124.lean), [`PrimeExtra125.lean`](lean/PrimeExtra125.lean), [`PrimeExtra126.lean`](lean/PrimeExtra126.lean), [`PrimeExtra127.lean`](lean/PrimeExtra127.lean), [`PrimeExtra128.lean`](lean/PrimeExtra128.lean), [`PrimeExtra129.lean`](lean/PrimeExtra129.lean), [`PrimeExtra130.lean`](lean/PrimeExtra130.lean), [`PrimeExtra131.lean`](lean/PrimeExtra131.lean), [`PrimeExtra132.lean`](lean/PrimeExtra132.lean), [`PrimeExtra133.lean`](lean/PrimeExtra133.lean), [`PrimeExtra134.lean`](lean/PrimeExtra134.lean), [`PrimeExtra135.lean`](lean/PrimeExtra135.lean), [`PrimeExtra136.lean`](lean/PrimeExtra136.lean), [`PrimeExtra137.lean`](lean/PrimeExtra137.lean), [`PrimeExtra138.lean`](lean/PrimeExtra138.lean), [`PrimeExtra139.lean`](lean/PrimeExtra139.lean), [`PrimeExtra140.lean`](lean/PrimeExtra140.lean), [`PrimeExtra141.lean`](lean/PrimeExtra141.lean), [`PrimeExtra142.lean`](lean/PrimeExtra142.lean), [`PrimeExtra143.lean`](lean/PrimeExtra143.lean), [`PrimeExtra144.lean`](lean/PrimeExtra144.lean), [`PrimeExtra145.lean`](lean/PrimeExtra145.lean), [`PrimeExtra146.lean`](lean/PrimeExtra146.lean), [`PrimeExtra147.lean`](lean/PrimeExtra147.lean), [`PrimeExtra148.lean`](lean/PrimeExtra148.lean), [`PrimeExtra149.lean`](lean/PrimeExtra149.lean), [`PrimeExtra150.lean`](lean/PrimeExtra150.lean), [`PrimeExtra151.lean`](lean/PrimeExtra151.lean), [`PrimeExtra152.lean`](lean/PrimeExtra152.lean), [`PrimeExtra153.lean`](lean/PrimeExtra153.lean), [`PrimeExtra154.lean`](lean/PrimeExtra154.lean), [`PrimeExtra155.lean`](lean/PrimeExtra155.lean), [`PrimeExtra156.lean`](lean/PrimeExtra156.lean), [`PrimeExtra157.lean`](lean/PrimeExtra157.lean), [`PrimeExtra158.lean`](lean/PrimeExtra158.lean), [`PrimeExtra159.lean`](lean/PrimeExtra159.lean), [`PrimeRange000.lean`](lean/PrimeRange000.lean), [`PrimeRange001.lean`](lean/PrimeRange001.lean), [`PrimeRange002.lean`](lean/PrimeRange002.lean), [`PrimeRange003.lean`](lean/PrimeRange003.lean), [`PrimeRange004.lean`](lean/PrimeRange004.lean), [`PrimeRange005.lean`](lean/PrimeRange005.lean), [`PrimeRange006.lean`](lean/PrimeRange006.lean), [`PrimeRange007.lean`](lean/PrimeRange007.lean), [`PrimeRange008.lean`](lean/PrimeRange008.lean), [`PrimeRange009.lean`](lean/PrimeRange009.lean), [`PrimeRange010.lean`](lean/PrimeRange010.lean), [`PrimeRange011.lean`](lean/PrimeRange011.lean), [`PrimeRange012.lean`](lean/PrimeRange012.lean), [`PrimeRange013.lean`](lean/PrimeRange013.lean), [`PrimeRange014.lean`](lean/PrimeRange014.lean), [`PrimeRange015.lean`](lean/PrimeRange015.lean), [`PrimeRange016.lean`](lean/PrimeRange016.lean), [`PrimeRange017.lean`](lean/PrimeRange017.lean), [`PrimeRange018.lean`](lean/PrimeRange018.lean), [`PrimeRange019.lean`](lean/PrimeRange019.lean), [`PrimeRange020.lean`](lean/PrimeRange020.lean), [`PrimeRange021.lean`](lean/PrimeRange021.lean), [`PrimeRange022.lean`](lean/PrimeRange022.lean), [`PrimeRange023.lean`](lean/PrimeRange023.lean), [`PrimeRange024.lean`](lean/PrimeRange024.lean), [`PrimeRange025.lean`](lean/PrimeRange025.lean), [`PrimeRange026.lean`](lean/PrimeRange026.lean), [`PrimeRange027.lean`](lean/PrimeRange027.lean), [`PrimeRange028.lean`](lean/PrimeRange028.lean), [`PrimeRange029.lean`](lean/PrimeRange029.lean), [`PrimeRange030.lean`](lean/PrimeRange030.lean), [`PrimeRange031.lean`](lean/PrimeRange031.lean), [`PrimeRange032.lean`](lean/PrimeRange032.lean), [`PrimeRange033.lean`](lean/PrimeRange033.lean), [`PrimeRange034.lean`](lean/PrimeRange034.lean), [`PrimeRange035.lean`](lean/PrimeRange035.lean), [`PrimeRange036.lean`](lean/PrimeRange036.lean), [`PrimeRange037.lean`](lean/PrimeRange037.lean), [`PrimeRange038.lean`](lean/PrimeRange038.lean), [`PrimeRange039.lean`](lean/PrimeRange039.lean), [`PublicAudit.lean`](lean/PublicAudit.lean), [`Quadratic.lean`](lean/Quadratic.lean), [`QuadraticAxis.lean`](lean/QuadraticAxis.lean), [`RangeTest.lean`](lean/RangeTest.lean), [`Reduction.lean`](lean/Reduction.lean), [`Restricted.lean`](lean/Restricted.lean), [`RootBounds.lean`](lean/RootBounds.lean), [`Scratch.lean`](lean/Scratch.lean), [`SixthPowers.lean`](lean/SixthPowers.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Affine.lean`](lean/Affine.lean)

**verified (not standalone, imports `Scratch.lean`).**

- `FourPositiveCubes.sum_affine_cube` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.sum_affine_cube.{u_1} {ι : Type u_1} [Fintype ι] (u v : ι → ℝ) (t : ℝ) :
  ∑ i, (u i * t + v i) ^ 3 =
    t ^ 3 * ∑ i, u i ^ 3 + 3 * t ^ 2 * ∑ i, u i ^ 2 * v i + 3 * t * ∑ i, u i * v i ^ 2 + ∑ i, v i ^ 3
```

- `FourPositiveCubes.affine_moments` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.affine_moments.{u_1} {ι : Type u_1} [Fintype ι] (u v : ι → ℝ) (m r : ℝ)
  (h : ∀ (t : ℝ), (m * t + r) ^ 3 = ∑ i, (u i * t + v i) ^ 3) :
  ∑ i, u i ^ 3 = m ^ 3 ∧ ∑ i, u i ^ 2 * v i = m ^ 2 * r ∧ ∑ i, u i * v i ^ 2 = m * r ^ 2 ∧ ∑ i, v i ^ 3 = r ^ 3
```

- `FourPositiveCubes.affine_nonnegative_rigidity` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.affine_nonnegative_rigidity.{u_1} {ι : Type u_1} [Fintype ι] (u v : ι → ℝ) (m r : ℝ) (hm : 0 < m)
  (hu : ∀ (i : ι), 0 ≤ u i) (hv : ∀ (i : ι), u i = 0 → 0 ≤ v i)
  (h : ∀ (t : ℝ), (m * t + r) ^ 3 = ∑ i, (u i * t + v i) ^ 3) (i : ι) : m * v i = r * u i
```

- `FourPositiveCubes.no_primitive_affine_family` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.no_primitive_affine_family (u v : Fin 4 → ℕ) (m r : ℕ) (hm : 0 < m) (hcop : m.Coprime r)
  (hu : ∀ (i : Fin 4), 0 < u i) : ¬∀ (t : ℝ), (↑m * t + ↑r) ^ 3 = ∑ i, (↑(u i) * t + ↑(v i)) ^ 3
```

- `FourPositiveCubes.no_primitive_nonnegative_affine` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.no_primitive_nonnegative_affine (u v : Fin 4 → ℕ) (m r : ℕ) (hm : 0 < m) (hcop : m.Coprime r) (T : ℝ)
  (hpos : ∀ (i : Fin 4), 0 < ↑(u i) * T + ↑(v i)) : ¬∀ (t : ℝ), (↑m * t + ↑r) ^ 3 = ∑ i, (↑(u i) * t + ↑(v i)) ^ 3
```

### [`ArithmeticCertificates.lean`](lean/ArithmeticCertificates.lean)

**verified.**

- `FourCubeCertificates.primeCertificate_sound` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.primeCertificate_sound {k : ℕ} {v : ℕ × ℕ × ℕ × ℕ} (hv : FourCubeCertificates.PrimeCertificate k v)
  (hp : Nat.Prime k) : FourCubeCertificates.HasCubes k
```

### [`Bounded.lean`](lean/Bounded.lean)

**verified (not standalone, imports `Reduction.lean`).**

- `FourPositiveCubes.all_terms_up_to` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.all_terms_up_to (B : ℕ) (H : ∀ (p : ℕ), Nat.Prime p → 2000 < p → p ≤ B → FourPositiveCubes.IsTerm p)
  (k : ℕ) : 72 ≤ k → k ≤ B → FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.classification_up_to` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.classification_up_to (B : ℕ)
  (H : ∀ (p : ℕ), Nat.Prime p → 2000 < p → p ≤ B → FourPositiveCubes.IsTerm p) (k : ℕ) (hk : k ≤ B) :
  FourPositiveCubes.IsTerm k ↔ k ∉ FourPositiveCubes.exceptions
```

- `FourPositiveCubes.count_up_to` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.count_up_to (B : ℕ) (H : ∀ (p : ℕ), Nat.Prime p → 2000 < p → p ≤ B → FourPositiveCubes.IsTerm p)
  (k : ℕ) (hk : 72 ≤ k) (hB : k ≤ B + 1) : Nat.count FourPositiveCubes.IsTerm k = k - 22
```

- `FourPositiveCubes.enumeration_up_to` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.enumeration_up_to (B : ℕ) (H : ∀ (p : ℕ), Nat.Prime p → 2000 < p → p ≤ B → FourPositiveCubes.IsTerm p)
  (n : ℕ) (hn : 50 < n) (hB : n + 21 ≤ B) : FourPositiveCubes.a n = n + 21
```

- `FourPositiveCubes.enumeration_iff_primes_above` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.enumeration_iff_primes_above (B : ℕ)
  (H : ∀ (p : ℕ), Nat.Prime p → 2000 < p → p ≤ B → FourPositiveCubes.IsTerm p) :
  (∀ (n : ℕ), 50 < n → FourPositiveCubes.a n = n + 21) ↔
    ∀ (p : ℕ), Nat.Prime p → 2000 < p → B < p → FourPositiveCubes.IsTerm p
```

- `FourPositiveCubes.nonterm_has_prime_at_most` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.nonterm_has_prime_at_most (k : ℕ) (hk : 72 ≤ k) (hn : ¬FourPositiveCubes.IsTerm k) :
  ∃ p, Nat.Prime p ∧ 2000 < p ∧ p ≤ k ∧ ¬FourPositiveCubes.IsTerm p
```

- `FourPositiveCubes.minimal_nonterm_is_prime` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.minimal_nonterm_is_prime (k : ℕ) (hk : 72 ≤ k) (hn : ¬FourPositiveCubes.IsTerm k)
  (hsmall : ∀ (j : ℕ), 72 ≤ j → j < k → FourPositiveCubes.IsTerm j) : Nat.Prime k
```

- `FourPositiveCubes.nonterm_has_prime_above` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.nonterm_has_prime_above (B : ℕ)
  (H : ∀ (p : ℕ), Nat.Prime p → 2000 < p → p ≤ B → FourPositiveCubes.IsTerm p) (k : ℕ) (hk : 72 ≤ k)
  (hn : ¬FourPositiveCubes.IsTerm k) : ∃ p, Nat.Prime p ∧ B < p ∧ p ≤ k ∧ ¬FourPositiveCubes.IsTerm p
```

### [`CertificateCore.lean`](lean/CertificateCore.lean)

**verified (not standalone, imports `Scratch.lean`).**

- `FourPositiveCubes.primeCertificate_sound` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.primeCertificate_sound {k : ℕ} {v : ℕ × ℕ × ℕ × ℕ} (hv : FourPositiveCubes.PrimeCertificate k v)
  (hp : Nat.Prime k) : FourPositiveCubes.IsTerm k
```

### [`Complementary.lean`](lean/Complementary.lean)

**verified (not standalone, imports `Scratch.lean`).**

- `FourPositiveCubes.cube_injective_mod_prime` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.cube_injective_mod_prime {p : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 2) :
  Function.Injective fun x => x ^ 3
```

- `FourPositiveCubes.divides_sum_of_divides_sum_cubes` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.divides_sum_of_divides_sum_cubes {p x y : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 2)
  (h : p ∣ x ^ 3 + y ^ 3) : p ∣ x + y
```

- `FourPositiveCubes.no_complementary_pair` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.no_complementary_pair {p w x y z : ℕ} (hp : Nat.Prime p) (h3 : p % 3 = 2) (hw : 0 < w) (hx : 0 < x)
  (hy : 0 < y) (hz : 0 < z) (hc : p ^ 3 = w ^ 3 + x ^ 3 + y ^ 3 + z ^ 3) : w + z ≠ p
```

### [`Counting.lean`](lean/Counting.lean)

**verified (not standalone, imports `Finite.lean`).**

- `FourPositiveCubes.count_through_2000` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.count_through_2000 (k : ℕ) (hk : 72 ≤ k) (hK : k ≤ 2001) :
  Nat.count FourPositiveCubes.IsTerm k = k - 22
```

- `FourPositiveCubes.enumeration_through_1979` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.enumeration_through_1979 (n : ℕ) (hn : 50 < n) (hN : n ≤ 1979) : FourPositiveCubes.a n = n + 21
```

### [`CubicFamily.lean`](lean/CubicFamily.lean)

**verified (not standalone, imports `Scratch.lean`).**

- `FourPositiveCubes.cubic_target_identity` · line 4 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.cubic_target_identity (u v t : ℤ) :
  (u * t ^ 2 - 9 * u ^ 3 + 12 * v ^ 3) ^ 3 =
    (u * t ^ 2 - 9 * u ^ 3 - 12 * v ^ 3) ^ 3 + (u * t ^ 2 + 12 * u ^ 2 * t + 27 * u ^ 3 + 12 * v ^ 3) ^ 3 +
        (-u * t ^ 2 - 12 * u ^ 2 * t - 27 * u ^ 3 + 12 * v ^ 3) ^ 3 +
      (-12 * u * v * t - 36 * u ^ 2 * v) ^ 3
```

- `FourPositiveCubes.cubic_target_isTerm` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.cubic_target_isTerm (u v t : ℤ) (hN : 0 ≤ u * t ^ 2 - 9 * u ^ 3 + 12 * v ^ 3)
  (hW : 0 < u * t ^ 2 - 9 * u ^ 3 - 12 * v ^ 3) (hX : 0 < u * t ^ 2 + 12 * u ^ 2 * t + 27 * u ^ 3 + 12 * v ^ 3)
  (hY : 0 < -u * t ^ 2 - 12 * u ^ 2 * t - 27 * u ^ 3 + 12 * v ^ 3) (hZ : 0 < -12 * u * v * t - 36 * u ^ 2 * v) :
  FourPositiveCubes.IsTerm (u * t ^ 2 - 9 * u ^ 3 + 12 * v ^ 3).toNat
```

### [`DirichletAudit.lean`](lean/DirichletAudit.lean)

**verified (not standalone, imports `FamilyObstruction.lean`).**

No named theorems or lemmas found.

### [`Discriminant.lean`](lean/Discriminant.lean)

**verified (not standalone, imports `Scratch.lean`).**

- `FourPositiveCubes.plane_discriminant_square` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.plane_discriminant_square.{u_1} {K : Type u_1} [Field K] (a b w x y z : K) (hw : w ≠ 0)
  (hc : w ^ 3 + x ^ 3 + y ^ 3 + z ^ 3 = 0) (hxy : x + y = b * w) (hzw : z + a * w = 0) :
  ∃ t, t ^ 2 = 3 * b * (4 * a ^ 3 - b ^ 3 - 4)
```

- `FourPositiveCubes.integer_plane_discriminant` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.integer_plane_discriminant {p w x y z a b : ℕ} (hp : Nat.Prime p) (hw : 0 < w) (hx : 0 < x)
  (hy : 0 < y) (hz : 0 < z) (hc : p ^ 3 = w ^ 3 + x ^ 3 + y ^ 3 + z ^ 3) (hxy : x + y = b * w) (hzw : z + a * w = p) :
  ∃ t, t ^ 2 = 3 * ↑b * (4 * ↑a ^ 3 - ↑b ^ 3 - 4)
```

### [`EqualPairs.lean`](lean/EqualPairs.lean)

**verified (not standalone, imports `Scratch.lean`).**

- `FourPositiveCubes.no_equal_pair_sums` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.no_equal_pair_sums {p w x y z : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) (hw : 0 < w) (hx : 0 < x)
  (hy : 0 < y) (hz : 0 < z) (hc : p ^ 3 = w ^ 3 + x ^ 3 + y ^ 3 + z ^ 3) : w + x ≠ y + z
```

### [`Exceptions.lean`](lean/Exceptions.lean)

**verified (not standalone, imports `Scratch.lean`).**

- `FourPositiveCubes.icb_spec` · line 20 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.icb_spec (z f lo hi : ℕ) : lo ≤ z → z < hi → hi - lo ≤ f → FourPositiveCubes.icb (z ^ 3) f lo hi = z
```

- `FourPositiveCubes.lt_of_cube_lt` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.lt_of_cube_lt {a k : ℕ} (h : a ^ 3 < k ^ 3) : a < k
```

- `FourPositiveCubes.sort3` · line 47 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.sort3 (w x y : ℕ) :
  ∃ a b c,
    a ≤ b ∧
      b ≤ c ∧
        a ^ 3 + b ^ 3 + c ^ 3 = w ^ 3 + x ^ 3 + y ^ 3 ∧
          (a = w ∨ a = x ∨ a = y) ∧ (b = w ∨ b = x ∨ b = y) ∧ (c = w ∨ c = x ∨ c = y)
```

- `FourPositiveCubes.not_term` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.not_term (k : ℕ) (h : ∀ (w : ℕ), 1 ≤ w → w < k → FourPositiveCubes.rowOK k w = true) :
  ¬FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.okOf` · line 84 · verified · axioms `propext`

```lean
FourPositiveCubes.okOf {k lo hi : ℕ} (h1 : ∀ (w : ℕ), lo ≤ w → w < hi → FourPositiveCubes.rowOK k w = true)
  (h2 : ∀ (w : ℕ), hi ≤ w → w < k → FourPositiveCubes.rowOK k w = true) (w : ℕ) :
  lo ≤ w → w < k → FourPositiveCubes.rowOK k w = true
```

- `FourPositiveCubes.ok0` · line 93 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok0 (w : ℕ) : 1 ≤ w → w < 0 → FourPositiveCubes.rowOK 0 w = true
```

- `FourPositiveCubes.ok1` · line 97 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok1 (w : ℕ) : 1 ≤ w → w < 1 → FourPositiveCubes.rowOK 1 w = true
```

- `FourPositiveCubes.ok2` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok2 (w : ℕ) : 1 ≤ w → w < 2 → FourPositiveCubes.rowOK 2 w = true
```

- `FourPositiveCubes.ok3` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok3 (w : ℕ) : 1 ≤ w → w < 3 → FourPositiveCubes.rowOK 3 w = true
```

- `FourPositiveCubes.ok4` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok4 (w : ℕ) : 1 ≤ w → w < 4 → FourPositiveCubes.rowOK 4 w = true
```

- `FourPositiveCubes.ok5` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok5 (w : ℕ) : 1 ≤ w → w < 5 → FourPositiveCubes.rowOK 5 w = true
```

- `FourPositiveCubes.ok6` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok6 (w : ℕ) : 1 ≤ w → w < 6 → FourPositiveCubes.rowOK 6 w = true
```

- `FourPositiveCubes.ok8` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok8 (w : ℕ) : 1 ≤ w → w < 8 → FourPositiveCubes.rowOK 8 w = true
```

- `FourPositiveCubes.ok9` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok9 (w : ℕ) : 1 ≤ w → w < 9 → FourPositiveCubes.rowOK 9 w = true
```

- `FourPositiveCubes.ok10` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok10 (w : ℕ) : 1 ≤ w → w < 10 → FourPositiveCubes.rowOK 10 w = true
```

- `FourPositiveCubes.ok11` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok11 (w : ℕ) : 1 ≤ w → w < 11 → FourPositiveCubes.rowOK 11 w = true
```

- `FourPositiveCubes.ok15` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok15 (w : ℕ) : 1 ≤ w → w < 15 → FourPositiveCubes.rowOK 15 w = true
```

- `FourPositiveCubes.ok16` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok16 (w : ℕ) : 1 ≤ w → w < 16 → FourPositiveCubes.rowOK 16 w = true
```

- `FourPositiveCubes.ok17` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok17 (w : ℕ) : 1 ≤ w → w < 17 → FourPositiveCubes.rowOK 17 w = true
```

- `FourPositiveCubes.ok19` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok19 (w : ℕ) : 1 ≤ w → w < 19 → FourPositiveCubes.rowOK 19 w = true
```

- `FourPositiveCubes.ok22` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok22 (w : ℕ) : 1 ≤ w → w < 22 → FourPositiveCubes.rowOK 22 w = true
```

- `FourPositiveCubes.ok27` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok27 (w : ℕ) : 1 ≤ w → w < 27 → FourPositiveCubes.rowOK 27 w = true
```

- `FourPositiveCubes.ok29` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok29 (w : ℕ) : 1 ≤ w → w < 29 → FourPositiveCubes.rowOK 29 w = true
```

- `FourPositiveCubes.c47_1` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c47_1 (w : ℕ) : 1 ≤ w → w < 7 → FourPositiveCubes.rowOK 47 w = true
```

- `FourPositiveCubes.c47_7` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c47_7 (w : ℕ) : 7 ≤ w → w < 15 → FourPositiveCubes.rowOK 47 w = true
```

- `FourPositiveCubes.c47_15` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c47_15 (w : ℕ) : 15 ≤ w → w < 47 → FourPositiveCubes.rowOK 47 w = true
```

- `FourPositiveCubes.ok47` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok47 (w : ℕ) : 1 ≤ w → w < 47 → FourPositiveCubes.rowOK 47 w = true
```

- `FourPositiveCubes.c58_1` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c58_1 (w : ℕ) : 1 ≤ w → w < 4 → FourPositiveCubes.rowOK 58 w = true
```

- `FourPositiveCubes.c58_4` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c58_4 (w : ℕ) : 4 ≤ w → w < 8 → FourPositiveCubes.rowOK 58 w = true
```

- `FourPositiveCubes.c58_8` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c58_8 (w : ℕ) : 8 ≤ w → w < 13 → FourPositiveCubes.rowOK 58 w = true
```

- `FourPositiveCubes.c58_13` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c58_13 (w : ℕ) : 13 ≤ w → w < 19 → FourPositiveCubes.rowOK 58 w = true
```

- `FourPositiveCubes.c58_19` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c58_19 (w : ℕ) : 19 ≤ w → w < 28 → FourPositiveCubes.rowOK 58 w = true
```

- `FourPositiveCubes.c58_28` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c58_28 (w : ℕ) : 28 ≤ w → w < 58 → FourPositiveCubes.rowOK 58 w = true
```

- `FourPositiveCubes.ok58` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.ok58 (w : ℕ) : 1 ≤ w → w < 58 → FourPositiveCubes.rowOK 58 w = true
```

- `FourPositiveCubes.c61_1` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c61_1 (w : ℕ) : 1 ≤ w → w < 4 → FourPositiveCubes.rowOK 61 w = true
```

- `FourPositiveCubes.c61_4` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c61_4 (w : ℕ) : 4 ≤ w → w < 7 → FourPositiveCubes.rowOK 61 w = true
```

- `FourPositiveCubes.c61_7` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c61_7 (w : ℕ) : 7 ≤ w → w < 11 → FourPositiveCubes.rowOK 61 w = true
```

- `FourPositiveCubes.c61_11` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c61_11 (w : ℕ) : 11 ≤ w → w < 16 → FourPositiveCubes.rowOK 61 w = true
```

- `FourPositiveCubes.c61_16` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c61_16 (w : ℕ) : 16 ≤ w → w < 22 → FourPositiveCubes.rowOK 61 w = true
```

- `FourPositiveCubes.c61_22` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.c61_22 (w : ℕ) : 22 ≤ w → w < 31 → FourPositiveCubes.rowOK 61 w = true
```

16 more declarations are in [`Exceptions.lean`](lean/Exceptions.lean).

### [`FamilyObstruction.lean`](lean/FamilyObstruction.lean)

**verified (not standalone, imports `Scratch.lean`).**

- `FourPositiveCubes.quadratic_mod_obstruction` · line 8 · verified · axioms `propext`

```lean
FourPositiveCubes.quadratic_mod_obstruction (A B C m r k u v : ℕ) (hm : 0 < m)
  (H : ∀ (x y : Fin m), (A * ↑x ^ 2 + B * ↑x * ↑y + C * ↑y ^ 2) % m ≠ r) (hk : k % m = r) :
  k ≠ A * u ^ 2 + B * u * v + C * v ^ 2
```

- `FourPositiveCubes.six_families_miss_progression` · line 18 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.six_families_miss_progression (k u v : ℕ) (hk : k % 5640 = 4261) :
  k ≠ 73 * u ^ 2 + 730 * u * v + 1831 * v ^ 2 ∧
    k ≠ 41 * u ^ 2 + 775 * u * v + 3710 * v ^ 2 ∧
      k ≠ u ^ 2 + 36 * u * v + 294 * v ^ 2 ∧
        k ≠ 7 * u ^ 2 + 5 * v ^ 2 ∧ k ≠ 25 * u ^ 2 + 7 * v ^ 2 ∧ k ≠ 49 * u ^ 2 + 47 * v ^ 2
```

- `FourPositiveCubes.sector_two_mod521` · line 38 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.sector_two_mod521 (k u v : ℕ) (hk : k % 521 = 97) : k ≠ 41 * u ^ 2 + 775 * u * v + 3710 * v ^ 2
```

- `FourPositiveCubes.seven_families_miss_progression` · line 51 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.seven_families_miss_progression (k u v : ℕ) (hk : k % 367305 = 204329) :
  k ≠ 73 * u ^ 2 + 730 * u * v + 1831 * v ^ 2 ∧
    k ≠ 41 * u ^ 2 + 775 * u * v + 3710 * v ^ 2 ∧
      k ≠ u ^ 2 + 36 * u * v + 294 * v ^ 2 ∧
        k ≠ 7 * u ^ 2 + 5 * v ^ 2 ∧ k ≠ 25 * u ^ 2 + 7 * v ^ 2 ∧ k ≠ 49 * u ^ 2 + 47 * v ^ 2 ∧ k ≠ u ^ 2 + 3 * v ^ 2
```

- `FourPositiveCubes.not_in_seven_families` · line 80 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.not_in_seven_families (k : ℕ) (hk : k % 367305 = 204329) : ¬FourPositiveCubes.InSevenFamilies k
```

- `FourPositiveCubes.seven_coverage_counterexample` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.seven_coverage_counterexample :
  ∃ p, Nat.Prime p ∧ 200000 < p ∧ FourPositiveCubes.IsTerm p ∧ ¬FourPositiveCubes.InSevenFamilies p
```

- `FourPositiveCubes.arbitrarily_large_primes_outside_seven` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.arbitrarily_large_primes_outside_seven (B : ℕ) :
  ∃ p, B < p ∧ Nat.Prime p ∧ ¬FourPositiveCubes.InSevenFamilies p
```

- `FourPositiveCubes.not_eventually_seven_coverage` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.not_eventually_seven_coverage :
  ¬∃ B, ∀ (p : ℕ), Nat.Prime p → B < p → FourPositiveCubes.InSevenFamilies p
```

### [`Finite.lean`](lean/Finite.lean)

**verified (not standalone, imports `Exceptions.lean`).**

- `FourPositiveCubes.witness_valid0` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid0 (j : Fin 50) :
  0 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness0 ↑j
```

- `FourPositiveCubes.terms_block0` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block0 (k : ℕ) (hlo : 0 ≤ k) (hhi : k < 50) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid1` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid1 (j : Fin 50) :
  50 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness1 ↑j
```

- `FourPositiveCubes.terms_block1` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block1 (k : ℕ) (hlo : 50 ≤ k) (hhi : k < 100) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid2` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid2 (j : Fin 50) :
  100 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness2 ↑j
```

- `FourPositiveCubes.terms_block2` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block2 (k : ℕ) (hlo : 100 ≤ k) (hhi : k < 150) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid3` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid3 (j : Fin 50) :
  150 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness3 ↑j
```

- `FourPositiveCubes.terms_block3` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block3 (k : ℕ) (hlo : 150 ≤ k) (hhi : k < 200) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid4` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid4 (j : Fin 50) :
  200 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness4 ↑j
```

- `FourPositiveCubes.terms_block4` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block4 (k : ℕ) (hlo : 200 ≤ k) (hhi : k < 250) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid5` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid5 (j : Fin 50) :
  250 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness5 ↑j
```

- `FourPositiveCubes.terms_block5` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block5 (k : ℕ) (hlo : 250 ≤ k) (hhi : k < 300) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid6` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid6 (j : Fin 50) :
  300 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness6 ↑j
```

- `FourPositiveCubes.terms_block6` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block6 (k : ℕ) (hlo : 300 ≤ k) (hhi : k < 350) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid7` · line 572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid7 (j : Fin 50) :
  350 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness7 ↑j
```

- `FourPositiveCubes.terms_block7` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block7 (k : ℕ) (hlo : 350 ≤ k) (hhi : k < 400) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid8` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid8 (j : Fin 50) :
  400 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness8 ↑j
```

- `FourPositiveCubes.terms_block8` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block8 (k : ℕ) (hlo : 400 ≤ k) (hhi : k < 450) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid9` · line 716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid9 (j : Fin 50) :
  450 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness9 ↑j
```

- `FourPositiveCubes.terms_block9` · line 719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block9 (k : ℕ) (hlo : 450 ≤ k) (hhi : k < 500) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid10` · line 788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid10 (j : Fin 50) :
  500 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness10 ↑j
```

- `FourPositiveCubes.terms_block10` · line 791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block10 (k : ℕ) (hlo : 500 ≤ k) (hhi : k < 550) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid11` · line 860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid11 (j : Fin 50) :
  550 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness11 ↑j
```

- `FourPositiveCubes.terms_block11` · line 863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block11 (k : ℕ) (hlo : 550 ≤ k) (hhi : k < 600) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid12` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid12 (j : Fin 50) :
  600 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness12 ↑j
```

- `FourPositiveCubes.terms_block12` · line 935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block12 (k : ℕ) (hlo : 600 ≤ k) (hhi : k < 650) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid13` · line 1004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid13 (j : Fin 50) :
  650 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness13 ↑j
```

- `FourPositiveCubes.terms_block13` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block13 (k : ℕ) (hlo : 650 ≤ k) (hhi : k < 700) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid14` · line 1076 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid14 (j : Fin 50) :
  700 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness14 ↑j
```

- `FourPositiveCubes.terms_block14` · line 1079 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block14 (k : ℕ) (hlo : 700 ≤ k) (hhi : k < 750) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid15` · line 1148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid15 (j : Fin 50) :
  750 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness15 ↑j
```

- `FourPositiveCubes.terms_block15` · line 1151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block15 (k : ℕ) (hlo : 750 ≤ k) (hhi : k < 800) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid16` · line 1220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid16 (j : Fin 50) :
  800 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness16 ↑j
```

- `FourPositiveCubes.terms_block16` · line 1223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block16 (k : ℕ) (hlo : 800 ≤ k) (hhi : k < 850) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid17` · line 1292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid17 (j : Fin 50) :
  850 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness17 ↑j
```

- `FourPositiveCubes.terms_block17` · line 1295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block17 (k : ℕ) (hlo : 850 ≤ k) (hhi : k < 900) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid18` · line 1364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid18 (j : Fin 50) :
  900 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness18 ↑j
```

- `FourPositiveCubes.terms_block18` · line 1367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block18 (k : ℕ) (hlo : 900 ≤ k) (hhi : k < 950) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

- `FourPositiveCubes.witness_valid19` · line 1436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.witness_valid19 (j : Fin 50) :
  950 + ↑j ∉ FourPositiveCubes.exceptions → FourPositiveCubes.validWitness19 ↑j
```

- `FourPositiveCubes.terms_block19` · line 1439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.terms_block19 (k : ℕ) (hlo : 950 ≤ k) (hhi : k < 1000) (he : k ∉ FourPositiveCubes.exceptions) :
  FourPositiveCubes.IsTerm k
```

44 more declarations are in [`Finite.lean`](lean/Finite.lean).

### [`MoreFamilies.lean`](lean/MoreFamilies.lean)

**verified (not standalone, imports `Scratch.lean`).**

- `FourPositiveCubes.identity_7_5` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.identity_7_5 (u v : ℤ) :
  (7 * u ^ 2 + 5 * v ^ 2) ^ 3 =
    (5 * u ^ 2 + 7 * v ^ 2) ^ 3 + (u ^ 2 + 12 * u * v - v ^ 2) ^ 3 + (u ^ 2 - 12 * u * v - v ^ 2) ^ 3 +
      (6 * u ^ 2 - 6 * v ^ 2) ^ 3
```

- `FourPositiveCubes.identity_25_7` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.identity_25_7 (u v : ℤ) :
  (25 * u ^ 2 + 7 * v ^ 2) ^ 3 =
    (7 * u ^ 2 + 25 * v ^ 2) ^ 3 + (9 * u ^ 2 + 32 * u * v - 9 * v ^ 2) ^ 3 + (9 * u ^ 2 - 32 * u * v - 9 * v ^ 2) ^ 3 +
      (24 * u ^ 2 - 24 * v ^ 2) ^ 3
```

- `FourPositiveCubes.identity_49_47` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
FourPositiveCubes.identity_49_47 (u v : ℤ) :
  (49 * u ^ 2 + 47 * v ^ 2) ^ 3 =
    (24 * u ^ 2 - 24 * v ^ 2) ^ 3 + (u ^ 2 + 96 * u * v - v ^ 2) ^ 3 + (u ^ 2 - 96 * u * v - v ^ 2) ^ 3 +
      (47 * u ^ 2 + 49 * v ^ 2) ^ 3
```

- `FourPositiveCubes.positive_family_7_5` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.positive_family_7_5 (b s : ℕ) (hb : 0 < b) :
  FourPositiveCubes.IsTerm (7 * s ^ 2 + 182 * b * s + 1188 * b ^ 2)
```

- `FourPositiveCubes.positive_family_25_7` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.positive_family_25_7 (b s : ℕ) (hb : 0 < b) :
  FourPositiveCubes.IsTerm (25 * s ^ 2 + 200 * b * s + 407 * b ^ 2)
```

- `FourPositiveCubes.positive_family_49_47` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourPositiveCubes.positive_family_49_47 (b s : ℕ) (hb : 0 < b) :
  FourPositiveCubes.IsTerm (49 * s ^ 2 + 9506 * b * s + 461088 * b ^ 2)
```

### [`PrimeExtra000.lean`](lean/PrimeExtra000.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra000.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200001 + ↑n) FourCubeCertificates.PrimeExtra000.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound0 (k : ℕ) (hl : 200001 ≤ k) (hh : k < 200051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200051 + ↑n) FourCubeCertificates.PrimeExtra000.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound1 (k : ℕ) (hl : 200051 ≤ k) (hh : k < 200101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200101 + ↑n) FourCubeCertificates.PrimeExtra000.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound2 (k : ℕ) (hl : 200101 ≤ k) (hh : k < 200151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200151 + ↑n) FourCubeCertificates.PrimeExtra000.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound3 (k : ℕ) (hl : 200151 ≤ k) (hh : k < 200201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200201 + ↑n) FourCubeCertificates.PrimeExtra000.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound4 (k : ℕ) (hl : 200201 ≤ k) (hh : k < 200251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200251 + ↑n) FourCubeCertificates.PrimeExtra000.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound5 (k : ℕ) (hl : 200251 ≤ k) (hh : k < 200301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200301 + ↑n) FourCubeCertificates.PrimeExtra000.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound6 (k : ℕ) (hl : 200301 ≤ k) (hh : k < 200351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200351 + ↑n) FourCubeCertificates.PrimeExtra000.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound7 (k : ℕ) (hl : 200351 ≤ k) (hh : k < 200401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200401 + ↑n) FourCubeCertificates.PrimeExtra000.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound8 (k : ℕ) (hl : 200401 ≤ k) (hh : k < 200451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200451 + ↑n) FourCubeCertificates.PrimeExtra000.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound9 (k : ℕ) (hl : 200451 ≤ k) (hh : k < 200501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200501 + ↑n) FourCubeCertificates.PrimeExtra000.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound10 (k : ℕ) (hl : 200501 ≤ k) (hh : k < 200551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200551 + ↑n) FourCubeCertificates.PrimeExtra000.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound11 (k : ℕ) (hl : 200551 ≤ k) (hh : k < 200601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200601 + ↑n) FourCubeCertificates.PrimeExtra000.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound12 (k : ℕ) (hl : 200601 ≤ k) (hh : k < 200651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200651 + ↑n) FourCubeCertificates.PrimeExtra000.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound13 (k : ℕ) (hl : 200651 ≤ k) (hh : k < 200701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200701 + ↑n) FourCubeCertificates.PrimeExtra000.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound14 (k : ℕ) (hl : 200701 ≤ k) (hh : k < 200751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200751 + ↑n) FourCubeCertificates.PrimeExtra000.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound15 (k : ℕ) (hl : 200751 ≤ k) (hh : k < 200801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200801 + ↑n) FourCubeCertificates.PrimeExtra000.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound16 (k : ℕ) (hl : 200801 ≤ k) (hh : k < 200851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200851 + ↑n) FourCubeCertificates.PrimeExtra000.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound17 (k : ℕ) (hl : 200851 ≤ k) (hh : k < 200901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200901 + ↑n) FourCubeCertificates.PrimeExtra000.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound18 (k : ℕ) (hl : 200901 ≤ k) (hh : k < 200951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra000.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra000.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (200951 + ↑n) FourCubeCertificates.PrimeExtra000.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra000.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra000.sound19 (k : ℕ) (hl : 200951 ≤ k) (hh : k < 201001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra000.lean`](lean/PrimeExtra000.lean).

### [`PrimeExtra001.lean`](lean/PrimeExtra001.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra001.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205001 + ↑n) FourCubeCertificates.PrimeExtra001.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound0 (k : ℕ) (hl : 205001 ≤ k) (hh : k < 205051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205051 + ↑n) FourCubeCertificates.PrimeExtra001.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound1 (k : ℕ) (hl : 205051 ≤ k) (hh : k < 205101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205101 + ↑n) FourCubeCertificates.PrimeExtra001.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound2 (k : ℕ) (hl : 205101 ≤ k) (hh : k < 205151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205151 + ↑n) FourCubeCertificates.PrimeExtra001.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound3 (k : ℕ) (hl : 205151 ≤ k) (hh : k < 205201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205201 + ↑n) FourCubeCertificates.PrimeExtra001.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound4 (k : ℕ) (hl : 205201 ≤ k) (hh : k < 205251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205251 + ↑n) FourCubeCertificates.PrimeExtra001.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound5 (k : ℕ) (hl : 205251 ≤ k) (hh : k < 205301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205301 + ↑n) FourCubeCertificates.PrimeExtra001.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound6 (k : ℕ) (hl : 205301 ≤ k) (hh : k < 205351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205351 + ↑n) FourCubeCertificates.PrimeExtra001.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound7 (k : ℕ) (hl : 205351 ≤ k) (hh : k < 205401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205401 + ↑n) FourCubeCertificates.PrimeExtra001.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound8 (k : ℕ) (hl : 205401 ≤ k) (hh : k < 205451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205451 + ↑n) FourCubeCertificates.PrimeExtra001.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound9 (k : ℕ) (hl : 205451 ≤ k) (hh : k < 205501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205501 + ↑n) FourCubeCertificates.PrimeExtra001.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound10 (k : ℕ) (hl : 205501 ≤ k) (hh : k < 205551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205551 + ↑n) FourCubeCertificates.PrimeExtra001.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound11 (k : ℕ) (hl : 205551 ≤ k) (hh : k < 205601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205601 + ↑n) FourCubeCertificates.PrimeExtra001.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound12 (k : ℕ) (hl : 205601 ≤ k) (hh : k < 205651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205651 + ↑n) FourCubeCertificates.PrimeExtra001.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound13 (k : ℕ) (hl : 205651 ≤ k) (hh : k < 205701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205701 + ↑n) FourCubeCertificates.PrimeExtra001.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound14 (k : ℕ) (hl : 205701 ≤ k) (hh : k < 205751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205751 + ↑n) FourCubeCertificates.PrimeExtra001.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound15 (k : ℕ) (hl : 205751 ≤ k) (hh : k < 205801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205801 + ↑n) FourCubeCertificates.PrimeExtra001.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound16 (k : ℕ) (hl : 205801 ≤ k) (hh : k < 205851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205851 + ↑n) FourCubeCertificates.PrimeExtra001.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound17 (k : ℕ) (hl : 205851 ≤ k) (hh : k < 205901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205901 + ↑n) FourCubeCertificates.PrimeExtra001.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound18 (k : ℕ) (hl : 205901 ≤ k) (hh : k < 205951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra001.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra001.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (205951 + ↑n) FourCubeCertificates.PrimeExtra001.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra001.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra001.sound19 (k : ℕ) (hl : 205951 ≤ k) (hh : k < 206001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra001.lean`](lean/PrimeExtra001.lean).

### [`PrimeExtra002.lean`](lean/PrimeExtra002.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra002.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210001 + ↑n) FourCubeCertificates.PrimeExtra002.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound0 (k : ℕ) (hl : 210001 ≤ k) (hh : k < 210051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210051 + ↑n) FourCubeCertificates.PrimeExtra002.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound1 (k : ℕ) (hl : 210051 ≤ k) (hh : k < 210101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210101 + ↑n) FourCubeCertificates.PrimeExtra002.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound2 (k : ℕ) (hl : 210101 ≤ k) (hh : k < 210151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210151 + ↑n) FourCubeCertificates.PrimeExtra002.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound3 (k : ℕ) (hl : 210151 ≤ k) (hh : k < 210201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210201 + ↑n) FourCubeCertificates.PrimeExtra002.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound4 (k : ℕ) (hl : 210201 ≤ k) (hh : k < 210251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210251 + ↑n) FourCubeCertificates.PrimeExtra002.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound5 (k : ℕ) (hl : 210251 ≤ k) (hh : k < 210301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210301 + ↑n) FourCubeCertificates.PrimeExtra002.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound6 (k : ℕ) (hl : 210301 ≤ k) (hh : k < 210351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210351 + ↑n) FourCubeCertificates.PrimeExtra002.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound7 (k : ℕ) (hl : 210351 ≤ k) (hh : k < 210401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210401 + ↑n) FourCubeCertificates.PrimeExtra002.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound8 (k : ℕ) (hl : 210401 ≤ k) (hh : k < 210451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210451 + ↑n) FourCubeCertificates.PrimeExtra002.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound9 (k : ℕ) (hl : 210451 ≤ k) (hh : k < 210501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210501 + ↑n) FourCubeCertificates.PrimeExtra002.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound10 (k : ℕ) (hl : 210501 ≤ k) (hh : k < 210551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210551 + ↑n) FourCubeCertificates.PrimeExtra002.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound11 (k : ℕ) (hl : 210551 ≤ k) (hh : k < 210601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210601 + ↑n) FourCubeCertificates.PrimeExtra002.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound12 (k : ℕ) (hl : 210601 ≤ k) (hh : k < 210651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210651 + ↑n) FourCubeCertificates.PrimeExtra002.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound13 (k : ℕ) (hl : 210651 ≤ k) (hh : k < 210701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210701 + ↑n) FourCubeCertificates.PrimeExtra002.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound14 (k : ℕ) (hl : 210701 ≤ k) (hh : k < 210751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210751 + ↑n) FourCubeCertificates.PrimeExtra002.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound15 (k : ℕ) (hl : 210751 ≤ k) (hh : k < 210801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210801 + ↑n) FourCubeCertificates.PrimeExtra002.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound16 (k : ℕ) (hl : 210801 ≤ k) (hh : k < 210851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210851 + ↑n) FourCubeCertificates.PrimeExtra002.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound17 (k : ℕ) (hl : 210851 ≤ k) (hh : k < 210901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210901 + ↑n) FourCubeCertificates.PrimeExtra002.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound18 (k : ℕ) (hl : 210901 ≤ k) (hh : k < 210951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra002.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra002.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (210951 + ↑n) FourCubeCertificates.PrimeExtra002.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra002.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra002.sound19 (k : ℕ) (hl : 210951 ≤ k) (hh : k < 211001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra002.lean`](lean/PrimeExtra002.lean).

### [`PrimeExtra003.lean`](lean/PrimeExtra003.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra003.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215001 + ↑n) FourCubeCertificates.PrimeExtra003.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound0 (k : ℕ) (hl : 215001 ≤ k) (hh : k < 215051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215051 + ↑n) FourCubeCertificates.PrimeExtra003.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound1 (k : ℕ) (hl : 215051 ≤ k) (hh : k < 215101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215101 + ↑n) FourCubeCertificates.PrimeExtra003.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound2 (k : ℕ) (hl : 215101 ≤ k) (hh : k < 215151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215151 + ↑n) FourCubeCertificates.PrimeExtra003.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound3 (k : ℕ) (hl : 215151 ≤ k) (hh : k < 215201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215201 + ↑n) FourCubeCertificates.PrimeExtra003.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound4 (k : ℕ) (hl : 215201 ≤ k) (hh : k < 215251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215251 + ↑n) FourCubeCertificates.PrimeExtra003.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound5 (k : ℕ) (hl : 215251 ≤ k) (hh : k < 215301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215301 + ↑n) FourCubeCertificates.PrimeExtra003.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound6 (k : ℕ) (hl : 215301 ≤ k) (hh : k < 215351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215351 + ↑n) FourCubeCertificates.PrimeExtra003.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound7 (k : ℕ) (hl : 215351 ≤ k) (hh : k < 215401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215401 + ↑n) FourCubeCertificates.PrimeExtra003.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound8 (k : ℕ) (hl : 215401 ≤ k) (hh : k < 215451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215451 + ↑n) FourCubeCertificates.PrimeExtra003.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound9 (k : ℕ) (hl : 215451 ≤ k) (hh : k < 215501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215501 + ↑n) FourCubeCertificates.PrimeExtra003.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound10 (k : ℕ) (hl : 215501 ≤ k) (hh : k < 215551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215551 + ↑n) FourCubeCertificates.PrimeExtra003.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound11 (k : ℕ) (hl : 215551 ≤ k) (hh : k < 215601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215601 + ↑n) FourCubeCertificates.PrimeExtra003.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound12 (k : ℕ) (hl : 215601 ≤ k) (hh : k < 215651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215651 + ↑n) FourCubeCertificates.PrimeExtra003.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound13 (k : ℕ) (hl : 215651 ≤ k) (hh : k < 215701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215701 + ↑n) FourCubeCertificates.PrimeExtra003.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound14 (k : ℕ) (hl : 215701 ≤ k) (hh : k < 215751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215751 + ↑n) FourCubeCertificates.PrimeExtra003.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound15 (k : ℕ) (hl : 215751 ≤ k) (hh : k < 215801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215801 + ↑n) FourCubeCertificates.PrimeExtra003.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound16 (k : ℕ) (hl : 215801 ≤ k) (hh : k < 215851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215851 + ↑n) FourCubeCertificates.PrimeExtra003.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound17 (k : ℕ) (hl : 215851 ≤ k) (hh : k < 215901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215901 + ↑n) FourCubeCertificates.PrimeExtra003.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound18 (k : ℕ) (hl : 215901 ≤ k) (hh : k < 215951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra003.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra003.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (215951 + ↑n) FourCubeCertificates.PrimeExtra003.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra003.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra003.sound19 (k : ℕ) (hl : 215951 ≤ k) (hh : k < 216001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra003.lean`](lean/PrimeExtra003.lean).

### [`PrimeExtra004.lean`](lean/PrimeExtra004.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra004.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220001 + ↑n) FourCubeCertificates.PrimeExtra004.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound0 (k : ℕ) (hl : 220001 ≤ k) (hh : k < 220051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220051 + ↑n) FourCubeCertificates.PrimeExtra004.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound1 (k : ℕ) (hl : 220051 ≤ k) (hh : k < 220101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220101 + ↑n) FourCubeCertificates.PrimeExtra004.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound2 (k : ℕ) (hl : 220101 ≤ k) (hh : k < 220151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220151 + ↑n) FourCubeCertificates.PrimeExtra004.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound3 (k : ℕ) (hl : 220151 ≤ k) (hh : k < 220201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220201 + ↑n) FourCubeCertificates.PrimeExtra004.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound4 (k : ℕ) (hl : 220201 ≤ k) (hh : k < 220251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220251 + ↑n) FourCubeCertificates.PrimeExtra004.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound5 (k : ℕ) (hl : 220251 ≤ k) (hh : k < 220301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220301 + ↑n) FourCubeCertificates.PrimeExtra004.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound6 (k : ℕ) (hl : 220301 ≤ k) (hh : k < 220351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220351 + ↑n) FourCubeCertificates.PrimeExtra004.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound7 (k : ℕ) (hl : 220351 ≤ k) (hh : k < 220401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220401 + ↑n) FourCubeCertificates.PrimeExtra004.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound8 (k : ℕ) (hl : 220401 ≤ k) (hh : k < 220451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220451 + ↑n) FourCubeCertificates.PrimeExtra004.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound9 (k : ℕ) (hl : 220451 ≤ k) (hh : k < 220501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220501 + ↑n) FourCubeCertificates.PrimeExtra004.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound10 (k : ℕ) (hl : 220501 ≤ k) (hh : k < 220551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220551 + ↑n) FourCubeCertificates.PrimeExtra004.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound11 (k : ℕ) (hl : 220551 ≤ k) (hh : k < 220601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220601 + ↑n) FourCubeCertificates.PrimeExtra004.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound12 (k : ℕ) (hl : 220601 ≤ k) (hh : k < 220651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220651 + ↑n) FourCubeCertificates.PrimeExtra004.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound13 (k : ℕ) (hl : 220651 ≤ k) (hh : k < 220701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220701 + ↑n) FourCubeCertificates.PrimeExtra004.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound14 (k : ℕ) (hl : 220701 ≤ k) (hh : k < 220751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220751 + ↑n) FourCubeCertificates.PrimeExtra004.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound15 (k : ℕ) (hl : 220751 ≤ k) (hh : k < 220801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220801 + ↑n) FourCubeCertificates.PrimeExtra004.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound16 (k : ℕ) (hl : 220801 ≤ k) (hh : k < 220851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220851 + ↑n) FourCubeCertificates.PrimeExtra004.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound17 (k : ℕ) (hl : 220851 ≤ k) (hh : k < 220901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220901 + ↑n) FourCubeCertificates.PrimeExtra004.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound18 (k : ℕ) (hl : 220901 ≤ k) (hh : k < 220951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra004.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra004.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (220951 + ↑n) FourCubeCertificates.PrimeExtra004.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra004.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra004.sound19 (k : ℕ) (hl : 220951 ≤ k) (hh : k < 221001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra004.lean`](lean/PrimeExtra004.lean).

### [`PrimeExtra005.lean`](lean/PrimeExtra005.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra005.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225001 + ↑n) FourCubeCertificates.PrimeExtra005.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound0 (k : ℕ) (hl : 225001 ≤ k) (hh : k < 225051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225051 + ↑n) FourCubeCertificates.PrimeExtra005.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound1 (k : ℕ) (hl : 225051 ≤ k) (hh : k < 225101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225101 + ↑n) FourCubeCertificates.PrimeExtra005.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound2 (k : ℕ) (hl : 225101 ≤ k) (hh : k < 225151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225151 + ↑n) FourCubeCertificates.PrimeExtra005.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound3 (k : ℕ) (hl : 225151 ≤ k) (hh : k < 225201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225201 + ↑n) FourCubeCertificates.PrimeExtra005.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound4 (k : ℕ) (hl : 225201 ≤ k) (hh : k < 225251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225251 + ↑n) FourCubeCertificates.PrimeExtra005.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound5 (k : ℕ) (hl : 225251 ≤ k) (hh : k < 225301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225301 + ↑n) FourCubeCertificates.PrimeExtra005.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound6 (k : ℕ) (hl : 225301 ≤ k) (hh : k < 225351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225351 + ↑n) FourCubeCertificates.PrimeExtra005.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound7 (k : ℕ) (hl : 225351 ≤ k) (hh : k < 225401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225401 + ↑n) FourCubeCertificates.PrimeExtra005.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound8 (k : ℕ) (hl : 225401 ≤ k) (hh : k < 225451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225451 + ↑n) FourCubeCertificates.PrimeExtra005.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound9 (k : ℕ) (hl : 225451 ≤ k) (hh : k < 225501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225501 + ↑n) FourCubeCertificates.PrimeExtra005.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound10 (k : ℕ) (hl : 225501 ≤ k) (hh : k < 225551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225551 + ↑n) FourCubeCertificates.PrimeExtra005.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound11 (k : ℕ) (hl : 225551 ≤ k) (hh : k < 225601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225601 + ↑n) FourCubeCertificates.PrimeExtra005.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound12 (k : ℕ) (hl : 225601 ≤ k) (hh : k < 225651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225651 + ↑n) FourCubeCertificates.PrimeExtra005.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound13 (k : ℕ) (hl : 225651 ≤ k) (hh : k < 225701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225701 + ↑n) FourCubeCertificates.PrimeExtra005.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound14 (k : ℕ) (hl : 225701 ≤ k) (hh : k < 225751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225751 + ↑n) FourCubeCertificates.PrimeExtra005.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound15 (k : ℕ) (hl : 225751 ≤ k) (hh : k < 225801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225801 + ↑n) FourCubeCertificates.PrimeExtra005.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound16 (k : ℕ) (hl : 225801 ≤ k) (hh : k < 225851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225851 + ↑n) FourCubeCertificates.PrimeExtra005.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound17 (k : ℕ) (hl : 225851 ≤ k) (hh : k < 225901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225901 + ↑n) FourCubeCertificates.PrimeExtra005.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound18 (k : ℕ) (hl : 225901 ≤ k) (hh : k < 225951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra005.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra005.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (225951 + ↑n) FourCubeCertificates.PrimeExtra005.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra005.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra005.sound19 (k : ℕ) (hl : 225951 ≤ k) (hh : k < 226001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra005.lean`](lean/PrimeExtra005.lean).

### [`PrimeExtra006.lean`](lean/PrimeExtra006.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra006.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230001 + ↑n) FourCubeCertificates.PrimeExtra006.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound0 (k : ℕ) (hl : 230001 ≤ k) (hh : k < 230051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230051 + ↑n) FourCubeCertificates.PrimeExtra006.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound1 (k : ℕ) (hl : 230051 ≤ k) (hh : k < 230101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230101 + ↑n) FourCubeCertificates.PrimeExtra006.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound2 (k : ℕ) (hl : 230101 ≤ k) (hh : k < 230151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230151 + ↑n) FourCubeCertificates.PrimeExtra006.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound3 (k : ℕ) (hl : 230151 ≤ k) (hh : k < 230201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230201 + ↑n) FourCubeCertificates.PrimeExtra006.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound4 (k : ℕ) (hl : 230201 ≤ k) (hh : k < 230251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230251 + ↑n) FourCubeCertificates.PrimeExtra006.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound5 (k : ℕ) (hl : 230251 ≤ k) (hh : k < 230301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230301 + ↑n) FourCubeCertificates.PrimeExtra006.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound6 (k : ℕ) (hl : 230301 ≤ k) (hh : k < 230351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230351 + ↑n) FourCubeCertificates.PrimeExtra006.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound7 (k : ℕ) (hl : 230351 ≤ k) (hh : k < 230401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230401 + ↑n) FourCubeCertificates.PrimeExtra006.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound8 (k : ℕ) (hl : 230401 ≤ k) (hh : k < 230451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230451 + ↑n) FourCubeCertificates.PrimeExtra006.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound9 (k : ℕ) (hl : 230451 ≤ k) (hh : k < 230501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230501 + ↑n) FourCubeCertificates.PrimeExtra006.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound10 (k : ℕ) (hl : 230501 ≤ k) (hh : k < 230551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230551 + ↑n) FourCubeCertificates.PrimeExtra006.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound11 (k : ℕ) (hl : 230551 ≤ k) (hh : k < 230601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230601 + ↑n) FourCubeCertificates.PrimeExtra006.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound12 (k : ℕ) (hl : 230601 ≤ k) (hh : k < 230651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230651 + ↑n) FourCubeCertificates.PrimeExtra006.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound13 (k : ℕ) (hl : 230651 ≤ k) (hh : k < 230701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230701 + ↑n) FourCubeCertificates.PrimeExtra006.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound14 (k : ℕ) (hl : 230701 ≤ k) (hh : k < 230751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230751 + ↑n) FourCubeCertificates.PrimeExtra006.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound15 (k : ℕ) (hl : 230751 ≤ k) (hh : k < 230801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230801 + ↑n) FourCubeCertificates.PrimeExtra006.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound16 (k : ℕ) (hl : 230801 ≤ k) (hh : k < 230851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230851 + ↑n) FourCubeCertificates.PrimeExtra006.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound17 (k : ℕ) (hl : 230851 ≤ k) (hh : k < 230901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230901 + ↑n) FourCubeCertificates.PrimeExtra006.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound18 (k : ℕ) (hl : 230901 ≤ k) (hh : k < 230951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra006.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra006.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (230951 + ↑n) FourCubeCertificates.PrimeExtra006.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra006.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra006.sound19 (k : ℕ) (hl : 230951 ≤ k) (hh : k < 231001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra006.lean`](lean/PrimeExtra006.lean).

### [`PrimeExtra007.lean`](lean/PrimeExtra007.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra007.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235001 + ↑n) FourCubeCertificates.PrimeExtra007.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound0 (k : ℕ) (hl : 235001 ≤ k) (hh : k < 235051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235051 + ↑n) FourCubeCertificates.PrimeExtra007.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound1 (k : ℕ) (hl : 235051 ≤ k) (hh : k < 235101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235101 + ↑n) FourCubeCertificates.PrimeExtra007.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound2 (k : ℕ) (hl : 235101 ≤ k) (hh : k < 235151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235151 + ↑n) FourCubeCertificates.PrimeExtra007.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound3 (k : ℕ) (hl : 235151 ≤ k) (hh : k < 235201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235201 + ↑n) FourCubeCertificates.PrimeExtra007.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound4 (k : ℕ) (hl : 235201 ≤ k) (hh : k < 235251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235251 + ↑n) FourCubeCertificates.PrimeExtra007.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound5 (k : ℕ) (hl : 235251 ≤ k) (hh : k < 235301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235301 + ↑n) FourCubeCertificates.PrimeExtra007.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound6 (k : ℕ) (hl : 235301 ≤ k) (hh : k < 235351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235351 + ↑n) FourCubeCertificates.PrimeExtra007.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound7 (k : ℕ) (hl : 235351 ≤ k) (hh : k < 235401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235401 + ↑n) FourCubeCertificates.PrimeExtra007.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound8 (k : ℕ) (hl : 235401 ≤ k) (hh : k < 235451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235451 + ↑n) FourCubeCertificates.PrimeExtra007.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound9 (k : ℕ) (hl : 235451 ≤ k) (hh : k < 235501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235501 + ↑n) FourCubeCertificates.PrimeExtra007.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound10 (k : ℕ) (hl : 235501 ≤ k) (hh : k < 235551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235551 + ↑n) FourCubeCertificates.PrimeExtra007.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound11 (k : ℕ) (hl : 235551 ≤ k) (hh : k < 235601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235601 + ↑n) FourCubeCertificates.PrimeExtra007.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound12 (k : ℕ) (hl : 235601 ≤ k) (hh : k < 235651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235651 + ↑n) FourCubeCertificates.PrimeExtra007.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound13 (k : ℕ) (hl : 235651 ≤ k) (hh : k < 235701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235701 + ↑n) FourCubeCertificates.PrimeExtra007.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound14 (k : ℕ) (hl : 235701 ≤ k) (hh : k < 235751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235751 + ↑n) FourCubeCertificates.PrimeExtra007.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound15 (k : ℕ) (hl : 235751 ≤ k) (hh : k < 235801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235801 + ↑n) FourCubeCertificates.PrimeExtra007.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound16 (k : ℕ) (hl : 235801 ≤ k) (hh : k < 235851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235851 + ↑n) FourCubeCertificates.PrimeExtra007.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound17 (k : ℕ) (hl : 235851 ≤ k) (hh : k < 235901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235901 + ↑n) FourCubeCertificates.PrimeExtra007.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound18 (k : ℕ) (hl : 235901 ≤ k) (hh : k < 235951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra007.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra007.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (235951 + ↑n) FourCubeCertificates.PrimeExtra007.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra007.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra007.sound19 (k : ℕ) (hl : 235951 ≤ k) (hh : k < 236001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra007.lean`](lean/PrimeExtra007.lean).

### [`PrimeExtra008.lean`](lean/PrimeExtra008.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra008.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240001 + ↑n) FourCubeCertificates.PrimeExtra008.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound0 (k : ℕ) (hl : 240001 ≤ k) (hh : k < 240051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240051 + ↑n) FourCubeCertificates.PrimeExtra008.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound1 (k : ℕ) (hl : 240051 ≤ k) (hh : k < 240101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240101 + ↑n) FourCubeCertificates.PrimeExtra008.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound2 (k : ℕ) (hl : 240101 ≤ k) (hh : k < 240151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240151 + ↑n) FourCubeCertificates.PrimeExtra008.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound3 (k : ℕ) (hl : 240151 ≤ k) (hh : k < 240201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240201 + ↑n) FourCubeCertificates.PrimeExtra008.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound4 (k : ℕ) (hl : 240201 ≤ k) (hh : k < 240251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240251 + ↑n) FourCubeCertificates.PrimeExtra008.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound5 (k : ℕ) (hl : 240251 ≤ k) (hh : k < 240301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240301 + ↑n) FourCubeCertificates.PrimeExtra008.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound6 (k : ℕ) (hl : 240301 ≤ k) (hh : k < 240351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240351 + ↑n) FourCubeCertificates.PrimeExtra008.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound7 (k : ℕ) (hl : 240351 ≤ k) (hh : k < 240401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240401 + ↑n) FourCubeCertificates.PrimeExtra008.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound8 (k : ℕ) (hl : 240401 ≤ k) (hh : k < 240451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240451 + ↑n) FourCubeCertificates.PrimeExtra008.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound9 (k : ℕ) (hl : 240451 ≤ k) (hh : k < 240501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240501 + ↑n) FourCubeCertificates.PrimeExtra008.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound10 (k : ℕ) (hl : 240501 ≤ k) (hh : k < 240551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240551 + ↑n) FourCubeCertificates.PrimeExtra008.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound11 (k : ℕ) (hl : 240551 ≤ k) (hh : k < 240601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240601 + ↑n) FourCubeCertificates.PrimeExtra008.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound12 (k : ℕ) (hl : 240601 ≤ k) (hh : k < 240651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240651 + ↑n) FourCubeCertificates.PrimeExtra008.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound13 (k : ℕ) (hl : 240651 ≤ k) (hh : k < 240701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240701 + ↑n) FourCubeCertificates.PrimeExtra008.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound14 (k : ℕ) (hl : 240701 ≤ k) (hh : k < 240751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240751 + ↑n) FourCubeCertificates.PrimeExtra008.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound15 (k : ℕ) (hl : 240751 ≤ k) (hh : k < 240801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240801 + ↑n) FourCubeCertificates.PrimeExtra008.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound16 (k : ℕ) (hl : 240801 ≤ k) (hh : k < 240851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240851 + ↑n) FourCubeCertificates.PrimeExtra008.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound17 (k : ℕ) (hl : 240851 ≤ k) (hh : k < 240901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240901 + ↑n) FourCubeCertificates.PrimeExtra008.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound18 (k : ℕ) (hl : 240901 ≤ k) (hh : k < 240951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra008.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra008.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (240951 + ↑n) FourCubeCertificates.PrimeExtra008.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra008.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra008.sound19 (k : ℕ) (hl : 240951 ≤ k) (hh : k < 241001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra008.lean`](lean/PrimeExtra008.lean).

### [`PrimeExtra009.lean`](lean/PrimeExtra009.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra009.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245001 + ↑n) FourCubeCertificates.PrimeExtra009.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound0 (k : ℕ) (hl : 245001 ≤ k) (hh : k < 245051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245051 + ↑n) FourCubeCertificates.PrimeExtra009.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound1 (k : ℕ) (hl : 245051 ≤ k) (hh : k < 245101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245101 + ↑n) FourCubeCertificates.PrimeExtra009.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound2 (k : ℕ) (hl : 245101 ≤ k) (hh : k < 245151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245151 + ↑n) FourCubeCertificates.PrimeExtra009.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound3 (k : ℕ) (hl : 245151 ≤ k) (hh : k < 245201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245201 + ↑n) FourCubeCertificates.PrimeExtra009.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound4 (k : ℕ) (hl : 245201 ≤ k) (hh : k < 245251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245251 + ↑n) FourCubeCertificates.PrimeExtra009.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound5 (k : ℕ) (hl : 245251 ≤ k) (hh : k < 245301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245301 + ↑n) FourCubeCertificates.PrimeExtra009.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound6 (k : ℕ) (hl : 245301 ≤ k) (hh : k < 245351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245351 + ↑n) FourCubeCertificates.PrimeExtra009.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound7 (k : ℕ) (hl : 245351 ≤ k) (hh : k < 245401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245401 + ↑n) FourCubeCertificates.PrimeExtra009.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound8 (k : ℕ) (hl : 245401 ≤ k) (hh : k < 245451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245451 + ↑n) FourCubeCertificates.PrimeExtra009.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound9 (k : ℕ) (hl : 245451 ≤ k) (hh : k < 245501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245501 + ↑n) FourCubeCertificates.PrimeExtra009.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound10 (k : ℕ) (hl : 245501 ≤ k) (hh : k < 245551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245551 + ↑n) FourCubeCertificates.PrimeExtra009.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound11 (k : ℕ) (hl : 245551 ≤ k) (hh : k < 245601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245601 + ↑n) FourCubeCertificates.PrimeExtra009.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound12 (k : ℕ) (hl : 245601 ≤ k) (hh : k < 245651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245651 + ↑n) FourCubeCertificates.PrimeExtra009.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound13 (k : ℕ) (hl : 245651 ≤ k) (hh : k < 245701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245701 + ↑n) FourCubeCertificates.PrimeExtra009.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound14 (k : ℕ) (hl : 245701 ≤ k) (hh : k < 245751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245751 + ↑n) FourCubeCertificates.PrimeExtra009.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound15 (k : ℕ) (hl : 245751 ≤ k) (hh : k < 245801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245801 + ↑n) FourCubeCertificates.PrimeExtra009.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound16 (k : ℕ) (hl : 245801 ≤ k) (hh : k < 245851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245851 + ↑n) FourCubeCertificates.PrimeExtra009.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound17 (k : ℕ) (hl : 245851 ≤ k) (hh : k < 245901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245901 + ↑n) FourCubeCertificates.PrimeExtra009.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound18 (k : ℕ) (hl : 245901 ≤ k) (hh : k < 245951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra009.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra009.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (245951 + ↑n) FourCubeCertificates.PrimeExtra009.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra009.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra009.sound19 (k : ℕ) (hl : 245951 ≤ k) (hh : k < 246001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra009.lean`](lean/PrimeExtra009.lean).

### [`PrimeExtra010.lean`](lean/PrimeExtra010.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra010.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250001 + ↑n) FourCubeCertificates.PrimeExtra010.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound0 (k : ℕ) (hl : 250001 ≤ k) (hh : k < 250051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250051 + ↑n) FourCubeCertificates.PrimeExtra010.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound1 (k : ℕ) (hl : 250051 ≤ k) (hh : k < 250101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250101 + ↑n) FourCubeCertificates.PrimeExtra010.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound2 (k : ℕ) (hl : 250101 ≤ k) (hh : k < 250151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250151 + ↑n) FourCubeCertificates.PrimeExtra010.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound3 (k : ℕ) (hl : 250151 ≤ k) (hh : k < 250201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250201 + ↑n) FourCubeCertificates.PrimeExtra010.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound4 (k : ℕ) (hl : 250201 ≤ k) (hh : k < 250251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250251 + ↑n) FourCubeCertificates.PrimeExtra010.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound5 (k : ℕ) (hl : 250251 ≤ k) (hh : k < 250301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250301 + ↑n) FourCubeCertificates.PrimeExtra010.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound6 (k : ℕ) (hl : 250301 ≤ k) (hh : k < 250351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250351 + ↑n) FourCubeCertificates.PrimeExtra010.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound7 (k : ℕ) (hl : 250351 ≤ k) (hh : k < 250401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250401 + ↑n) FourCubeCertificates.PrimeExtra010.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound8 (k : ℕ) (hl : 250401 ≤ k) (hh : k < 250451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250451 + ↑n) FourCubeCertificates.PrimeExtra010.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound9 (k : ℕ) (hl : 250451 ≤ k) (hh : k < 250501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250501 + ↑n) FourCubeCertificates.PrimeExtra010.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound10 (k : ℕ) (hl : 250501 ≤ k) (hh : k < 250551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250551 + ↑n) FourCubeCertificates.PrimeExtra010.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound11 (k : ℕ) (hl : 250551 ≤ k) (hh : k < 250601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250601 + ↑n) FourCubeCertificates.PrimeExtra010.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound12 (k : ℕ) (hl : 250601 ≤ k) (hh : k < 250651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250651 + ↑n) FourCubeCertificates.PrimeExtra010.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound13 (k : ℕ) (hl : 250651 ≤ k) (hh : k < 250701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250701 + ↑n) FourCubeCertificates.PrimeExtra010.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound14 (k : ℕ) (hl : 250701 ≤ k) (hh : k < 250751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250751 + ↑n) FourCubeCertificates.PrimeExtra010.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound15 (k : ℕ) (hl : 250751 ≤ k) (hh : k < 250801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250801 + ↑n) FourCubeCertificates.PrimeExtra010.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound16 (k : ℕ) (hl : 250801 ≤ k) (hh : k < 250851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250851 + ↑n) FourCubeCertificates.PrimeExtra010.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound17 (k : ℕ) (hl : 250851 ≤ k) (hh : k < 250901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250901 + ↑n) FourCubeCertificates.PrimeExtra010.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound18 (k : ℕ) (hl : 250901 ≤ k) (hh : k < 250951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra010.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra010.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (250951 + ↑n) FourCubeCertificates.PrimeExtra010.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra010.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra010.sound19 (k : ℕ) (hl : 250951 ≤ k) (hh : k < 251001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra010.lean`](lean/PrimeExtra010.lean).

### [`PrimeExtra011.lean`](lean/PrimeExtra011.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra011.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255001 + ↑n) FourCubeCertificates.PrimeExtra011.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound0 (k : ℕ) (hl : 255001 ≤ k) (hh : k < 255051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255051 + ↑n) FourCubeCertificates.PrimeExtra011.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound1 (k : ℕ) (hl : 255051 ≤ k) (hh : k < 255101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255101 + ↑n) FourCubeCertificates.PrimeExtra011.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound2 (k : ℕ) (hl : 255101 ≤ k) (hh : k < 255151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255151 + ↑n) FourCubeCertificates.PrimeExtra011.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound3 (k : ℕ) (hl : 255151 ≤ k) (hh : k < 255201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255201 + ↑n) FourCubeCertificates.PrimeExtra011.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound4 (k : ℕ) (hl : 255201 ≤ k) (hh : k < 255251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255251 + ↑n) FourCubeCertificates.PrimeExtra011.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound5 (k : ℕ) (hl : 255251 ≤ k) (hh : k < 255301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255301 + ↑n) FourCubeCertificates.PrimeExtra011.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound6 (k : ℕ) (hl : 255301 ≤ k) (hh : k < 255351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255351 + ↑n) FourCubeCertificates.PrimeExtra011.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound7 (k : ℕ) (hl : 255351 ≤ k) (hh : k < 255401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255401 + ↑n) FourCubeCertificates.PrimeExtra011.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound8 (k : ℕ) (hl : 255401 ≤ k) (hh : k < 255451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255451 + ↑n) FourCubeCertificates.PrimeExtra011.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound9 (k : ℕ) (hl : 255451 ≤ k) (hh : k < 255501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255501 + ↑n) FourCubeCertificates.PrimeExtra011.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound10 (k : ℕ) (hl : 255501 ≤ k) (hh : k < 255551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255551 + ↑n) FourCubeCertificates.PrimeExtra011.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound11 (k : ℕ) (hl : 255551 ≤ k) (hh : k < 255601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255601 + ↑n) FourCubeCertificates.PrimeExtra011.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound12 (k : ℕ) (hl : 255601 ≤ k) (hh : k < 255651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255651 + ↑n) FourCubeCertificates.PrimeExtra011.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound13 (k : ℕ) (hl : 255651 ≤ k) (hh : k < 255701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255701 + ↑n) FourCubeCertificates.PrimeExtra011.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound14 (k : ℕ) (hl : 255701 ≤ k) (hh : k < 255751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255751 + ↑n) FourCubeCertificates.PrimeExtra011.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound15 (k : ℕ) (hl : 255751 ≤ k) (hh : k < 255801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255801 + ↑n) FourCubeCertificates.PrimeExtra011.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound16 (k : ℕ) (hl : 255801 ≤ k) (hh : k < 255851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255851 + ↑n) FourCubeCertificates.PrimeExtra011.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound17 (k : ℕ) (hl : 255851 ≤ k) (hh : k < 255901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255901 + ↑n) FourCubeCertificates.PrimeExtra011.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound18 (k : ℕ) (hl : 255901 ≤ k) (hh : k < 255951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra011.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra011.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (255951 + ↑n) FourCubeCertificates.PrimeExtra011.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra011.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra011.sound19 (k : ℕ) (hl : 255951 ≤ k) (hh : k < 256001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra011.lean`](lean/PrimeExtra011.lean).

### [`PrimeExtra012.lean`](lean/PrimeExtra012.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra012.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260001 + ↑n) FourCubeCertificates.PrimeExtra012.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound0 (k : ℕ) (hl : 260001 ≤ k) (hh : k < 260051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260051 + ↑n) FourCubeCertificates.PrimeExtra012.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound1 (k : ℕ) (hl : 260051 ≤ k) (hh : k < 260101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260101 + ↑n) FourCubeCertificates.PrimeExtra012.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound2 (k : ℕ) (hl : 260101 ≤ k) (hh : k < 260151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260151 + ↑n) FourCubeCertificates.PrimeExtra012.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound3 (k : ℕ) (hl : 260151 ≤ k) (hh : k < 260201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260201 + ↑n) FourCubeCertificates.PrimeExtra012.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound4 (k : ℕ) (hl : 260201 ≤ k) (hh : k < 260251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260251 + ↑n) FourCubeCertificates.PrimeExtra012.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound5 (k : ℕ) (hl : 260251 ≤ k) (hh : k < 260301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260301 + ↑n) FourCubeCertificates.PrimeExtra012.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound6 (k : ℕ) (hl : 260301 ≤ k) (hh : k < 260351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260351 + ↑n) FourCubeCertificates.PrimeExtra012.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound7 (k : ℕ) (hl : 260351 ≤ k) (hh : k < 260401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260401 + ↑n) FourCubeCertificates.PrimeExtra012.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound8 (k : ℕ) (hl : 260401 ≤ k) (hh : k < 260451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260451 + ↑n) FourCubeCertificates.PrimeExtra012.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound9 (k : ℕ) (hl : 260451 ≤ k) (hh : k < 260501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260501 + ↑n) FourCubeCertificates.PrimeExtra012.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound10 (k : ℕ) (hl : 260501 ≤ k) (hh : k < 260551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260551 + ↑n) FourCubeCertificates.PrimeExtra012.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound11 (k : ℕ) (hl : 260551 ≤ k) (hh : k < 260601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260601 + ↑n) FourCubeCertificates.PrimeExtra012.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound12 (k : ℕ) (hl : 260601 ≤ k) (hh : k < 260651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260651 + ↑n) FourCubeCertificates.PrimeExtra012.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound13 (k : ℕ) (hl : 260651 ≤ k) (hh : k < 260701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260701 + ↑n) FourCubeCertificates.PrimeExtra012.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound14 (k : ℕ) (hl : 260701 ≤ k) (hh : k < 260751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260751 + ↑n) FourCubeCertificates.PrimeExtra012.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound15 (k : ℕ) (hl : 260751 ≤ k) (hh : k < 260801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260801 + ↑n) FourCubeCertificates.PrimeExtra012.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound16 (k : ℕ) (hl : 260801 ≤ k) (hh : k < 260851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260851 + ↑n) FourCubeCertificates.PrimeExtra012.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound17 (k : ℕ) (hl : 260851 ≤ k) (hh : k < 260901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260901 + ↑n) FourCubeCertificates.PrimeExtra012.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound18 (k : ℕ) (hl : 260901 ≤ k) (hh : k < 260951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra012.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra012.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (260951 + ↑n) FourCubeCertificates.PrimeExtra012.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra012.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra012.sound19 (k : ℕ) (hl : 260951 ≤ k) (hh : k < 261001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra012.lean`](lean/PrimeExtra012.lean).

### [`PrimeExtra013.lean`](lean/PrimeExtra013.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra013.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265001 + ↑n) FourCubeCertificates.PrimeExtra013.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound0 (k : ℕ) (hl : 265001 ≤ k) (hh : k < 265051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265051 + ↑n) FourCubeCertificates.PrimeExtra013.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound1 (k : ℕ) (hl : 265051 ≤ k) (hh : k < 265101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265101 + ↑n) FourCubeCertificates.PrimeExtra013.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound2 (k : ℕ) (hl : 265101 ≤ k) (hh : k < 265151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265151 + ↑n) FourCubeCertificates.PrimeExtra013.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound3 (k : ℕ) (hl : 265151 ≤ k) (hh : k < 265201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265201 + ↑n) FourCubeCertificates.PrimeExtra013.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound4 (k : ℕ) (hl : 265201 ≤ k) (hh : k < 265251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265251 + ↑n) FourCubeCertificates.PrimeExtra013.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound5 (k : ℕ) (hl : 265251 ≤ k) (hh : k < 265301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265301 + ↑n) FourCubeCertificates.PrimeExtra013.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound6 (k : ℕ) (hl : 265301 ≤ k) (hh : k < 265351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265351 + ↑n) FourCubeCertificates.PrimeExtra013.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound7 (k : ℕ) (hl : 265351 ≤ k) (hh : k < 265401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265401 + ↑n) FourCubeCertificates.PrimeExtra013.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound8 (k : ℕ) (hl : 265401 ≤ k) (hh : k < 265451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265451 + ↑n) FourCubeCertificates.PrimeExtra013.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound9 (k : ℕ) (hl : 265451 ≤ k) (hh : k < 265501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265501 + ↑n) FourCubeCertificates.PrimeExtra013.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound10 (k : ℕ) (hl : 265501 ≤ k) (hh : k < 265551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265551 + ↑n) FourCubeCertificates.PrimeExtra013.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound11 (k : ℕ) (hl : 265551 ≤ k) (hh : k < 265601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265601 + ↑n) FourCubeCertificates.PrimeExtra013.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound12 (k : ℕ) (hl : 265601 ≤ k) (hh : k < 265651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265651 + ↑n) FourCubeCertificates.PrimeExtra013.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound13 (k : ℕ) (hl : 265651 ≤ k) (hh : k < 265701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265701 + ↑n) FourCubeCertificates.PrimeExtra013.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound14 (k : ℕ) (hl : 265701 ≤ k) (hh : k < 265751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265751 + ↑n) FourCubeCertificates.PrimeExtra013.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound15 (k : ℕ) (hl : 265751 ≤ k) (hh : k < 265801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265801 + ↑n) FourCubeCertificates.PrimeExtra013.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound16 (k : ℕ) (hl : 265801 ≤ k) (hh : k < 265851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265851 + ↑n) FourCubeCertificates.PrimeExtra013.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound17 (k : ℕ) (hl : 265851 ≤ k) (hh : k < 265901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265901 + ↑n) FourCubeCertificates.PrimeExtra013.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound18 (k : ℕ) (hl : 265901 ≤ k) (hh : k < 265951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra013.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra013.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (265951 + ↑n) FourCubeCertificates.PrimeExtra013.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra013.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra013.sound19 (k : ℕ) (hl : 265951 ≤ k) (hh : k < 266001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra013.lean`](lean/PrimeExtra013.lean).

### [`PrimeExtra014.lean`](lean/PrimeExtra014.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra014.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270001 + ↑n) FourCubeCertificates.PrimeExtra014.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound0 (k : ℕ) (hl : 270001 ≤ k) (hh : k < 270051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270051 + ↑n) FourCubeCertificates.PrimeExtra014.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound1 (k : ℕ) (hl : 270051 ≤ k) (hh : k < 270101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270101 + ↑n) FourCubeCertificates.PrimeExtra014.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound2 (k : ℕ) (hl : 270101 ≤ k) (hh : k < 270151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270151 + ↑n) FourCubeCertificates.PrimeExtra014.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound3 (k : ℕ) (hl : 270151 ≤ k) (hh : k < 270201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270201 + ↑n) FourCubeCertificates.PrimeExtra014.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound4 (k : ℕ) (hl : 270201 ≤ k) (hh : k < 270251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270251 + ↑n) FourCubeCertificates.PrimeExtra014.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound5 (k : ℕ) (hl : 270251 ≤ k) (hh : k < 270301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270301 + ↑n) FourCubeCertificates.PrimeExtra014.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound6 (k : ℕ) (hl : 270301 ≤ k) (hh : k < 270351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270351 + ↑n) FourCubeCertificates.PrimeExtra014.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound7 (k : ℕ) (hl : 270351 ≤ k) (hh : k < 270401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270401 + ↑n) FourCubeCertificates.PrimeExtra014.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound8 (k : ℕ) (hl : 270401 ≤ k) (hh : k < 270451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270451 + ↑n) FourCubeCertificates.PrimeExtra014.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound9 (k : ℕ) (hl : 270451 ≤ k) (hh : k < 270501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270501 + ↑n) FourCubeCertificates.PrimeExtra014.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound10 (k : ℕ) (hl : 270501 ≤ k) (hh : k < 270551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270551 + ↑n) FourCubeCertificates.PrimeExtra014.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound11 (k : ℕ) (hl : 270551 ≤ k) (hh : k < 270601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270601 + ↑n) FourCubeCertificates.PrimeExtra014.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound12 (k : ℕ) (hl : 270601 ≤ k) (hh : k < 270651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270651 + ↑n) FourCubeCertificates.PrimeExtra014.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound13 (k : ℕ) (hl : 270651 ≤ k) (hh : k < 270701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270701 + ↑n) FourCubeCertificates.PrimeExtra014.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound14 (k : ℕ) (hl : 270701 ≤ k) (hh : k < 270751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270751 + ↑n) FourCubeCertificates.PrimeExtra014.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound15 (k : ℕ) (hl : 270751 ≤ k) (hh : k < 270801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270801 + ↑n) FourCubeCertificates.PrimeExtra014.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound16 (k : ℕ) (hl : 270801 ≤ k) (hh : k < 270851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270851 + ↑n) FourCubeCertificates.PrimeExtra014.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound17 (k : ℕ) (hl : 270851 ≤ k) (hh : k < 270901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270901 + ↑n) FourCubeCertificates.PrimeExtra014.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound18 (k : ℕ) (hl : 270901 ≤ k) (hh : k < 270951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra014.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra014.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (270951 + ↑n) FourCubeCertificates.PrimeExtra014.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra014.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra014.sound19 (k : ℕ) (hl : 270951 ≤ k) (hh : k < 271001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra014.lean`](lean/PrimeExtra014.lean).

### [`PrimeExtra015.lean`](lean/PrimeExtra015.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra015.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275001 + ↑n) FourCubeCertificates.PrimeExtra015.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound0 (k : ℕ) (hl : 275001 ≤ k) (hh : k < 275051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275051 + ↑n) FourCubeCertificates.PrimeExtra015.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound1 (k : ℕ) (hl : 275051 ≤ k) (hh : k < 275101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275101 + ↑n) FourCubeCertificates.PrimeExtra015.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound2 (k : ℕ) (hl : 275101 ≤ k) (hh : k < 275151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275151 + ↑n) FourCubeCertificates.PrimeExtra015.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound3 (k : ℕ) (hl : 275151 ≤ k) (hh : k < 275201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275201 + ↑n) FourCubeCertificates.PrimeExtra015.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound4 (k : ℕ) (hl : 275201 ≤ k) (hh : k < 275251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275251 + ↑n) FourCubeCertificates.PrimeExtra015.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound5 (k : ℕ) (hl : 275251 ≤ k) (hh : k < 275301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275301 + ↑n) FourCubeCertificates.PrimeExtra015.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound6 (k : ℕ) (hl : 275301 ≤ k) (hh : k < 275351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275351 + ↑n) FourCubeCertificates.PrimeExtra015.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound7 (k : ℕ) (hl : 275351 ≤ k) (hh : k < 275401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275401 + ↑n) FourCubeCertificates.PrimeExtra015.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound8 (k : ℕ) (hl : 275401 ≤ k) (hh : k < 275451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275451 + ↑n) FourCubeCertificates.PrimeExtra015.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound9 (k : ℕ) (hl : 275451 ≤ k) (hh : k < 275501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275501 + ↑n) FourCubeCertificates.PrimeExtra015.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound10 (k : ℕ) (hl : 275501 ≤ k) (hh : k < 275551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275551 + ↑n) FourCubeCertificates.PrimeExtra015.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound11 (k : ℕ) (hl : 275551 ≤ k) (hh : k < 275601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275601 + ↑n) FourCubeCertificates.PrimeExtra015.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound12 (k : ℕ) (hl : 275601 ≤ k) (hh : k < 275651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275651 + ↑n) FourCubeCertificates.PrimeExtra015.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound13 (k : ℕ) (hl : 275651 ≤ k) (hh : k < 275701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275701 + ↑n) FourCubeCertificates.PrimeExtra015.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound14 (k : ℕ) (hl : 275701 ≤ k) (hh : k < 275751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275751 + ↑n) FourCubeCertificates.PrimeExtra015.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound15 (k : ℕ) (hl : 275751 ≤ k) (hh : k < 275801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275801 + ↑n) FourCubeCertificates.PrimeExtra015.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound16 (k : ℕ) (hl : 275801 ≤ k) (hh : k < 275851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275851 + ↑n) FourCubeCertificates.PrimeExtra015.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound17 (k : ℕ) (hl : 275851 ≤ k) (hh : k < 275901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275901 + ↑n) FourCubeCertificates.PrimeExtra015.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound18 (k : ℕ) (hl : 275901 ≤ k) (hh : k < 275951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra015.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra015.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (275951 + ↑n) FourCubeCertificates.PrimeExtra015.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra015.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra015.sound19 (k : ℕ) (hl : 275951 ≤ k) (hh : k < 276001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra015.lean`](lean/PrimeExtra015.lean).

### [`PrimeExtra016.lean`](lean/PrimeExtra016.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra016.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280001 + ↑n) FourCubeCertificates.PrimeExtra016.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound0 (k : ℕ) (hl : 280001 ≤ k) (hh : k < 280051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280051 + ↑n) FourCubeCertificates.PrimeExtra016.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound1 (k : ℕ) (hl : 280051 ≤ k) (hh : k < 280101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280101 + ↑n) FourCubeCertificates.PrimeExtra016.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound2 (k : ℕ) (hl : 280101 ≤ k) (hh : k < 280151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280151 + ↑n) FourCubeCertificates.PrimeExtra016.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound3 (k : ℕ) (hl : 280151 ≤ k) (hh : k < 280201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280201 + ↑n) FourCubeCertificates.PrimeExtra016.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound4 (k : ℕ) (hl : 280201 ≤ k) (hh : k < 280251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280251 + ↑n) FourCubeCertificates.PrimeExtra016.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound5 (k : ℕ) (hl : 280251 ≤ k) (hh : k < 280301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280301 + ↑n) FourCubeCertificates.PrimeExtra016.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound6 (k : ℕ) (hl : 280301 ≤ k) (hh : k < 280351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280351 + ↑n) FourCubeCertificates.PrimeExtra016.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound7 (k : ℕ) (hl : 280351 ≤ k) (hh : k < 280401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280401 + ↑n) FourCubeCertificates.PrimeExtra016.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound8 (k : ℕ) (hl : 280401 ≤ k) (hh : k < 280451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280451 + ↑n) FourCubeCertificates.PrimeExtra016.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound9 (k : ℕ) (hl : 280451 ≤ k) (hh : k < 280501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280501 + ↑n) FourCubeCertificates.PrimeExtra016.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound10 (k : ℕ) (hl : 280501 ≤ k) (hh : k < 280551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280551 + ↑n) FourCubeCertificates.PrimeExtra016.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound11 (k : ℕ) (hl : 280551 ≤ k) (hh : k < 280601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280601 + ↑n) FourCubeCertificates.PrimeExtra016.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound12 (k : ℕ) (hl : 280601 ≤ k) (hh : k < 280651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280651 + ↑n) FourCubeCertificates.PrimeExtra016.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound13 (k : ℕ) (hl : 280651 ≤ k) (hh : k < 280701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280701 + ↑n) FourCubeCertificates.PrimeExtra016.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound14 (k : ℕ) (hl : 280701 ≤ k) (hh : k < 280751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280751 + ↑n) FourCubeCertificates.PrimeExtra016.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound15 (k : ℕ) (hl : 280751 ≤ k) (hh : k < 280801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280801 + ↑n) FourCubeCertificates.PrimeExtra016.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound16 (k : ℕ) (hl : 280801 ≤ k) (hh : k < 280851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280851 + ↑n) FourCubeCertificates.PrimeExtra016.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound17 (k : ℕ) (hl : 280851 ≤ k) (hh : k < 280901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280901 + ↑n) FourCubeCertificates.PrimeExtra016.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound18 (k : ℕ) (hl : 280901 ≤ k) (hh : k < 280951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra016.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra016.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (280951 + ↑n) FourCubeCertificates.PrimeExtra016.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra016.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra016.sound19 (k : ℕ) (hl : 280951 ≤ k) (hh : k < 281001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra016.lean`](lean/PrimeExtra016.lean).

### [`PrimeExtra017.lean`](lean/PrimeExtra017.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra017.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285001 + ↑n) FourCubeCertificates.PrimeExtra017.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound0 (k : ℕ) (hl : 285001 ≤ k) (hh : k < 285051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285051 + ↑n) FourCubeCertificates.PrimeExtra017.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound1 (k : ℕ) (hl : 285051 ≤ k) (hh : k < 285101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285101 + ↑n) FourCubeCertificates.PrimeExtra017.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound2 (k : ℕ) (hl : 285101 ≤ k) (hh : k < 285151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285151 + ↑n) FourCubeCertificates.PrimeExtra017.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound3 (k : ℕ) (hl : 285151 ≤ k) (hh : k < 285201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285201 + ↑n) FourCubeCertificates.PrimeExtra017.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound4 (k : ℕ) (hl : 285201 ≤ k) (hh : k < 285251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285251 + ↑n) FourCubeCertificates.PrimeExtra017.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound5 (k : ℕ) (hl : 285251 ≤ k) (hh : k < 285301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285301 + ↑n) FourCubeCertificates.PrimeExtra017.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound6 (k : ℕ) (hl : 285301 ≤ k) (hh : k < 285351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285351 + ↑n) FourCubeCertificates.PrimeExtra017.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound7 (k : ℕ) (hl : 285351 ≤ k) (hh : k < 285401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285401 + ↑n) FourCubeCertificates.PrimeExtra017.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound8 (k : ℕ) (hl : 285401 ≤ k) (hh : k < 285451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285451 + ↑n) FourCubeCertificates.PrimeExtra017.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound9 (k : ℕ) (hl : 285451 ≤ k) (hh : k < 285501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285501 + ↑n) FourCubeCertificates.PrimeExtra017.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound10 (k : ℕ) (hl : 285501 ≤ k) (hh : k < 285551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285551 + ↑n) FourCubeCertificates.PrimeExtra017.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound11 (k : ℕ) (hl : 285551 ≤ k) (hh : k < 285601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285601 + ↑n) FourCubeCertificates.PrimeExtra017.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound12 (k : ℕ) (hl : 285601 ≤ k) (hh : k < 285651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285651 + ↑n) FourCubeCertificates.PrimeExtra017.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound13 (k : ℕ) (hl : 285651 ≤ k) (hh : k < 285701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285701 + ↑n) FourCubeCertificates.PrimeExtra017.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound14 (k : ℕ) (hl : 285701 ≤ k) (hh : k < 285751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285751 + ↑n) FourCubeCertificates.PrimeExtra017.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound15 (k : ℕ) (hl : 285751 ≤ k) (hh : k < 285801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285801 + ↑n) FourCubeCertificates.PrimeExtra017.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound16 (k : ℕ) (hl : 285801 ≤ k) (hh : k < 285851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285851 + ↑n) FourCubeCertificates.PrimeExtra017.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound17 (k : ℕ) (hl : 285851 ≤ k) (hh : k < 285901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285901 + ↑n) FourCubeCertificates.PrimeExtra017.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound18 (k : ℕ) (hl : 285901 ≤ k) (hh : k < 285951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra017.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra017.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (285951 + ↑n) FourCubeCertificates.PrimeExtra017.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra017.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra017.sound19 (k : ℕ) (hl : 285951 ≤ k) (hh : k < 286001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra017.lean`](lean/PrimeExtra017.lean).

### [`PrimeExtra018.lean`](lean/PrimeExtra018.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra018.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290001 + ↑n) FourCubeCertificates.PrimeExtra018.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound0 (k : ℕ) (hl : 290001 ≤ k) (hh : k < 290051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290051 + ↑n) FourCubeCertificates.PrimeExtra018.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound1 (k : ℕ) (hl : 290051 ≤ k) (hh : k < 290101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290101 + ↑n) FourCubeCertificates.PrimeExtra018.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound2 (k : ℕ) (hl : 290101 ≤ k) (hh : k < 290151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290151 + ↑n) FourCubeCertificates.PrimeExtra018.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound3 (k : ℕ) (hl : 290151 ≤ k) (hh : k < 290201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290201 + ↑n) FourCubeCertificates.PrimeExtra018.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound4 (k : ℕ) (hl : 290201 ≤ k) (hh : k < 290251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290251 + ↑n) FourCubeCertificates.PrimeExtra018.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound5 (k : ℕ) (hl : 290251 ≤ k) (hh : k < 290301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290301 + ↑n) FourCubeCertificates.PrimeExtra018.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound6 (k : ℕ) (hl : 290301 ≤ k) (hh : k < 290351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290351 + ↑n) FourCubeCertificates.PrimeExtra018.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound7 (k : ℕ) (hl : 290351 ≤ k) (hh : k < 290401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290401 + ↑n) FourCubeCertificates.PrimeExtra018.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound8 (k : ℕ) (hl : 290401 ≤ k) (hh : k < 290451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290451 + ↑n) FourCubeCertificates.PrimeExtra018.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound9 (k : ℕ) (hl : 290451 ≤ k) (hh : k < 290501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290501 + ↑n) FourCubeCertificates.PrimeExtra018.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound10 (k : ℕ) (hl : 290501 ≤ k) (hh : k < 290551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290551 + ↑n) FourCubeCertificates.PrimeExtra018.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound11 (k : ℕ) (hl : 290551 ≤ k) (hh : k < 290601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290601 + ↑n) FourCubeCertificates.PrimeExtra018.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound12 (k : ℕ) (hl : 290601 ≤ k) (hh : k < 290651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290651 + ↑n) FourCubeCertificates.PrimeExtra018.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound13 (k : ℕ) (hl : 290651 ≤ k) (hh : k < 290701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290701 + ↑n) FourCubeCertificates.PrimeExtra018.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound14 (k : ℕ) (hl : 290701 ≤ k) (hh : k < 290751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290751 + ↑n) FourCubeCertificates.PrimeExtra018.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound15 (k : ℕ) (hl : 290751 ≤ k) (hh : k < 290801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290801 + ↑n) FourCubeCertificates.PrimeExtra018.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound16 (k : ℕ) (hl : 290801 ≤ k) (hh : k < 290851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290851 + ↑n) FourCubeCertificates.PrimeExtra018.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound17 (k : ℕ) (hl : 290851 ≤ k) (hh : k < 290901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290901 + ↑n) FourCubeCertificates.PrimeExtra018.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound18 (k : ℕ) (hl : 290901 ≤ k) (hh : k < 290951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra018.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra018.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (290951 + ↑n) FourCubeCertificates.PrimeExtra018.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra018.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra018.sound19 (k : ℕ) (hl : 290951 ≤ k) (hh : k < 291001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra018.lean`](lean/PrimeExtra018.lean).

### [`PrimeExtra019.lean`](lean/PrimeExtra019.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra019.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295001 + ↑n) FourCubeCertificates.PrimeExtra019.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound0 (k : ℕ) (hl : 295001 ≤ k) (hh : k < 295051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295051 + ↑n) FourCubeCertificates.PrimeExtra019.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound1 (k : ℕ) (hl : 295051 ≤ k) (hh : k < 295101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295101 + ↑n) FourCubeCertificates.PrimeExtra019.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound2 (k : ℕ) (hl : 295101 ≤ k) (hh : k < 295151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295151 + ↑n) FourCubeCertificates.PrimeExtra019.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound3 (k : ℕ) (hl : 295151 ≤ k) (hh : k < 295201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295201 + ↑n) FourCubeCertificates.PrimeExtra019.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound4 (k : ℕ) (hl : 295201 ≤ k) (hh : k < 295251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295251 + ↑n) FourCubeCertificates.PrimeExtra019.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound5 (k : ℕ) (hl : 295251 ≤ k) (hh : k < 295301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295301 + ↑n) FourCubeCertificates.PrimeExtra019.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound6 (k : ℕ) (hl : 295301 ≤ k) (hh : k < 295351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295351 + ↑n) FourCubeCertificates.PrimeExtra019.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound7 (k : ℕ) (hl : 295351 ≤ k) (hh : k < 295401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295401 + ↑n) FourCubeCertificates.PrimeExtra019.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound8 (k : ℕ) (hl : 295401 ≤ k) (hh : k < 295451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295451 + ↑n) FourCubeCertificates.PrimeExtra019.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound9 (k : ℕ) (hl : 295451 ≤ k) (hh : k < 295501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295501 + ↑n) FourCubeCertificates.PrimeExtra019.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound10 (k : ℕ) (hl : 295501 ≤ k) (hh : k < 295551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295551 + ↑n) FourCubeCertificates.PrimeExtra019.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound11 (k : ℕ) (hl : 295551 ≤ k) (hh : k < 295601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295601 + ↑n) FourCubeCertificates.PrimeExtra019.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound12 (k : ℕ) (hl : 295601 ≤ k) (hh : k < 295651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295651 + ↑n) FourCubeCertificates.PrimeExtra019.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound13 (k : ℕ) (hl : 295651 ≤ k) (hh : k < 295701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295701 + ↑n) FourCubeCertificates.PrimeExtra019.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound14 (k : ℕ) (hl : 295701 ≤ k) (hh : k < 295751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295751 + ↑n) FourCubeCertificates.PrimeExtra019.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound15 (k : ℕ) (hl : 295751 ≤ k) (hh : k < 295801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295801 + ↑n) FourCubeCertificates.PrimeExtra019.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound16 (k : ℕ) (hl : 295801 ≤ k) (hh : k < 295851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295851 + ↑n) FourCubeCertificates.PrimeExtra019.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound17 (k : ℕ) (hl : 295851 ≤ k) (hh : k < 295901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295901 + ↑n) FourCubeCertificates.PrimeExtra019.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound18 (k : ℕ) (hl : 295901 ≤ k) (hh : k < 295951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra019.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra019.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (295951 + ↑n) FourCubeCertificates.PrimeExtra019.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra019.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra019.sound19 (k : ℕ) (hl : 295951 ≤ k) (hh : k < 296001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra019.lean`](lean/PrimeExtra019.lean).

### [`PrimeExtra020.lean`](lean/PrimeExtra020.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra020.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300001 + ↑n) FourCubeCertificates.PrimeExtra020.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound0 (k : ℕ) (hl : 300001 ≤ k) (hh : k < 300051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300051 + ↑n) FourCubeCertificates.PrimeExtra020.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound1 (k : ℕ) (hl : 300051 ≤ k) (hh : k < 300101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300101 + ↑n) FourCubeCertificates.PrimeExtra020.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound2 (k : ℕ) (hl : 300101 ≤ k) (hh : k < 300151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300151 + ↑n) FourCubeCertificates.PrimeExtra020.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound3 (k : ℕ) (hl : 300151 ≤ k) (hh : k < 300201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300201 + ↑n) FourCubeCertificates.PrimeExtra020.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound4 (k : ℕ) (hl : 300201 ≤ k) (hh : k < 300251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300251 + ↑n) FourCubeCertificates.PrimeExtra020.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound5 (k : ℕ) (hl : 300251 ≤ k) (hh : k < 300301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300301 + ↑n) FourCubeCertificates.PrimeExtra020.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound6 (k : ℕ) (hl : 300301 ≤ k) (hh : k < 300351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300351 + ↑n) FourCubeCertificates.PrimeExtra020.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound7 (k : ℕ) (hl : 300351 ≤ k) (hh : k < 300401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300401 + ↑n) FourCubeCertificates.PrimeExtra020.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound8 (k : ℕ) (hl : 300401 ≤ k) (hh : k < 300451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300451 + ↑n) FourCubeCertificates.PrimeExtra020.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound9 (k : ℕ) (hl : 300451 ≤ k) (hh : k < 300501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300501 + ↑n) FourCubeCertificates.PrimeExtra020.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound10 (k : ℕ) (hl : 300501 ≤ k) (hh : k < 300551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300551 + ↑n) FourCubeCertificates.PrimeExtra020.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound11 (k : ℕ) (hl : 300551 ≤ k) (hh : k < 300601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300601 + ↑n) FourCubeCertificates.PrimeExtra020.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound12 (k : ℕ) (hl : 300601 ≤ k) (hh : k < 300651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300651 + ↑n) FourCubeCertificates.PrimeExtra020.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound13 (k : ℕ) (hl : 300651 ≤ k) (hh : k < 300701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300701 + ↑n) FourCubeCertificates.PrimeExtra020.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound14 (k : ℕ) (hl : 300701 ≤ k) (hh : k < 300751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300751 + ↑n) FourCubeCertificates.PrimeExtra020.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound15 (k : ℕ) (hl : 300751 ≤ k) (hh : k < 300801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300801 + ↑n) FourCubeCertificates.PrimeExtra020.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound16 (k : ℕ) (hl : 300801 ≤ k) (hh : k < 300851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300851 + ↑n) FourCubeCertificates.PrimeExtra020.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound17 (k : ℕ) (hl : 300851 ≤ k) (hh : k < 300901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300901 + ↑n) FourCubeCertificates.PrimeExtra020.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound18 (k : ℕ) (hl : 300901 ≤ k) (hh : k < 300951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra020.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra020.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (300951 + ↑n) FourCubeCertificates.PrimeExtra020.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra020.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra020.sound19 (k : ℕ) (hl : 300951 ≤ k) (hh : k < 301001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra020.lean`](lean/PrimeExtra020.lean).

### [`PrimeExtra021.lean`](lean/PrimeExtra021.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra021.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305001 + ↑n) FourCubeCertificates.PrimeExtra021.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound0 (k : ℕ) (hl : 305001 ≤ k) (hh : k < 305051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305051 + ↑n) FourCubeCertificates.PrimeExtra021.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound1 (k : ℕ) (hl : 305051 ≤ k) (hh : k < 305101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305101 + ↑n) FourCubeCertificates.PrimeExtra021.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound2 (k : ℕ) (hl : 305101 ≤ k) (hh : k < 305151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305151 + ↑n) FourCubeCertificates.PrimeExtra021.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound3 (k : ℕ) (hl : 305151 ≤ k) (hh : k < 305201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305201 + ↑n) FourCubeCertificates.PrimeExtra021.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound4 (k : ℕ) (hl : 305201 ≤ k) (hh : k < 305251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305251 + ↑n) FourCubeCertificates.PrimeExtra021.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound5 (k : ℕ) (hl : 305251 ≤ k) (hh : k < 305301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305301 + ↑n) FourCubeCertificates.PrimeExtra021.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound6 (k : ℕ) (hl : 305301 ≤ k) (hh : k < 305351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305351 + ↑n) FourCubeCertificates.PrimeExtra021.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound7 (k : ℕ) (hl : 305351 ≤ k) (hh : k < 305401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305401 + ↑n) FourCubeCertificates.PrimeExtra021.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound8 (k : ℕ) (hl : 305401 ≤ k) (hh : k < 305451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305451 + ↑n) FourCubeCertificates.PrimeExtra021.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound9 (k : ℕ) (hl : 305451 ≤ k) (hh : k < 305501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305501 + ↑n) FourCubeCertificates.PrimeExtra021.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound10 (k : ℕ) (hl : 305501 ≤ k) (hh : k < 305551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305551 + ↑n) FourCubeCertificates.PrimeExtra021.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound11 (k : ℕ) (hl : 305551 ≤ k) (hh : k < 305601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305601 + ↑n) FourCubeCertificates.PrimeExtra021.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound12 (k : ℕ) (hl : 305601 ≤ k) (hh : k < 305651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305651 + ↑n) FourCubeCertificates.PrimeExtra021.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound13 (k : ℕ) (hl : 305651 ≤ k) (hh : k < 305701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305701 + ↑n) FourCubeCertificates.PrimeExtra021.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound14 (k : ℕ) (hl : 305701 ≤ k) (hh : k < 305751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305751 + ↑n) FourCubeCertificates.PrimeExtra021.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound15 (k : ℕ) (hl : 305751 ≤ k) (hh : k < 305801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305801 + ↑n) FourCubeCertificates.PrimeExtra021.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound16 (k : ℕ) (hl : 305801 ≤ k) (hh : k < 305851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305851 + ↑n) FourCubeCertificates.PrimeExtra021.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound17 (k : ℕ) (hl : 305851 ≤ k) (hh : k < 305901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305901 + ↑n) FourCubeCertificates.PrimeExtra021.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound18 (k : ℕ) (hl : 305901 ≤ k) (hh : k < 305951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra021.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra021.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (305951 + ↑n) FourCubeCertificates.PrimeExtra021.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra021.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra021.sound19 (k : ℕ) (hl : 305951 ≤ k) (hh : k < 306001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra021.lean`](lean/PrimeExtra021.lean).

### [`PrimeExtra022.lean`](lean/PrimeExtra022.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra022.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310001 + ↑n) FourCubeCertificates.PrimeExtra022.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound0 (k : ℕ) (hl : 310001 ≤ k) (hh : k < 310051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310051 + ↑n) FourCubeCertificates.PrimeExtra022.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound1 (k : ℕ) (hl : 310051 ≤ k) (hh : k < 310101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310101 + ↑n) FourCubeCertificates.PrimeExtra022.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound2 (k : ℕ) (hl : 310101 ≤ k) (hh : k < 310151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310151 + ↑n) FourCubeCertificates.PrimeExtra022.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound3 (k : ℕ) (hl : 310151 ≤ k) (hh : k < 310201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310201 + ↑n) FourCubeCertificates.PrimeExtra022.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound4 (k : ℕ) (hl : 310201 ≤ k) (hh : k < 310251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310251 + ↑n) FourCubeCertificates.PrimeExtra022.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound5 (k : ℕ) (hl : 310251 ≤ k) (hh : k < 310301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310301 + ↑n) FourCubeCertificates.PrimeExtra022.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound6 (k : ℕ) (hl : 310301 ≤ k) (hh : k < 310351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310351 + ↑n) FourCubeCertificates.PrimeExtra022.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound7 (k : ℕ) (hl : 310351 ≤ k) (hh : k < 310401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310401 + ↑n) FourCubeCertificates.PrimeExtra022.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound8 (k : ℕ) (hl : 310401 ≤ k) (hh : k < 310451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310451 + ↑n) FourCubeCertificates.PrimeExtra022.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound9 (k : ℕ) (hl : 310451 ≤ k) (hh : k < 310501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310501 + ↑n) FourCubeCertificates.PrimeExtra022.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound10 (k : ℕ) (hl : 310501 ≤ k) (hh : k < 310551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310551 + ↑n) FourCubeCertificates.PrimeExtra022.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound11 (k : ℕ) (hl : 310551 ≤ k) (hh : k < 310601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310601 + ↑n) FourCubeCertificates.PrimeExtra022.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound12 (k : ℕ) (hl : 310601 ≤ k) (hh : k < 310651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310651 + ↑n) FourCubeCertificates.PrimeExtra022.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound13 (k : ℕ) (hl : 310651 ≤ k) (hh : k < 310701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310701 + ↑n) FourCubeCertificates.PrimeExtra022.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound14 (k : ℕ) (hl : 310701 ≤ k) (hh : k < 310751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310751 + ↑n) FourCubeCertificates.PrimeExtra022.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound15 (k : ℕ) (hl : 310751 ≤ k) (hh : k < 310801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310801 + ↑n) FourCubeCertificates.PrimeExtra022.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound16 (k : ℕ) (hl : 310801 ≤ k) (hh : k < 310851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310851 + ↑n) FourCubeCertificates.PrimeExtra022.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound17 (k : ℕ) (hl : 310851 ≤ k) (hh : k < 310901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310901 + ↑n) FourCubeCertificates.PrimeExtra022.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound18 (k : ℕ) (hl : 310901 ≤ k) (hh : k < 310951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra022.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra022.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (310951 + ↑n) FourCubeCertificates.PrimeExtra022.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra022.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra022.sound19 (k : ℕ) (hl : 310951 ≤ k) (hh : k < 311001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra022.lean`](lean/PrimeExtra022.lean).

### [`PrimeExtra023.lean`](lean/PrimeExtra023.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra023.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315001 + ↑n) FourCubeCertificates.PrimeExtra023.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound0 (k : ℕ) (hl : 315001 ≤ k) (hh : k < 315051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315051 + ↑n) FourCubeCertificates.PrimeExtra023.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound1 (k : ℕ) (hl : 315051 ≤ k) (hh : k < 315101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315101 + ↑n) FourCubeCertificates.PrimeExtra023.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound2 (k : ℕ) (hl : 315101 ≤ k) (hh : k < 315151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315151 + ↑n) FourCubeCertificates.PrimeExtra023.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound3 (k : ℕ) (hl : 315151 ≤ k) (hh : k < 315201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315201 + ↑n) FourCubeCertificates.PrimeExtra023.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound4 (k : ℕ) (hl : 315201 ≤ k) (hh : k < 315251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315251 + ↑n) FourCubeCertificates.PrimeExtra023.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound5 (k : ℕ) (hl : 315251 ≤ k) (hh : k < 315301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315301 + ↑n) FourCubeCertificates.PrimeExtra023.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound6 (k : ℕ) (hl : 315301 ≤ k) (hh : k < 315351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315351 + ↑n) FourCubeCertificates.PrimeExtra023.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound7 (k : ℕ) (hl : 315351 ≤ k) (hh : k < 315401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315401 + ↑n) FourCubeCertificates.PrimeExtra023.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound8 (k : ℕ) (hl : 315401 ≤ k) (hh : k < 315451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315451 + ↑n) FourCubeCertificates.PrimeExtra023.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound9 (k : ℕ) (hl : 315451 ≤ k) (hh : k < 315501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315501 + ↑n) FourCubeCertificates.PrimeExtra023.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound10 (k : ℕ) (hl : 315501 ≤ k) (hh : k < 315551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315551 + ↑n) FourCubeCertificates.PrimeExtra023.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound11 (k : ℕ) (hl : 315551 ≤ k) (hh : k < 315601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315601 + ↑n) FourCubeCertificates.PrimeExtra023.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound12 (k : ℕ) (hl : 315601 ≤ k) (hh : k < 315651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315651 + ↑n) FourCubeCertificates.PrimeExtra023.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound13 (k : ℕ) (hl : 315651 ≤ k) (hh : k < 315701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315701 + ↑n) FourCubeCertificates.PrimeExtra023.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound14 (k : ℕ) (hl : 315701 ≤ k) (hh : k < 315751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315751 + ↑n) FourCubeCertificates.PrimeExtra023.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound15 (k : ℕ) (hl : 315751 ≤ k) (hh : k < 315801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315801 + ↑n) FourCubeCertificates.PrimeExtra023.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound16 (k : ℕ) (hl : 315801 ≤ k) (hh : k < 315851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315851 + ↑n) FourCubeCertificates.PrimeExtra023.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound17 (k : ℕ) (hl : 315851 ≤ k) (hh : k < 315901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315901 + ↑n) FourCubeCertificates.PrimeExtra023.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound18 (k : ℕ) (hl : 315901 ≤ k) (hh : k < 315951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra023.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra023.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (315951 + ↑n) FourCubeCertificates.PrimeExtra023.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra023.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra023.sound19 (k : ℕ) (hl : 315951 ≤ k) (hh : k < 316001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra023.lean`](lean/PrimeExtra023.lean).

### [`PrimeExtra024.lean`](lean/PrimeExtra024.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

- `FourCubeCertificates.PrimeExtra024.valid0` · line 60 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid0 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320001 + ↑n) FourCubeCertificates.PrimeExtra024.data0[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound0` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound0 (k : ℕ) (hl : 320001 ≤ k) (hh : k < 320051) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid1` · line 119 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid1 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320051 + ↑n) FourCubeCertificates.PrimeExtra024.data1[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound1` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound1 (k : ℕ) (hl : 320051 ≤ k) (hh : k < 320101) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid2` · line 178 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid2 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320101 + ↑n) FourCubeCertificates.PrimeExtra024.data2[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound2 (k : ℕ) (hl : 320101 ≤ k) (hh : k < 320151) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid3` · line 237 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid3 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320151 + ↑n) FourCubeCertificates.PrimeExtra024.data3[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound3` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound3 (k : ℕ) (hl : 320151 ≤ k) (hh : k < 320201) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid4` · line 296 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid4 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320201 + ↑n) FourCubeCertificates.PrimeExtra024.data4[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound4` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound4 (k : ℕ) (hl : 320201 ≤ k) (hh : k < 320251) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid5` · line 355 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid5 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320251 + ↑n) FourCubeCertificates.PrimeExtra024.data5[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound5` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound5 (k : ℕ) (hl : 320251 ≤ k) (hh : k < 320301) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid6` · line 414 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid6 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320301 + ↑n) FourCubeCertificates.PrimeExtra024.data6[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound6` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound6 (k : ℕ) (hl : 320301 ≤ k) (hh : k < 320351) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid7` · line 473 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid7 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320351 + ↑n) FourCubeCertificates.PrimeExtra024.data7[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound7` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound7 (k : ℕ) (hl : 320351 ≤ k) (hh : k < 320401) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid8` · line 532 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid8 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320401 + ↑n) FourCubeCertificates.PrimeExtra024.data8[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound8` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound8 (k : ℕ) (hl : 320401 ≤ k) (hh : k < 320451) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid9` · line 591 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid9 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320451 + ↑n) FourCubeCertificates.PrimeExtra024.data9[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound9` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound9 (k : ℕ) (hl : 320451 ≤ k) (hh : k < 320501) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid10` · line 650 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid10 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320501 + ↑n) FourCubeCertificates.PrimeExtra024.data10[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound10` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound10 (k : ℕ) (hl : 320501 ≤ k) (hh : k < 320551) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid11` · line 709 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid11 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320551 + ↑n) FourCubeCertificates.PrimeExtra024.data11[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound11` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound11 (k : ℕ) (hl : 320551 ≤ k) (hh : k < 320601) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid12` · line 768 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid12 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320601 + ↑n) FourCubeCertificates.PrimeExtra024.data12[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound12` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound12 (k : ℕ) (hl : 320601 ≤ k) (hh : k < 320651) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid13` · line 827 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid13 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320651 + ↑n) FourCubeCertificates.PrimeExtra024.data13[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound13` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound13 (k : ℕ) (hl : 320651 ≤ k) (hh : k < 320701) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid14` · line 886 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid14 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320701 + ↑n) FourCubeCertificates.PrimeExtra024.data14[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound14` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound14 (k : ℕ) (hl : 320701 ≤ k) (hh : k < 320751) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid15` · line 945 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid15 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320751 + ↑n) FourCubeCertificates.PrimeExtra024.data15[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound15` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound15 (k : ℕ) (hl : 320751 ≤ k) (hh : k < 320801) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid16` · line 1004 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid16 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320801 + ↑n) FourCubeCertificates.PrimeExtra024.data16[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound16` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound16 (k : ℕ) (hl : 320801 ≤ k) (hh : k < 320851) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid17` · line 1063 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid17 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320851 + ↑n) FourCubeCertificates.PrimeExtra024.data17[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound17` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound17 (k : ℕ) (hl : 320851 ≤ k) (hh : k < 320901) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid18` · line 1122 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid18 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320901 + ↑n) FourCubeCertificates.PrimeExtra024.data18[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound18` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound18 (k : ℕ) (hl : 320901 ≤ k) (hh : k < 320951) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

- `FourCubeCertificates.PrimeExtra024.valid19` · line 1181 · verified · axioms `propext`

```lean
FourCubeCertificates.PrimeExtra024.valid19 (n : Fin 50) :
  FourCubeCertificates.PrimeCertificate (320951 + ↑n) FourCubeCertificates.PrimeExtra024.data19[↑n]!
```

- `FourCubeCertificates.PrimeExtra024.sound19` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourCubeCertificates.PrimeExtra024.sound19 (k : ℕ) (hl : 320951 ≤ k) (hh : k < 321001) (hp : Nat.Prime k) :
  FourCubeCertificates.HasCubes k
```

161 more declarations are in [`PrimeExtra024.lean`](lean/PrimeExtra024.lean).

### [`PrimeExtra025.lean`](lean/PrimeExtra025.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra025.lean`](lean/PrimeExtra025.lean).

### [`PrimeExtra026.lean`](lean/PrimeExtra026.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra026.lean`](lean/PrimeExtra026.lean).

### [`PrimeExtra027.lean`](lean/PrimeExtra027.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra027.lean`](lean/PrimeExtra027.lean).

### [`PrimeExtra028.lean`](lean/PrimeExtra028.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra028.lean`](lean/PrimeExtra028.lean).

### [`PrimeExtra029.lean`](lean/PrimeExtra029.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra029.lean`](lean/PrimeExtra029.lean).

### [`PrimeExtra030.lean`](lean/PrimeExtra030.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra030.lean`](lean/PrimeExtra030.lean).

### [`PrimeExtra031.lean`](lean/PrimeExtra031.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra031.lean`](lean/PrimeExtra031.lean).

### [`PrimeExtra032.lean`](lean/PrimeExtra032.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra032.lean`](lean/PrimeExtra032.lean).

### [`PrimeExtra033.lean`](lean/PrimeExtra033.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra033.lean`](lean/PrimeExtra033.lean).

### [`PrimeExtra034.lean`](lean/PrimeExtra034.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra034.lean`](lean/PrimeExtra034.lean).

### [`PrimeExtra035.lean`](lean/PrimeExtra035.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra035.lean`](lean/PrimeExtra035.lean).

### [`PrimeExtra036.lean`](lean/PrimeExtra036.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra036.lean`](lean/PrimeExtra036.lean).

### [`PrimeExtra037.lean`](lean/PrimeExtra037.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra037.lean`](lean/PrimeExtra037.lean).

### [`PrimeExtra038.lean`](lean/PrimeExtra038.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra038.lean`](lean/PrimeExtra038.lean).

### [`PrimeExtra039.lean`](lean/PrimeExtra039.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra039.lean`](lean/PrimeExtra039.lean).

### [`PrimeExtra040.lean`](lean/PrimeExtra040.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra040.lean`](lean/PrimeExtra040.lean).

### [`PrimeExtra041.lean`](lean/PrimeExtra041.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra041.lean`](lean/PrimeExtra041.lean).

### [`PrimeExtra042.lean`](lean/PrimeExtra042.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra042.lean`](lean/PrimeExtra042.lean).

### [`PrimeExtra043.lean`](lean/PrimeExtra043.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra043.lean`](lean/PrimeExtra043.lean).

### [`PrimeExtra044.lean`](lean/PrimeExtra044.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra044.lean`](lean/PrimeExtra044.lean).

### [`PrimeExtra045.lean`](lean/PrimeExtra045.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra045.lean`](lean/PrimeExtra045.lean).

### [`PrimeExtra046.lean`](lean/PrimeExtra046.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra046.lean`](lean/PrimeExtra046.lean).

### [`PrimeExtra047.lean`](lean/PrimeExtra047.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra047.lean`](lean/PrimeExtra047.lean).

### [`PrimeExtra048.lean`](lean/PrimeExtra048.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra048.lean`](lean/PrimeExtra048.lean).

### [`PrimeExtra049.lean`](lean/PrimeExtra049.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra049.lean`](lean/PrimeExtra049.lean).

### [`PrimeExtra050.lean`](lean/PrimeExtra050.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra050.lean`](lean/PrimeExtra050.lean).

### [`PrimeExtra051.lean`](lean/PrimeExtra051.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra051.lean`](lean/PrimeExtra051.lean).

### [`PrimeExtra052.lean`](lean/PrimeExtra052.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra052.lean`](lean/PrimeExtra052.lean).

### [`PrimeExtra053.lean`](lean/PrimeExtra053.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra053.lean`](lean/PrimeExtra053.lean).

### [`PrimeExtra054.lean`](lean/PrimeExtra054.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra054.lean`](lean/PrimeExtra054.lean).

### [`PrimeExtra055.lean`](lean/PrimeExtra055.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra055.lean`](lean/PrimeExtra055.lean).

### [`PrimeExtra056.lean`](lean/PrimeExtra056.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra056.lean`](lean/PrimeExtra056.lean).

### [`PrimeExtra057.lean`](lean/PrimeExtra057.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra057.lean`](lean/PrimeExtra057.lean).

### [`PrimeExtra058.lean`](lean/PrimeExtra058.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra058.lean`](lean/PrimeExtra058.lean).

### [`PrimeExtra059.lean`](lean/PrimeExtra059.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra059.lean`](lean/PrimeExtra059.lean).

### [`PrimeExtra060.lean`](lean/PrimeExtra060.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra060.lean`](lean/PrimeExtra060.lean).

### [`PrimeExtra061.lean`](lean/PrimeExtra061.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra061.lean`](lean/PrimeExtra061.lean).

### [`PrimeExtra062.lean`](lean/PrimeExtra062.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra062.lean`](lean/PrimeExtra062.lean).

### [`PrimeExtra063.lean`](lean/PrimeExtra063.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra063.lean`](lean/PrimeExtra063.lean).

### [`PrimeExtra064.lean`](lean/PrimeExtra064.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra064.lean`](lean/PrimeExtra064.lean).

### [`PrimeExtra065.lean`](lean/PrimeExtra065.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra065.lean`](lean/PrimeExtra065.lean).

### [`PrimeExtra066.lean`](lean/PrimeExtra066.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra066.lean`](lean/PrimeExtra066.lean).

### [`PrimeExtra067.lean`](lean/PrimeExtra067.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra067.lean`](lean/PrimeExtra067.lean).

### [`PrimeExtra068.lean`](lean/PrimeExtra068.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra068.lean`](lean/PrimeExtra068.lean).

### [`PrimeExtra069.lean`](lean/PrimeExtra069.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra069.lean`](lean/PrimeExtra069.lean).

### [`PrimeExtra070.lean`](lean/PrimeExtra070.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra070.lean`](lean/PrimeExtra070.lean).

### [`PrimeExtra071.lean`](lean/PrimeExtra071.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra071.lean`](lean/PrimeExtra071.lean).

### [`PrimeExtra072.lean`](lean/PrimeExtra072.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra072.lean`](lean/PrimeExtra072.lean).

### [`PrimeExtra073.lean`](lean/PrimeExtra073.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra073.lean`](lean/PrimeExtra073.lean).

### [`PrimeExtra074.lean`](lean/PrimeExtra074.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra074.lean`](lean/PrimeExtra074.lean).

### [`PrimeExtra075.lean`](lean/PrimeExtra075.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra075.lean`](lean/PrimeExtra075.lean).

### [`PrimeExtra076.lean`](lean/PrimeExtra076.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra076.lean`](lean/PrimeExtra076.lean).

### [`PrimeExtra077.lean`](lean/PrimeExtra077.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra077.lean`](lean/PrimeExtra077.lean).

### [`PrimeExtra078.lean`](lean/PrimeExtra078.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra078.lean`](lean/PrimeExtra078.lean).

### [`PrimeExtra079.lean`](lean/PrimeExtra079.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra079.lean`](lean/PrimeExtra079.lean).

### [`PrimeExtra080.lean`](lean/PrimeExtra080.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra080.lean`](lean/PrimeExtra080.lean).

### [`PrimeExtra081.lean`](lean/PrimeExtra081.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra081.lean`](lean/PrimeExtra081.lean).

### [`PrimeExtra082.lean`](lean/PrimeExtra082.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra082.lean`](lean/PrimeExtra082.lean).

### [`PrimeExtra083.lean`](lean/PrimeExtra083.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra083.lean`](lean/PrimeExtra083.lean).

### [`PrimeExtra084.lean`](lean/PrimeExtra084.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra084.lean`](lean/PrimeExtra084.lean).

### [`PrimeExtra085.lean`](lean/PrimeExtra085.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra085.lean`](lean/PrimeExtra085.lean).

### [`PrimeExtra086.lean`](lean/PrimeExtra086.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra086.lean`](lean/PrimeExtra086.lean).

### [`PrimeExtra087.lean`](lean/PrimeExtra087.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra087.lean`](lean/PrimeExtra087.lean).

### [`PrimeExtra088.lean`](lean/PrimeExtra088.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra088.lean`](lean/PrimeExtra088.lean).

### [`PrimeExtra089.lean`](lean/PrimeExtra089.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra089.lean`](lean/PrimeExtra089.lean).

### [`PrimeExtra090.lean`](lean/PrimeExtra090.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra090.lean`](lean/PrimeExtra090.lean).

### [`PrimeExtra091.lean`](lean/PrimeExtra091.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra091.lean`](lean/PrimeExtra091.lean).

### [`PrimeExtra092.lean`](lean/PrimeExtra092.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra092.lean`](lean/PrimeExtra092.lean).

### [`PrimeExtra093.lean`](lean/PrimeExtra093.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra093.lean`](lean/PrimeExtra093.lean).

### [`PrimeExtra094.lean`](lean/PrimeExtra094.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra094.lean`](lean/PrimeExtra094.lean).

### [`PrimeExtra095.lean`](lean/PrimeExtra095.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra095.lean`](lean/PrimeExtra095.lean).

### [`PrimeExtra096.lean`](lean/PrimeExtra096.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra096.lean`](lean/PrimeExtra096.lean).

### [`PrimeExtra097.lean`](lean/PrimeExtra097.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra097.lean`](lean/PrimeExtra097.lean).

### [`PrimeExtra098.lean`](lean/PrimeExtra098.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra098.lean`](lean/PrimeExtra098.lean).

### [`PrimeExtra099.lean`](lean/PrimeExtra099.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra099.lean`](lean/PrimeExtra099.lean).

### [`PrimeExtra100.lean`](lean/PrimeExtra100.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra100.lean`](lean/PrimeExtra100.lean).

### [`PrimeExtra101.lean`](lean/PrimeExtra101.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra101.lean`](lean/PrimeExtra101.lean).

### [`PrimeExtra102.lean`](lean/PrimeExtra102.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra102.lean`](lean/PrimeExtra102.lean).

### [`PrimeExtra103.lean`](lean/PrimeExtra103.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra103.lean`](lean/PrimeExtra103.lean).

### [`PrimeExtra104.lean`](lean/PrimeExtra104.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra104.lean`](lean/PrimeExtra104.lean).

### [`PrimeExtra105.lean`](lean/PrimeExtra105.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra105.lean`](lean/PrimeExtra105.lean).

### [`PrimeExtra106.lean`](lean/PrimeExtra106.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra106.lean`](lean/PrimeExtra106.lean).

### [`PrimeExtra107.lean`](lean/PrimeExtra107.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra107.lean`](lean/PrimeExtra107.lean).

### [`PrimeExtra108.lean`](lean/PrimeExtra108.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra108.lean`](lean/PrimeExtra108.lean).

### [`PrimeExtra109.lean`](lean/PrimeExtra109.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra109.lean`](lean/PrimeExtra109.lean).

### [`PrimeExtra110.lean`](lean/PrimeExtra110.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra110.lean`](lean/PrimeExtra110.lean).

### [`PrimeExtra111.lean`](lean/PrimeExtra111.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra111.lean`](lean/PrimeExtra111.lean).

### [`PrimeExtra112.lean`](lean/PrimeExtra112.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra112.lean`](lean/PrimeExtra112.lean).

### [`PrimeExtra113.lean`](lean/PrimeExtra113.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra113.lean`](lean/PrimeExtra113.lean).

### [`PrimeExtra114.lean`](lean/PrimeExtra114.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra114.lean`](lean/PrimeExtra114.lean).

### [`PrimeExtra115.lean`](lean/PrimeExtra115.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra115.lean`](lean/PrimeExtra115.lean).

### [`PrimeExtra116.lean`](lean/PrimeExtra116.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra116.lean`](lean/PrimeExtra116.lean).

### [`PrimeExtra117.lean`](lean/PrimeExtra117.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra117.lean`](lean/PrimeExtra117.lean).

### [`PrimeExtra118.lean`](lean/PrimeExtra118.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra118.lean`](lean/PrimeExtra118.lean).

### [`PrimeExtra119.lean`](lean/PrimeExtra119.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra119.lean`](lean/PrimeExtra119.lean).

### [`PrimeExtra120.lean`](lean/PrimeExtra120.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra120.lean`](lean/PrimeExtra120.lean).

### [`PrimeExtra121.lean`](lean/PrimeExtra121.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra121.lean`](lean/PrimeExtra121.lean).

### [`PrimeExtra122.lean`](lean/PrimeExtra122.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra122.lean`](lean/PrimeExtra122.lean).

### [`PrimeExtra123.lean`](lean/PrimeExtra123.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra123.lean`](lean/PrimeExtra123.lean).

### [`PrimeExtra124.lean`](lean/PrimeExtra124.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra124.lean`](lean/PrimeExtra124.lean).

### [`PrimeExtra125.lean`](lean/PrimeExtra125.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra125.lean`](lean/PrimeExtra125.lean).

### [`PrimeExtra126.lean`](lean/PrimeExtra126.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra126.lean`](lean/PrimeExtra126.lean).

### [`PrimeExtra127.lean`](lean/PrimeExtra127.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra127.lean`](lean/PrimeExtra127.lean).

### [`PrimeExtra128.lean`](lean/PrimeExtra128.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra128.lean`](lean/PrimeExtra128.lean).

### [`PrimeExtra129.lean`](lean/PrimeExtra129.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra129.lean`](lean/PrimeExtra129.lean).

### [`PrimeExtra130.lean`](lean/PrimeExtra130.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra130.lean`](lean/PrimeExtra130.lean).

### [`PrimeExtra131.lean`](lean/PrimeExtra131.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra131.lean`](lean/PrimeExtra131.lean).

### [`PrimeExtra132.lean`](lean/PrimeExtra132.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra132.lean`](lean/PrimeExtra132.lean).

### [`PrimeExtra133.lean`](lean/PrimeExtra133.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra133.lean`](lean/PrimeExtra133.lean).

### [`PrimeExtra134.lean`](lean/PrimeExtra134.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra134.lean`](lean/PrimeExtra134.lean).

### [`PrimeExtra135.lean`](lean/PrimeExtra135.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra135.lean`](lean/PrimeExtra135.lean).

### [`PrimeExtra136.lean`](lean/PrimeExtra136.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra136.lean`](lean/PrimeExtra136.lean).

### [`PrimeExtra137.lean`](lean/PrimeExtra137.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra137.lean`](lean/PrimeExtra137.lean).

### [`PrimeExtra138.lean`](lean/PrimeExtra138.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra138.lean`](lean/PrimeExtra138.lean).

### [`PrimeExtra139.lean`](lean/PrimeExtra139.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra139.lean`](lean/PrimeExtra139.lean).

### [`PrimeExtra140.lean`](lean/PrimeExtra140.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra140.lean`](lean/PrimeExtra140.lean).

### [`PrimeExtra141.lean`](lean/PrimeExtra141.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra141.lean`](lean/PrimeExtra141.lean).

### [`PrimeExtra142.lean`](lean/PrimeExtra142.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra142.lean`](lean/PrimeExtra142.lean).

### [`PrimeExtra143.lean`](lean/PrimeExtra143.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra143.lean`](lean/PrimeExtra143.lean).

### [`PrimeExtra144.lean`](lean/PrimeExtra144.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra144.lean`](lean/PrimeExtra144.lean).

### [`PrimeExtra145.lean`](lean/PrimeExtra145.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra145.lean`](lean/PrimeExtra145.lean).

### [`PrimeExtra146.lean`](lean/PrimeExtra146.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra146.lean`](lean/PrimeExtra146.lean).

### [`PrimeExtra147.lean`](lean/PrimeExtra147.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra147.lean`](lean/PrimeExtra147.lean).

### [`PrimeExtra148.lean`](lean/PrimeExtra148.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra148.lean`](lean/PrimeExtra148.lean).

### [`PrimeExtra149.lean`](lean/PrimeExtra149.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra149.lean`](lean/PrimeExtra149.lean).

### [`PrimeExtra150.lean`](lean/PrimeExtra150.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra150.lean`](lean/PrimeExtra150.lean).

### [`PrimeExtra151.lean`](lean/PrimeExtra151.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra151.lean`](lean/PrimeExtra151.lean).

### [`PrimeExtra152.lean`](lean/PrimeExtra152.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra152.lean`](lean/PrimeExtra152.lean).

### [`PrimeExtra153.lean`](lean/PrimeExtra153.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra153.lean`](lean/PrimeExtra153.lean).

### [`PrimeExtra154.lean`](lean/PrimeExtra154.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra154.lean`](lean/PrimeExtra154.lean).

### [`PrimeExtra155.lean`](lean/PrimeExtra155.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra155.lean`](lean/PrimeExtra155.lean).

### [`PrimeExtra156.lean`](lean/PrimeExtra156.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra156.lean`](lean/PrimeExtra156.lean).

### [`PrimeExtra157.lean`](lean/PrimeExtra157.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra157.lean`](lean/PrimeExtra157.lean).

### [`PrimeExtra158.lean`](lean/PrimeExtra158.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra158.lean`](lean/PrimeExtra158.lean).

### [`PrimeExtra159.lean`](lean/PrimeExtra159.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeExtra159.lean`](lean/PrimeExtra159.lean).

### [`PrimeRange000.lean`](lean/PrimeRange000.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange000.lean`](lean/PrimeRange000.lean).

### [`PrimeRange001.lean`](lean/PrimeRange001.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange001.lean`](lean/PrimeRange001.lean).

### [`PrimeRange002.lean`](lean/PrimeRange002.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange002.lean`](lean/PrimeRange002.lean).

### [`PrimeRange003.lean`](lean/PrimeRange003.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange003.lean`](lean/PrimeRange003.lean).

### [`PrimeRange004.lean`](lean/PrimeRange004.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange004.lean`](lean/PrimeRange004.lean).

### [`PrimeRange005.lean`](lean/PrimeRange005.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange005.lean`](lean/PrimeRange005.lean).

### [`PrimeRange006.lean`](lean/PrimeRange006.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange006.lean`](lean/PrimeRange006.lean).

### [`PrimeRange007.lean`](lean/PrimeRange007.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange007.lean`](lean/PrimeRange007.lean).

### [`PrimeRange008.lean`](lean/PrimeRange008.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange008.lean`](lean/PrimeRange008.lean).

### [`PrimeRange009.lean`](lean/PrimeRange009.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange009.lean`](lean/PrimeRange009.lean).

### [`PrimeRange010.lean`](lean/PrimeRange010.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange010.lean`](lean/PrimeRange010.lean).

### [`PrimeRange011.lean`](lean/PrimeRange011.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange011.lean`](lean/PrimeRange011.lean).

### [`PrimeRange012.lean`](lean/PrimeRange012.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange012.lean`](lean/PrimeRange012.lean).

### [`PrimeRange013.lean`](lean/PrimeRange013.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange013.lean`](lean/PrimeRange013.lean).

### [`PrimeRange014.lean`](lean/PrimeRange014.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange014.lean`](lean/PrimeRange014.lean).

### [`PrimeRange015.lean`](lean/PrimeRange015.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange015.lean`](lean/PrimeRange015.lean).

### [`PrimeRange016.lean`](lean/PrimeRange016.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange016.lean`](lean/PrimeRange016.lean).

### [`PrimeRange017.lean`](lean/PrimeRange017.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange017.lean`](lean/PrimeRange017.lean).

### [`PrimeRange018.lean`](lean/PrimeRange018.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange018.lean`](lean/PrimeRange018.lean).

### [`PrimeRange019.lean`](lean/PrimeRange019.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange019.lean`](lean/PrimeRange019.lean).

### [`PrimeRange020.lean`](lean/PrimeRange020.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange020.lean`](lean/PrimeRange020.lean).

### [`PrimeRange021.lean`](lean/PrimeRange021.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange021.lean`](lean/PrimeRange021.lean).

### [`PrimeRange022.lean`](lean/PrimeRange022.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange022.lean`](lean/PrimeRange022.lean).

### [`PrimeRange023.lean`](lean/PrimeRange023.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange023.lean`](lean/PrimeRange023.lean).

### [`PrimeRange024.lean`](lean/PrimeRange024.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange024.lean`](lean/PrimeRange024.lean).

### [`PrimeRange025.lean`](lean/PrimeRange025.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange025.lean`](lean/PrimeRange025.lean).

### [`PrimeRange026.lean`](lean/PrimeRange026.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange026.lean`](lean/PrimeRange026.lean).

### [`PrimeRange027.lean`](lean/PrimeRange027.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange027.lean`](lean/PrimeRange027.lean).

### [`PrimeRange028.lean`](lean/PrimeRange028.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange028.lean`](lean/PrimeRange028.lean).

### [`PrimeRange029.lean`](lean/PrimeRange029.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange029.lean`](lean/PrimeRange029.lean).

### [`PrimeRange030.lean`](lean/PrimeRange030.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange030.lean`](lean/PrimeRange030.lean).

### [`PrimeRange031.lean`](lean/PrimeRange031.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange031.lean`](lean/PrimeRange031.lean).

### [`PrimeRange032.lean`](lean/PrimeRange032.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange032.lean`](lean/PrimeRange032.lean).

### [`PrimeRange033.lean`](lean/PrimeRange033.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange033.lean`](lean/PrimeRange033.lean).

### [`PrimeRange034.lean`](lean/PrimeRange034.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange034.lean`](lean/PrimeRange034.lean).

### [`PrimeRange035.lean`](lean/PrimeRange035.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange035.lean`](lean/PrimeRange035.lean).

### [`PrimeRange036.lean`](lean/PrimeRange036.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange036.lean`](lean/PrimeRange036.lean).

### [`PrimeRange037.lean`](lean/PrimeRange037.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange037.lean`](lean/PrimeRange037.lean).

### [`PrimeRange038.lean`](lean/PrimeRange038.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

201 declarations are in [`PrimeRange038.lean`](lean/PrimeRange038.lean).

### [`PrimeRange039.lean`](lean/PrimeRange039.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

121 declarations are in [`PrimeRange039.lean`](lean/PrimeRange039.lean).

### [`PublicAudit.lean`](lean/PublicAudit.lean)

**verified (not standalone, imports `Affine.lean`, `Complementary.lean`, `Discriminant.lean`, `FamilyObstruction.lean`, `MoreFamilies.lean`, `QuadraticAxis.lean`, `Restricted.lean`, `RootBounds.lean`, `SixthPowers.lean`).**

No named theorems or lemmas found.

### [`Quadratic.lean`](lean/Quadratic.lean)

**verified (not standalone, imports `Scratch.lean`).**

1 declarations are in [`Quadratic.lean`](lean/Quadratic.lean).

### [`QuadraticAxis.lean`](lean/QuadraticAxis.lean)

**verified (not standalone, imports `Affine.lean`).**

6 declarations are in [`QuadraticAxis.lean`](lean/QuadraticAxis.lean).

### [`RangeTest.lean`](lean/RangeTest.lean)

**verified (not standalone, imports `ArithmeticCertificates.lean`).**

2 declarations are in [`RangeTest.lean`](lean/RangeTest.lean).

### [`Reduction.lean`](lean/Reduction.lean)

**verified (not standalone, imports `Counting.lean`).**

5 declarations are in [`Reduction.lean`](lean/Reduction.lean).

### [`Restricted.lean`](lean/Restricted.lean)

**verified (not standalone, imports `Exceptions.lean`).**

5 declarations are in [`Restricted.lean`](lean/Restricted.lean).

### [`RootBounds.lean`](lean/RootBounds.lean)

**verified (not standalone, imports `Scratch.lean`).**

8 declarations are in [`RootBounds.lean`](lean/RootBounds.lean).

### [`Scratch.lean`](lean/Scratch.lean)

**verified.**

5 declarations are in [`Scratch.lean`](lean/Scratch.lean).

### [`SixthPowers.lean`](lean/SixthPowers.lean)

**verified (not standalone, imports `Scratch.lean`).**

4 declarations are in [`SixthPowers.lean`](lean/SixthPowers.lean).

### [`Salvage.lean`](lean/Salvage.lean)

**verified (not standalone, imports `PrimeExtra000.lean`, `PrimeExtra001.lean`, `PrimeExtra002.lean`, `PrimeExtra003.lean`, `PrimeExtra004.lean`, `PrimeExtra005.lean`, `PrimeExtra006.lean`, `PrimeExtra007.lean`, `PrimeExtra008.lean`, `PrimeExtra009.lean`, `PrimeExtra010.lean`, `PrimeExtra011.lean`, `PrimeExtra012.lean`, `PrimeExtra013.lean`, `PrimeExtra014.lean`, `PrimeExtra015.lean`, `PrimeExtra016.lean`, `PrimeExtra017.lean`, `PrimeExtra018.lean`, `PrimeExtra019.lean`, `PrimeExtra020.lean`, `PrimeExtra021.lean`, `PrimeExtra022.lean`, `PrimeExtra023.lean`, `PrimeExtra024.lean`, `PrimeExtra025.lean`, `PrimeExtra026.lean`, `PrimeExtra027.lean`, `PrimeExtra028.lean`, `PrimeExtra029.lean`, `PrimeExtra030.lean`, `PrimeExtra031.lean`, `PrimeExtra032.lean`, `PrimeExtra033.lean`, `PrimeExtra034.lean`, `PrimeExtra035.lean`, `PrimeExtra036.lean`, `PrimeExtra037.lean`, `PrimeExtra038.lean`, `PrimeExtra039.lean`, `PrimeExtra040.lean`, `PrimeExtra041.lean`, `PrimeExtra042.lean`, `PrimeExtra043.lean`, `PrimeExtra044.lean`, `PrimeExtra045.lean`, `PrimeExtra046.lean`, `PrimeExtra047.lean`, `PrimeExtra048.lean`, `PrimeExtra049.lean`, `PrimeExtra050.lean`, `PrimeExtra051.lean`, `PrimeExtra052.lean`, `PrimeExtra053.lean`, `PrimeExtra054.lean`, `PrimeExtra055.lean`, `PrimeExtra056.lean`, `PrimeExtra057.lean`, `PrimeExtra058.lean`, `PrimeExtra059.lean`, `PrimeExtra060.lean`, `PrimeExtra061.lean`, `PrimeExtra062.lean`, `PrimeExtra063.lean`, `PrimeExtra064.lean`, `PrimeExtra065.lean`, `PrimeExtra066.lean`, `PrimeExtra067.lean`, `PrimeExtra068.lean`, `PrimeExtra069.lean`, `PrimeExtra070.lean`, `PrimeExtra071.lean`, `PrimeExtra072.lean`, `PrimeExtra073.lean`, `PrimeExtra074.lean`, `PrimeExtra075.lean`, `PrimeExtra076.lean`, `PrimeExtra077.lean`, `PrimeExtra078.lean`, `PrimeExtra079.lean`, `PrimeExtra080.lean`, `PrimeExtra081.lean`, `PrimeExtra082.lean`, `PrimeExtra083.lean`, `PrimeExtra084.lean`, `PrimeExtra085.lean`, `PrimeExtra086.lean`, `PrimeExtra087.lean`, `PrimeExtra088.lean`, `PrimeExtra089.lean`, `PrimeExtra090.lean`, `PrimeExtra091.lean`, `PrimeExtra092.lean`, `PrimeExtra093.lean`, `PrimeExtra094.lean`, `PrimeExtra095.lean`, `PrimeExtra096.lean`, `PrimeExtra097.lean`, `PrimeExtra098.lean`, `PrimeExtra099.lean`, `PrimeExtra100.lean`, `PrimeExtra101.lean`, `PrimeExtra102.lean`, `PrimeExtra103.lean`, `PrimeExtra104.lean`, `PrimeExtra105.lean`, `PrimeExtra106.lean`, `PrimeExtra107.lean`, `PrimeExtra108.lean`, `PrimeExtra109.lean`, `PrimeExtra110.lean`, `PrimeExtra111.lean`, `PrimeExtra112.lean`, `PrimeExtra113.lean`, `PrimeExtra114.lean`, `PrimeExtra115.lean`, `PrimeExtra116.lean`, `PrimeExtra117.lean`, `PrimeExtra118.lean`, `PrimeExtra119.lean`, `PrimeExtra120.lean`, `PrimeExtra121.lean`, `PrimeExtra122.lean`, `PrimeExtra123.lean`, `PrimeExtra124.lean`, `PrimeExtra125.lean`, `PrimeExtra126.lean`, `PrimeExtra127.lean`, `PrimeExtra128.lean`, `PrimeExtra129.lean`, `PrimeExtra130.lean`, `PrimeExtra131.lean`, `PrimeExtra132.lean`, `PrimeExtra133.lean`, `PrimeExtra134.lean`, `PrimeExtra135.lean`, `PrimeExtra136.lean`, `PrimeExtra137.lean`, `PrimeExtra138.lean`, `PrimeExtra139.lean`, `PrimeExtra140.lean`, `PrimeExtra141.lean`, `PrimeExtra142.lean`, `PrimeExtra143.lean`, `PrimeExtra144.lean`, `PrimeExtra145.lean`, `PrimeExtra146.lean`, `PrimeExtra147.lean`, `PrimeExtra148.lean`, `PrimeExtra149.lean`, `PrimeExtra150.lean`, `PrimeExtra151.lean`, `PrimeExtra152.lean`, `PrimeExtra153.lean`, `PrimeExtra154.lean`, `PrimeExtra155.lean`, `PrimeExtra156.lean`, `PrimeExtra157.lean`, `PrimeExtra158.lean`, `PrimeExtra159.lean`, `PrimeRange000.lean`, `PrimeRange001.lean`, `PrimeRange002.lean`, `PrimeRange003.lean`, `PrimeRange004.lean`, `PrimeRange005.lean`, `PrimeRange006.lean`, `PrimeRange007.lean`, `PrimeRange008.lean`, `PrimeRange009.lean`, `PrimeRange010.lean`, `PrimeRange011.lean`, `PrimeRange012.lean`, `PrimeRange013.lean`, `PrimeRange014.lean`, `PrimeRange015.lean`, `PrimeRange016.lean`, `PrimeRange017.lean`, `PrimeRange018.lean`, `PrimeRange019.lean`, `PrimeRange020.lean`, `PrimeRange021.lean`, `PrimeRange022.lean`, `PrimeRange023.lean`, `PrimeRange024.lean`, `PrimeRange025.lean`, `PrimeRange026.lean`, `PrimeRange027.lean`, `PrimeRange028.lean`, `PrimeRange029.lean`, `PrimeRange030.lean`, `PrimeRange031.lean`, `PrimeRange032.lean`, `PrimeRange033.lean`, `PrimeRange034.lean`, `PrimeRange035.lean`, `PrimeRange036.lean`, `PrimeRange037.lean`, `PrimeRange038.lean`, `PrimeRange039.lean`).**

218 declarations are in [`Salvage.lean`](lean/Salvage.lean).

## Beaten and unfiled work

- [`oeis-a274334.lean`](unfiled/oeis-a274334.lean) · unfiled · Proof attempt for A274334: Numbers whose cube is the sum of 4 positive cubes. · `type_of% @OMA.S_oeis_a274334.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
