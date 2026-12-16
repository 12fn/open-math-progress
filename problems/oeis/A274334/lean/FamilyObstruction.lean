import Scratch

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FourPositiveCubes

theorem quadratic_mod_obstruction (A B C m r k u v : ℕ) (hm : 0 < m)
    (H : ∀ x y : Fin m, (A*x.val^2+B*x.val*y.val+C*y.val^2)%m ≠ r)
    (hk : k%m=r) : k ≠ A*u^2+B*u*v+C*v^2 := by
  intro he
  have h := H ⟨u%m, Nat.mod_lt _ hm⟩ ⟨v%m, Nat.mod_lt _ hm⟩
  apply h
  simp only at ⊢
  rw [he] at hk
  simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using hk

theorem six_families_miss_progression (k u v : ℕ) (hk : k%5640=4261) :
    k ≠ 73*u^2+730*u*v+1831*v^2 ∧
    k ≠ 41*u^2+775*u*v+3710*v^2 ∧
    k ≠ u^2+36*u*v+294*v^2 ∧
    k ≠ 7*u^2+5*v^2 ∧
    k ≠ 25*u^2+7*v^2 ∧
    k ≠ 49*u^2+47*v^2 := by
  have h8 : k%8=5 := by omega
  have h3 : k%3=1 := by omega
  have h5 : k%5=1 := by omega
  have h47 : k%47=31 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact quadratic_mod_obstruction 73 730 1831 8 5 k u v (by decide) (by decide +kernel) h8
  · exact quadratic_mod_obstruction 41 775 3710 3 1 k u v (by decide) (by decide +kernel) h3
  · simpa using quadratic_mod_obstruction 1 36 294 8 5 k u v (by decide) (by decide +kernel) h8
  · simpa using quadratic_mod_obstruction 7 0 5 5 1 k u v (by decide) (by decide +kernel) h5
  · simpa using quadratic_mod_obstruction 25 0 7 5 1 k u v (by decide) (by decide +kernel) h5
  · simpa using quadratic_mod_obstruction 49 0 47 47 31 k u v (by decide) (by decide +kernel) h47


theorem sector_two_mod521 (k u v : ℕ) (hk : k%521=97) :
    k ≠ 41*u^2+775*u*v+3710*v^2 := by
  intro he
  have hid : (82*u+775*v)^2+7815*v^2=164*k := by rw [he]; ring
  have hm := congrArg (fun n : ℕ => n%521) hid
  have hv : (7815*v^2)%521=0 := by omega
  rw [Nat.add_mod, hv, add_zero, Nat.mod_mod, Nat.mul_mod, hk] at hm
  norm_num at hm
  have table : ∀ x : Fin 521, x.val^2%521 ≠ 278 := by decide +kernel
  have h := table ⟨(82*u+775*v)%521, Nat.mod_lt _ (by decide)⟩
  apply h
  simpa only [Nat.pow_mod, Nat.mod_mod] using hm

theorem seven_families_miss_progression (k u v : ℕ) (hk : k%367305=204329) :
    k ≠ 73*u^2+730*u*v+1831*v^2 ∧
    k ≠ 41*u^2+775*u*v+3710*v^2 ∧
    k ≠ u^2+36*u*v+294*v^2 ∧
    k ≠ 7*u^2+5*v^2 ∧
    k ≠ 25*u^2+7*v^2 ∧
    k ≠ 49*u^2+47*v^2 ∧
    k ≠ u^2+3*v^2 := by
  have h3 : k%3=2 := by omega
  have h5 : k%5=4 := by omega
  have h47 : k%47=20 := by omega
  have h521 : k%521=97 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact quadratic_mod_obstruction 73 730 1831 3 2 k u v (by decide) (by decide +kernel) h3
  · exact sector_two_mod521 k u v h521
  · simpa using quadratic_mod_obstruction 1 36 294 3 2 k u v (by decide) (by decide +kernel) h3
  · simpa using quadratic_mod_obstruction 7 0 5 5 4 k u v (by decide) (by decide +kernel) h5
  · simpa using quadratic_mod_obstruction 25 0 7 5 4 k u v (by decide) (by decide +kernel) h5
  · simpa using quadratic_mod_obstruction 49 0 47 47 20 k u v (by decide) (by decide +kernel) h47
  · simpa using quadratic_mod_obstruction 1 0 3 3 2 k u v (by decide) (by decide +kernel) h3


def InSevenFamilies (k : ℕ) : Prop := ∃ u v : ℕ,
    k = 73*u^2+730*u*v+1831*v^2 ∨
    k = 41*u^2+775*u*v+3710*v^2 ∨
    k = u^2+36*u*v+294*v^2 ∨
    k = 7*u^2+5*v^2 ∨ k = 25*u^2+7*v^2 ∨
    k = 49*u^2+47*v^2 ∨ k = u^2+3*v^2

theorem not_in_seven_families (k : ℕ) (hk : k%367305=204329) :
    ¬ InSevenFamilies k := by
  rintro ⟨u,v,h⟩
  have hn := seven_families_miss_progression k u v hk
  tauto

theorem seven_coverage_counterexample : ∃ p : ℕ,
    p.Prime ∧ 200000<p ∧ IsTerm p ∧ ¬ InSevenFamilies p := by
  refine ⟨204329, by norm_num, by decide, ?_, ?_⟩
  · refine ⟨803,1521,4949,204328, ?_⟩
    norm_num
  · exact not_in_seven_families 204329 (by decide)


theorem arbitrarily_large_primes_outside_seven (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ ¬InSevenFamilies p := by
  obtain ⟨p,hB,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (q := 367305) (a := 204329) (by decide) (by decide)
  have hres : p%367305=204329 := by
    simpa only [Nat.ModEq, show 204329%367305=204329 by decide] using hr
  exact ⟨p,hB,hp,not_in_seven_families p hres⟩

theorem not_eventually_seven_coverage :
    ¬ ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → InSevenFamilies p := by
  rintro ⟨B,h⟩
  obtain ⟨p,hB,hp,hn⟩ := arbitrarily_large_primes_outside_seven B
  exact hn (h p hp hB)

end FourPositiveCubes
