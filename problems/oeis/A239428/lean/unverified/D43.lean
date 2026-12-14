import D42
namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

noncomputable def extra (K : ℕ) (B : Finset ℕ) :=
  ∏ p ∈ B, (1+(K:ℝ)/p)

theorem extra_nonneg (K : ℕ) (B : Finset ℕ) : 0 ≤ extra K B :=
  prod_nonneg fun _ _ => by positivity

theorem extra_union (K : ℕ) (B C : Finset ℕ) :
    extra K (B ∪ C) ≤ extra K B * extra K C := by
  have he : 1 ≤ extra K (B ∩ C) :=
    one_le_prod fun i _ => le_add_of_nonneg_right (by positivity)
  exact (le_mul_of_one_le_right (extra_nonneg K _) he).trans_eq prod_union_inter

theorem excluded_sub (K Y d v : ℕ) : excluded K Y d v ⊆ primes K Y := by
  intro p hp
  simp only [excluded,mem_union,mem_inter] at hp
  tauto

noncomputable def burden (K Y d v : ℕ) :=
  Collision.weight K Y (2*d) + Collision.weight K Y (2*d+v) + Collision.weight K Y (2*d-v)

theorem paid (hk : 24*r ≤ K) (Y d v : ℕ) :
    1 ≤ rest K Y (allowed K Y d v) ^ (4*r) * burden K Y d v := by
  let P := excluded K Y d v
  let B := burden K Y d v
  have hb : 0 < B := add_pos (add_pos (Collision.positive ..) (Collision.positive ..))
    (Collision.positive ..)
  have hm : extra K P ≤ B^3 := by
    have h₁ := (Collision.positive K Y (2*d)).le
    have h₂ := (Collision.positive K Y (2*d+v)).le
    have h₃ := (Collision.positive K Y (2*d-v)).le
    apply le_trans (extra_union K _ _)
    apply le_trans (mul_le_mul_of_nonneg_right (extra_union K _ _) (extra_nonneg K _))
    change Collision.weight K Y (2*d) * Collision.weight K Y (2*d+v) *
      Collision.weight K Y (2*d-v) ≤ _
    rw [pow_succ,sq]
    unfold B burden
    gcongr <;> linarith
  have hr : rest K Y (allowed K Y d v) = ∏ p ∈ P, unitFactor p := by
    rw [rest,allowed,Finset.sdiff_sdiff_eq_self (excluded_sub ..)]
  let t := rest K Y (allowed K Y d v)
  have ht : 1 ≤ t^(12*r)*extra K P := by
    unfold t
    rw [hr,extra,← prod_pow,← prod_mul_distrib]
    apply one_le_prod
    intro p hp
    have h := prime_info.mp (excluded_sub K Y d v hp)
    exact penalty h.1 hk h.2.1
  have hs : 0 < t := rest_pos .. 
  have hu := ht.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [show 12*r=(4*r)*3 by ring,pow_mul,← mul_pow] at hu
  change 1 ≤ t^(4*r)*B
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    (by rw [one_pow];exact hu)

end A239428.Moment
