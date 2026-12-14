import Local6
namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

theorem clean_lower (q : ℕ) {U : Finset ℕ} (hu : ∀ p ∈ U, 0 < p) :
    ∀ᶠ Y : ℕ in atTop, (Y:ℝ)^50 ≤
      10000 * (clean (Y^50) (Y^30) q U).card * log Y ^ 2 := by
  let R := (q+1)*(∑ p ∈ U, p)
  have he := (tendsto_pow_atTop (by decide : 50 ≠ 0)).eventually enter_many
  filter_upwards [he, eventually_ge_atTop (10000*R), eventually_gt_atTop 1] with Y hy hr hY
  rw [Nat.cast_pow, Real.log_pow] at hy
  norm_num at hy
  have hb : ((enters (Y^50)).card:ℝ) ≤ (clean (Y^50) (Y^30) q U).card +
      (R:ℝ)*Y^30 := by exact_mod_cast clean_bound (Y^50) (Y^30) q hu
  have hs : (10000:ℝ)*R ≤ (Y:ℝ)^18 := by
    exact_mod_cast hr.trans (Nat.le_self_pow (by decide : 18 ≠ 0) Y)
  have hl : log Y ^ 2 ≤ (Y:ℝ)^2 :=
    pow_le_pow_left₀ (Real.log_natCast_nonneg Y) (Real.log_le_self (by positivity)) _
  have hd : (10000:ℝ)*R*Y^30 * log Y ^ 2 ≤ (Y:ℝ)^50 := calc
    _ ≤ ((Y:ℝ)^18 * Y^30) * Y^2 := by gcongr
    _ = _ := by ring
  linarith only [hd,hy,mul_le_mul_of_nonneg_right hb (sq_nonneg (log Y))]

theorem gain_cap {q K : ℕ} {T : Finset ℕ} (hq : 0 < q) (hq' : Bad q)
    (hk : K = 2*q+8) (ht : ∀ p ∈ T, p.Prime ∧ K < p ∧ Bad p) :
    gain K T ≤ 240000*q := by
  let U := insert q T
  have hu : ∀ p ∈ U, 0 < p ∧ Bad p := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨hq,hq'⟩
    · exact ⟨(ht _ hp).1.pos,(ht _ hp).2.2⟩
  have hh : ∀ᶠ Y : ℕ in atTop, ∀ p ∈ U, 2*(rich (Y^50) (Y^30) p).card ≤ p :=
    (eventually_all_finset U).mpr (fun p hp => bad_half (hu p hp).2)
  have hp : ∀ᶠ Y : ℕ in atTop, ∀ p ∈ T, p ≤ Y :=
    (eventually_all_finset T).mpr (fun p _ => eventually_ge_atTop p)
  obtain ⟨Y,⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩⟩ := ((((hh.and hp).and
    (eventually_ge_atTop K)).and (eventually_ge_atTop (modulus T))).and
    (clean_lower q (fun p h => (hu p h).1))).exists
  have hsn : T ⊆ primes K Y :=
    fun p h => prime_info.mpr ⟨(ht _ h).1,(ht _ h).2.1,h₂ p h⟩
  have hY : 0 < Y := by omega
  have hc := clean_upper hq hk h₃ hsn h₄
    (Nat.pow_le_pow_right hY (by decide : 40 ≤ 50)) (subset_insert ..)
    (show q ∈ U by simp [U]) h₁
  rw [Nat.cast_pow] at hc
  have hg : 0 ≤ gain K T := mul_nonneg (by positivity)
    (prod_nonneg fun p hp => (euler_pos (mem_primesLE.mp hp).2).le)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (Y:ℝ)^50)
  linarith only [hc,mul_le_mul_of_nonneg_right h₅ hg]

theorem finite_bad_primes : {q : ℕ | q.Prime ∧ Bad q}.Finite := by
  by_contra h
  have hi : {q : ℕ | q.Prime ∧ Bad q}.Infinite := h
  obtain ⟨q,hq⟩ := hi.nonempty
  let K := 2*q+8
  have he : 0 < ∏ p ∈ K.primesLE, euler p :=
    prod_pos (fun p hp => euler_pos (mem_primesLE.mp hp).2)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (240000*q / (∏ p ∈ K.primesLE, euler p))
    (show (1:ℝ) < 3/2 by norm_num)
  obtain ⟨T,hT,ht⟩ := (hi.sdiff (Set.finite_Iic K)).exists_subset_card_eq k
  have hu : ∀ p ∈ T, p.Prime ∧ K < p ∧ Bad p := by
    intro p hp
    obtain ⟨⟨ha,hb⟩,hc⟩ := hT hp
    exact ⟨ha,lt_of_not_ge hc,hb⟩
  have hh := gain_cap hq.1.pos hq.2 rfl hu
  change (3/2:ℝ)^T.card * (∏ p ∈ K.primesLE, euler p) ≤ 240000*q at hh
  rw [ht] at hh
  exact ((div_lt_iff₀ he).mp hk).not_ge hh

theorem prime_progressions :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ r < q, ∀ M : ℕ, ∃ n, n%q=r ∧ M < a n := by
  obtain ⟨B,hB⟩ := finite_bad_primes.bddAbove
  filter_upwards [eventually_gt_atTop B] with q hq
  intro hp r hr M
  by_contra! hh
  exact hq.not_ge (hB (show q ∈ {q : ℕ | q.Prime ∧ Bad q} from ⟨hp,r,hr,M,hh⟩))
end A239428.Sift
