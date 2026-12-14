import Mathlib

namespace FourSquares13
open Finset Filter

lemma sparse_primes {C : ℕ} (hc : 0 < C) :
    ∃ X : ℕ, 4 ≤ X ∧ 4 * (C*X).primeCounting < X := by
  have ht : Tendsto (fun X : ℕ => ((C*X : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f:=id)
      (fun n => Nat.le_mul_of_pos_left n hc) tendsto_id)
  have hb := ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have hl := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_gt_atTop (4*(Real.log 4 + 1)*C))
  obtain ⟨X,hX,hb',hl'⟩ := ((eventually_ge_atTop 4).and (hb.and hl)).exists
  refine ⟨X,hX,?_⟩
  simp only [Function.comp_apply, Nat.floor_natCast] at hb' hl'
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hpos : 0 < Real.log ((C*X:ℕ):ℝ) := Real.log_pos
    (by exact_mod_cast (show 1 < C*X by nlinarith))
  have hlt : 4 * (((C*X).primeCounting : ℕ) : ℝ) < X := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 4))
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    rw [Nat.cast_mul] at hl' ⊢
    nlinarith only [mul_lt_mul_of_pos_right hl' hx]
  exact_mod_cast hlt

lemma sum_invsq {s : Finset ℕ} {B : ℕ} (hb : 4 ≤ B)
    (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ B) :
    ∑ p ∈ s, (1:ℝ) / (p:ℝ)^2 ≤ 1/4 := by
  let f := fun p : ℕ => (-1:ℝ) / ((p:ℝ)-1)
  calc
    _ ≤ ∑ p ∈ s, (f (p+1) - f p) := by
      apply sum_le_sum
      intro p hp
      have h : (5:ℝ) ≤ p := by exact_mod_cast (hs p hp).1
      have h0 : (0:ℝ) < p := by linarith
      have h1 : (0:ℝ) < p-1 := by linarith
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      linarith
    _ ≤ ∑ p ∈ Ico 5 (B+1), (f (p+1) - f p) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun p hp => mem_Ico.mpr ⟨(hs p hp).1, by have := (hs p hp).2; omega⟩
      intro p hp _
      have h : (5:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
      have h0 : (0:ℝ) < p := by linarith
      have h1 : (0:ℝ) < p-1 := by linarith
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_Ico_sub f (by omega)]
      norm_num [f]
      have h0 : (0:ℝ) < B := by exact_mod_cast (show 0<B by omega)
      field_simp
      linarith

def bad (A B D X p : ℕ) : Finset ℕ :=
  (range X).filter (fun t => p^2 ∣ (A*t+B)^2 + D)

lemma small_image {p D : ℕ} [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ZMod p)
    (h : ∀ t ∈ s, (f t)^2 + D = 0) : (s.image f).card ≤ 2 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · simp
  have sub : s.image f ⊆ {f t, -(f t)} := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
    have he : (f u)^2 = (f t)^2 := add_right_cancel ((h u hu).trans (h t ht).symm)
    simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp he
  apply le_trans (card_le_card sub)
  exact card_le_two

lemma same_root {x y p D : ℕ} (hp : p.Prime) (hp2 : 2<p) (hD : ¬p ∣ D)
    (hx : p^2 ∣ x^2 + D) (hy : p^2 ∣ y^2 + D) (h : x ≡ y [MOD p]) :
    x ≡ y [MOD p^2] := by
  have hpx : ¬p ∣ x := by
    intro h'
    exact hD ((Nat.dvd_add_iff_right (dvd_pow h' (by decide : 2 ≠ 0))).mpr
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hx))
  have hcop : Nat.Coprime p (x+y) := by
    rw [hp.coprime_iff_not_dvd]
    intro h'
    have hd := ((h.symm.add_left x).dvd_iff (dvd_refl p)).mp h'
    rw [← two_mul, hp.dvd_mul] at hd
    exact hd.elim (Nat.not_dvd_of_pos_of_lt (by decide) hp2) hpx
  have he := ((Nat.modEq_zero_iff_dvd.mpr hx).trans
    (Nat.modEq_zero_iff_dvd.mpr hy).symm).add_right_cancel' D
  apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_left 2)
  convert he.add_right (x*y) using 1 <;> ring

theorem bad_bound {A B D X p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬p ∣ A) (hd : ¬p ∣ D) :
    (bad A B D X p).card ≤ (X / p^2+1)*2 := by
  have : Fact p.Prime := ⟨hp⟩
  let f := fun t : ℕ => ((A*t+B:ℕ) : ZMod p)
  let s := bad A B D X p
  have hs : ∀ t ∈ s, t < X ∧ p^2 ∣ (A*t+B)^2+D := by
    simp [s,bad]
  have hi : (s.image f).card ≤ 2 := by
    apply small_image (D:=D)
    intro t ht
    have hh := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (hs t ht).2
    simpa only [f,Nat.cast_add,Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hh
  have hc : s.card ≤ ((range (X/p^2+1)) ×ˢ (s.image f)).card := by
    apply card_le_card_of_injOn (fun t => (t/p^2, f t))
    · intro t ht
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (hs t ht).1.le)), mem_image_of_mem _ ht⟩
    intro t ht u hu heq
    obtain ⟨hdv,hfu⟩ := Prod.mk.inj heq
    have hm := same_root hp hp2 hd (hs t ht).2 (hs u hu).2
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hfu)
    have hmod := Nat.ModEq.cancel_left_of_coprime
      ((hp.coprime_iff_not_dvd.mpr ha).pow_left 2) (hm.add_right_cancel' B)
    have h1 := Nat.div_add_mod t (p^2)
    rw [hdv, show t%(p^2) = u%(p^2) from hmod, Nat.div_add_mod] at h1
    exact h1.symm
  rw [card_product,card_range] at hc
  exact hc.trans (Nat.mul_le_mul_left _ hi)

lemma sieve_card {A B D X Y : ℕ} (hY : 4 ≤ Y) (hX : 4 * Y.primeCounting < X)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ Y ∧ p.Prime ∧ ¬p ∣ A ∧ ¬p ∣ D) :
    (s.biUnion (bad A B D X)).card < X := by
  have h₁ : s.card ≤ Y.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (fun p hp => Nat.mem_primesLE.mpr ⟨(hs p hp).2.1,(hs p hp).2.2.1⟩)
  have h₂ : 4 * (s.card : ℝ) < X := by exact_mod_cast (show 4*s.card<X by omega)
  have h₃ := sum_invsq (s:=s) hY (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  suffices ((s.biUnion (bad A B D X)).card : ℝ) < X by exact_mod_cast this
  calc
    _ ≤ ((∑ p ∈ s, (bad A B D X p).card : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ s, (((X:ℝ)*(1/(p:ℝ)^2)+1)*2) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hp5,-,hpr,ha,hd⟩ := hs p hp
      have h4 := bad_bound (B:=B) (X:=X) hpr (by omega) ha hd
      apply le_trans (Nat.cast_le.mpr h4)
      push_cast
      rw [← mul_div_assoc, mul_one]
      gcongr
      rw [← Nat.cast_pow]
      exact Nat.cast_div_le
    _ = ((X:ℝ)*(∑ p ∈ s, 1/(p:ℝ)^2)+s.card)*2 := by
      rw [← sum_mul,sum_add_distrib,← mul_sum]
      simp
    _ < _ := by nlinarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) X)]

theorem sieve {A B D : ℕ} (ha : 0 < A) (hd : 0 < D)
    (hgood : ∀ t p : ℕ, p.Prime → p^2 ∣ (A*t+B)^2+D → 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D) :
    ∃ t : ℕ, Squarefree ((A*t+B)^2+D) := by
  let C := A+B+D+1
  have hc : 0<C := by unfold C; omega
  obtain ⟨X,hX,hcnt⟩ := sparse_primes hc
  let s := (C*X).primesLE.filter (fun p => 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D)
  have h : (s.biUnion (bad A B D X)).card < X := by
    apply sieve_card (by nlinarith : 4 ≤ C*X) hcnt
    intro p hp
    obtain ⟨hp,h5,hpA,hpD⟩ := mem_filter.mp hp
    exact ⟨h5,(Nat.mem_primesLE.mp hp).1,(Nat.mem_primesLE.mp hp).2,hpA,hpD⟩
  by_contra! hbad
  apply h.not_ge
  conv_lhs => rw [← card_range X]
  apply card_le_card
  intro t ht
  have ht' := mem_range.mp ht
  have hb := hbad t
  rw [Nat.squarefree_iff_prime_squarefree] at hb
  push Not at hb
  obtain ⟨p,hp,hp'⟩ := hb
  rw [← sq] at hp'
  have hle : p ≤ C*X := by
    have h₁ : A*t+B+D ≤ C*X := by unfold C; nlinarith
    have h₂ := Nat.le_of_dvd (by positivity) hp'
    by_contra! hg
    have h₃ := Nat.pow_lt_pow_left (h₁.trans_lt hg) (by decide : 2 ≠ 0)
    nlinarith [mul_nonneg (Nat.zero_le (A*t+B)) (Nat.zero_le D)]
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩,
    hgood t p hp hp'⟩,mem_filter.mpr ⟨ht,hp'⟩⟩

lemma remove_primes {M D : ℕ} (hd : 0 < D) :
    ∃ P : ℕ, 0 < P ∧ Nat.Coprime M P ∧ P ∣ D ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ M → p ∣ D → p ∣ P := by
  let s := D.primeFactors.filter (fun p => ¬p ∣ M)
  have h : (∏ p ∈ s, p) ∣ D := (Finset.prod_dvd_prod_of_subset s D.primeFactors (fun p => p) (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd D)
  refine ⟨_, Nat.pos_of_dvd_of_pos h hd, ?_, h, ?_⟩
  · rw [Nat.coprime_prod_right_iff]
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hp1).coprime_iff_not_dvd.mpr hp2).symm
  · intro p hp hm hpd
    exact dvd_prod_of_mem (fun p => p)
      (show p ∈ s from mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩,hm⟩)

lemma squarefree_shift {n M D w : ℕ} (hs : Squarefree n) (hm : 0 < M) (hm6 : 6 ∣ M)
    (hd : 0 < D) (h : n ≡ w^2+D [MOD M^2]) (N : ℕ) :
    ∃ W : ℕ, N < W ∧ W ≡ w [MOD M^2] ∧ Squarefree (W^2+D) := by
  obtain ⟨P,hp,hcop,hpd,hpr⟩ := remove_primes (M:=M) hd
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder (hcop.pow_left 2) w 1
  let A := M^2*P
  let B := A*(N+1)+b
  have ha : 0 < A := by unfold A; positivity
  have congrB (t : ℕ) : A*t+B ≡ b [MOD A] := by
    exact Nat.ModEq.modulus_mul_add.trans Nat.ModEq.modulus_mul_add
  have congrM (t : ℕ) : A*t+B ≡ w [MOD M^2] :=
    ((congrB t).of_dvd (dvd_mul_right _ _)).trans hb
  have congrP (t : ℕ) : A*t+B ≡ 1 [MOD P] :=
    ((congrB t).of_dvd (dvd_mul_left _ _)).trans hb'
  have hgood : ∀ t p : ℕ, p.Prime → p^2 ∣ (A*t+B)^2+D → 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D := by
    intro t p hq hv
    have hpm : ¬p ∣ M := by
      intro hpm
      have e := (((congrM t).pow 2).add_right D).trans h.symm
      have hh := (e.dvd_iff (pow_dvd_pow_of_dvd hpm 2)).mp hv
      exact Nat.squarefree_iff_prime_squarefree.mp hs p hq (by rwa [← sq])
    have hpn : ¬p ∣ D := by
      intro hpn
      have hh := ((congrP t).dvd_iff (hpr p hq hpm hpn)).mp
      apply hq.not_dvd_one
      apply hh
      apply hq.dvd_of_dvd_pow (n:=2)
      exact (Nat.dvd_add_iff_left hpn).mpr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hv)
    refine ⟨?_, ?_, hpn⟩
    · by_contra! hlt
      have hh : p ∣ 6 := by
        have h2 := hq.two_le
        interval_cases p <;> first | decide | contradiction
      exact hpm (hh.trans hm6)
    · intro e
      exact (hq.dvd_mul.mp e).elim (fun e' => hpm (hq.dvd_of_dvd_pow e'))
        (fun e' => hpn (e'.trans hpd))
  obtain ⟨t,ht⟩ := sieve ha hd hgood
  exact ⟨_, by unfold B; nlinarith, congrM t, ht⟩

#print axioms squarefree_shift
