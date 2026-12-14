import Tail


namespace A239428.Sift
open Nat hiding log
open Finset
open Real (log)

noncomputable def dropFactor (K Y : ℕ) (P : Finset ℕ) := ∏ p ∈ primes K Y \ P, euler p

theorem euler_subset {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    dropFactor K Y P * (factor K * log Y ^ 2) ≤ ∏ p ∈ P, (1+v ∅ p) := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v ∅ p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v_bounds ∅ (show 5 ≤ p by have := hp p h; omega)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v ∅ p)) * ∏ p ∈ P, euler p := by
    rw [← prod_mul_distrib]
    exact one_le_prod fun p h => by simpa using euler_local ∅ (hp p h)
  have ht : K.primesLE ⊆ Y.primesLE := fun p h =>
    mem_primesLE.mpr ⟨(mem_primesLE.mp h).1.trans hy,(mem_primesLE.mp h).2⟩
  have he := product_bound Y (by omega)
  have hf := factor_pos K
  have hd : 0 < dropFactor K Y P :=
    prod_pos fun p h => euler_pos (prime_info.mp (mem_sdiff.mp h).1).1
  have hh := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg hd.le (mul_nonneg hf.le (sq_nonneg (log Y))))
  rw [← prod_sdiff ht] at he
  change log Y ^ 2 * ((∏ p ∈ primes K Y, euler p) * factor K) ≤ 1 at he
  rw [← prod_sdiff hs] at he
  unfold dropFactor at *
  linarith only [hh,mul_le_mul_of_nonneg_left he h₀]

theorem retained_sub {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    dropFactor K Y P * (factor K * log Y ^ 2) ≤ 2 * total (v ∅) P Y := by
  let F := ∏ p ∈ P, (1+v ∅ p)
  have hp : ∀ p ∈ P, 5 ≤ p := by
    intro p h
    have := (prime_info.mp (hs h)).2.1
    omega
  have hF : 0 ≤ F := by
    apply prod_nonneg
    intro p h
    have := (v_bounds ∅ (hp p h)).1
    linarith
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 10 * log Y * F ≤
      (∑ D ∈ P.powerset, mass (v ∅) D * log (modulus D)) +
        10 * log Y * total (v ∅) P Y := by
    have hh : F = ∑ D ∈ P.powerset, mass (v ∅) D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass (v ∅) D := prod_nonneg fun p h =>
      (v_bounds ∅ (hp p (mem_powerset.mp hd h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑(Y^10 : ℕ):ℝ) by positivity)
        (show (↑(Y^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum (v ∅) P (fun p h => ⟨(v_bounds ∅ (hp p h)).1,hp p h⟩)] at hv
  have hc : (∑ p ∈ P, (v ∅ p / (1+v ∅ p)) * log p) ≤ 5*log Y := by
    calc
      _ = ∑ p ∈ P, 2*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : (5:ℝ) ≤ p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-2 := by linarith
        simp only [v, notMem_empty, ↓reduceIte]
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hs.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith
  refine (euler_subset hk hy hs).trans ?_
  apply le_of_mul_le_mul_left _ hl
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem sieve_subset {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hx : Y^40 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 2 ≤ p) :
    A.card * (dropFactor K Y P * (factor K * log Y ^ 2)) ≤ 4*X := by
  have hp (p) (h : p ∈ P) : 5 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have ht : Tests (v ∅) P (test (v ∅) A) :=
    admissible_aux (fun _ h => (prime_info.mp (hs h)).1) (fun p h => v_bounds ∅ (hp p h))
      (fun p h => cost_bounds (hp p h) (by simpa using ha p h))
  have hd := sieve_bound ht (by omega : 1 ≤ Y) hx hA
    (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  linarith only [hd,mul_le_mul_of_nonneg_left (retained_sub hk hy hs)
    (Nat.cast_nonneg (α := ℝ) A.card)]
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge A239428.Residues
open Real (log)

def rootAt (p : ℕ) (b : Bool) := if b then (p+1)/2 else 0

def pairPrimes (K Y t : ℕ) := (primes K Y).filter fun p =>
  ∀ b c : Bool, t%p ≠ (rootAt p b + rootAt p c)%p

def pairs (Y t : ℕ) (b c : Bool) := (range (t+1)).filter fun x =>
  Y < x ∧ Y < t-x ∧ gateAt 0 b x ∧ gateAt 0 c (t-x)

theorem rootAt_lt {p : ℕ} (hp : 2 < p) (b : Bool) : rootAt p b < p := by
  unfold rootAt
  split <;> omega

theorem rootAt_avoid {p x : ℕ} {b : Bool} (hp : p.Prime) (hl : 2 < p) (hx : p < x)
    (h : gateAt 0 b x) : x%p ≠ rootAt p b := by
  cases b
  · intro he
    exact not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he) hp.two_le hx h
  · exact no_root hp hl hx h

theorem pair_roots {K Y t p : ℕ} (hk : 8 ≤ K) (hp : p ∈ pairPrimes K Y t) (b c : Bool) :
    (support (pairs Y t b c) p).card + 2 ≤ p := by
  obtain ⟨h,hc⟩ := mem_filter.mp hp
  obtain ⟨hp',hl,hu⟩ := prime_info.mp h
  have h₀ := Nat.mod_lt t hp'.pos
  have h₁ := rootAt_lt (by omega : 2 < p) b
  have h₂ := rootAt_lt (by omega : 2 < p) c
  apply support_two h₁ (show back p (t%p) (rootAt p c) < p from Nat.mod_lt _ hp'.pos)
  · intro he
    apply hc b c
    rw [he,add_comm]
    exact (back_add h₀ h₂).symm
  intro x hx
  obtain ⟨hx,hxl,hyl,hb,hc⟩ := mem_filter.mp hx
  have ht := mem_range.mp hx
  refine ⟨rootAt_avoid hp' (by omega) (by omega) hb,?_⟩
  intro he
  have hh : rootAt p c + x%p ≡ t-x + x%p [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.add_mod_mod (t-x),Nat.sub_add_cancel (by omega),he]
    exact back_add h₀ h₂
  have hg := Nat.ModEq.add_right_cancel' _ hh
  exact rootAt_avoid hp' (by omega) (by omega) hc
    ((show (t-x)%p = rootAt p c % p from hg.symm).trans (Nat.mod_eq_of_lt h₂))

theorem pair_bound {K Y t : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ t+1) (b c : Bool) :
    (pairs Y t b c).card * (dropFactor K Y (pairPrimes K Y t) * (factor K * log Y ^ 2)) ≤
      4*((t+1:ℕ):ℝ) :=
  sieve_subset hk hy (filter_subset ..) ht (filter_subset ..)
    (fun _ h => pair_roots hk h b c)
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge A239428.Residues
open Real (log)

theorem event_choice {x : ℕ} (h : event x) : gateAt 0 false x ∨ gateAt 0 true x := by
  simp only [gateAt, Bool.false_eq_true, ↓reduceIte, add_zero]
  have := h.2.1
  tauto

theorem split_pairs (Y n : ℕ) :
    (like n).card + 2 * (mixed n).card ≤
      2*(Y+1) + (pairs Y (n+2) false false).card + (pairs Y (n+2) false true).card +
        (pairs Y (n+2) true false).card + (pairs Y (n+2) true true).card := by
  rw [← aligned_eq,← opposed_card]
  have hd : Disjoint (aligned n) (opposed n) := by
    rw [disjoint_left]
    exact fun _ h h' => (mem_filter.mp h').2.2.2 (mem_filter.mp h).2.2.2
  rw [← card_union_of_disjoint hd]
  let L := range (Y+1)
  let R := L.image (fun y => n+2-y)
  let A := pairs Y (n+2)
  have hs : aligned n ∪ opposed n ⊆
      L ∪ R ∪ A false false ∪ A false true ∪ A true false ∪ A true true := by
    intro x hx
    have hh : x ∈ range (n+3) ∧ event x ∧ event (n+2-x) := by
      rcases mem_union.mp hx with h|h <;> obtain ⟨h,h₁,h₂,_⟩ := mem_filter.mp h <;>
        exact ⟨h,h₁,h₂⟩
    obtain ⟨hr,h₁,h₂⟩ := hh
    have ht := mem_range.mp hr
    simp only [mem_union]
    by_cases hl : x ≤ Y
    · have : x ∈ L := mem_range.mpr (by omega)
      tauto
    by_cases hu : n+2-x ≤ Y
    · have : x ∈ R := mem_image.mpr ⟨n+2-x,mem_range.mpr (by omega),by omega⟩
      tauto
    have ha (b c : Bool) (hb : gateAt 0 b x) (hc : gateAt 0 c (n+2-x)) :
        x ∈ A b c := mem_filter.mpr ⟨hr,by omega,by omega,hb,hc⟩
    rcases event_choice h₁ with h|h <;> rcases event_choice h₂ with g|g <;>
      have := ha _ _ h g <;> tauto
  have hl : L.card = Y+1 := card_range _
  have hr : R.card ≤ L.card := card_image_le
  have ht := card_le_card hs
  have hh := card_union_le L R
  have h₁ := card_union_le (L ∪ R) (A false false)
  have h₂ := card_union_le (L ∪ R ∪ A false false) (A false true)
  have h₃ := card_union_le (L ∪ R ∪ A false false ∪ A false true) (A true false)
  have h₄ := card_union_le (L ∪ R ∪ A false false ∪ A false true ∪ A true false) (A true true)
  unfold A at *
  omega

theorem pointwise_edges {K Y n : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ n+3) :
    ((like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)) *
      (dropFactor K Y (pairPrimes K Y (n+2)) * (factor K * log Y ^ 2)) ≤ 16*(n+3) := by
  have hd : 0 < dropFactor K Y (pairPrimes K Y (n+2)) :=
    prod_pos fun p h => euler_pos (prime_info.mp (mem_sdiff.mp h).1).1
  have hf := factor_pos K
  have hh := Nat.cast_le (α := ℝ) |>.mpr (split_pairs Y n)
  have hb := pair_bound (t := n+2) hk hy ht
  have hu := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ dropFactor K Y (pairPrimes K Y (n+2)) * (factor K * log Y ^ 2) by positivity)
  push_cast at hu hb
  linarith only [hu,hb false false,hb false true,hb true false,hb true true]
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge
open Real (log)

def discriminant (t : ℕ) := 2*t*(2*t-1)*(2*t-2)

theorem discr_pos {t : ℕ} (ht : 2 ≤ t) : 0 < discriminant t := by
  unfold discriminant
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem twice_root {p : ℕ} (hp : p.Prime) (hl : 2 < p) (b : Bool) :
    2 * rootAt p b ≡ (if b then 1 else 0) [MOD p] := by
  cases b
  · exact Nat.ModEq.refl 0
  · have := hp.eq_two_or_odd
    change 2*((p+1)/2) % p = 1 % p
    rw [show 2*((p+1)/2) = 1+p by omega,Nat.add_mod_right]

theorem omitted_subset {K Y t : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t) :
    primes K Y \ pairPrimes K Y t ⊆ (discriminant t).primeFactors := by
  intro p h
  obtain ⟨hp,he⟩ := mem_sdiff.mp h
  obtain ⟨hp',hl,_⟩ := prime_info.mp hp
  refine mem_primeFactors.mpr ⟨hp',?_,(discr_pos ht).ne'⟩
  simp only [pairPrimes,mem_filter,hp,true_and] at he
  push Not at he
  obtain ⟨b,c,he⟩ := he
  have he' : t ≡ rootAt p b + rootAt p c [MOD p] := he
  have hh := he'.mul_left 2
  rw [mul_add] at hh
  have hh' := hh.trans ((twice_root hp' (by omega) b).add (twice_root hp' (by omega) c))
  have hd := (Nat.modEq_iff_dvd' (by split_ifs <;> omega :
    (if b then 1 else 0)+(if c then 1 else 0) ≤ 2*t)).mp hh'.symm
  unfold discriminant
  cases b <;> cases c <;> norm_num at hd
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  · exact dvd_mul_of_dvd_right hd _

theorem primes_card_log {u : ℕ} (hu : 0 < u) : u.primeFactors.card ≤ Nat.log 2 u := by
  apply Nat.le_log_of_pow_le (by decide)
  have hh : (∏ _ ∈ u.primeFactors, 2) ≤ ∏ p ∈ u.primeFactors, p :=
    prod_le_prod' fun p h => (mem_primeFactors.mp h).1.two_le
  rw [prod_const] at hh
  exact hh.trans (Nat.le_of_dvd hu (prod_primeFactors_dvd _))

theorem drop_half {K Y t : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t)
    (hl : 8 * Nat.log 2 (discriminant t) ≤ K) :
    1/2 ≤ dropFactor K Y (pairPrimes K Y t) := by
  let D := primes K Y \ pairPrimes K Y t
  have hc : D.card ≤ Nat.log 2 (discriminant t) :=
    (card_le_card (omitted_subset hk ht)).trans (primes_card_log (discr_pos ht))
  have hb : (8:ℝ) * D.card ≤ K := by exact_mod_cast (show 8 * D.card ≤ K by omega)
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hr : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2 := by
    calc
      _ ≤ ∑ _ ∈ D, 4/(K:ℝ) := by
        apply sum_le_sum
        intro p hp
        exact div_le_div_of_nonneg_left (by norm_num) hK
          (by exact_mod_cast (prime_info.mp (mem_sdiff.mp hp).1).2.1.le)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hK]
        linarith
  have hp : ∀ p ∈ D, p.Prime := fun _ h => (prime_info.mp (mem_sdiff.mp h).1).1
  have he := euler_drop hp
  rw [prod_pow] at he
  have hf : 0 < ∏ p ∈ D, euler p := prod_pos fun p h => euler_pos (hp p h)
  change 1/2 ≤ ∏ p ∈ D, euler p
  nlinarith

theorem uniform_edges {K Y n : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ n+3)
    (hl : 8 * Nat.log 2 (discriminant (n+2)) ≤ K) :
    ((like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)) *
      (factor K * log Y ^ 2) ≤ 32*(n+3) := by
  have hu := pointwise_edges hk hy ht
  have hd := drop_half (Y := Y) hk (by omega : 2 ≤ n+2) hl
  have hf := factor_pos K
  by_cases h : 0 ≤ (like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)
  · linarith only [hu,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd
      (show 0 ≤ factor K * log Y ^ 2 by positivity)) h]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans (by positivity)
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset
open Real (log)
noncomputable def recip (p : ℕ) := (p:ℝ)⁻¹

theorem mass_harmonic {K : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    total recip P K ≤ 1 + 10 * log K := by
  have hi : Set.InjOn modulus (small P K) := by
    intro D hd E he hh
    have h₁ := mem_powerset.mp (mem_filter.mp hd).1
    have h₂ := mem_powerset.mp (mem_filter.mp he).1
    have hh' := congrArg Nat.primeFactors hh
    unfold modulus at hh'
    rwa [primeFactors_prod (fun p h => hp p (h₁ h)),primeFactors_prod (fun p h => hp p (h₂ h))] at hh'
  have hs : (small P K).image modulus ⊆ Icc 1 (K^10) := by
    intro i h
    obtain ⟨D,hd,rfl⟩ := mem_image.mp h
    have hd' := mem_powerset.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨modulus_pos (fun p h => hp p (hd' h)),(mem_filter.mp hd).2⟩
  calc
    _ = ∑ i ∈ (small P K).image modulus, (i:ℝ)⁻¹ := by
      rw [sum_image hi]
      simp [total,mass,recip,modulus]
    _ ≤ ∑ i ∈ Icc 1 (K^10), (i:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = (harmonic (K^10) : ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := by
      have h := harmonic_le_one_add_log (K^10)
      rw [Nat.cast_pow,Real.log_pow] at h
      norm_num at h
      exact h

theorem recip_bound {K : ℕ} (hk : 8 ≤ K) :
    ∏ p ∈ primes 8 K, (1+recip p) ≤ 2*(1+10*log K) := by
  let P := primes 8 K
  let F := ∏ p ∈ P, (1+recip p)
  have hp : ∀ p ∈ P, 5 ≤ p := by
    intro p h
    have := (prime_info.mp h).2.1
    omega
  have hr (p) (h : p ∈ P) : 0 < recip p := by
    have := hp p h
    unfold recip
    positivity
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (hr p h).le
  have hl : 0 < log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hv : 10 * log K * F ≤
      (∑ D ∈ P.powerset, mass recip D * log (modulus D)) +
        10 * log K * total recip P K := by
    have hh : F = ∑ D ∈ P.powerset, mass recip D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass recip D := prod_nonneg fun p h =>
      (hr p (mem_powerset.mp hd h)).le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hK : 0 < K := by omega
      have hb := Real.log_le_log (show 0 < (↑(K^10 : ℕ):ℝ) by positivity)
        (show (↑(K^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum recip P (fun p h => ⟨hr p h,hp p h⟩)] at hv
  have hc : (∑ p ∈ P, (recip p / (1+recip p)) * log p) ≤ 2*log K := by
    refine le_trans ?_ (prime_log_bound K (by omega))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show P ⊆ K.primesLE from sdiff_subset)
      (f := fun p : ℕ => log p / (p:ℝ))
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
    apply sum_le_sum
    intro p h
    rw [div_eq_mul_inv (log p),mul_comm (log p)]
    exact mul_le_mul_of_nonneg_right (div_le_self (hr p h).le
      (le_add_of_nonneg_right (hr p h).le)) (Real.log_natCast_nonneg p)
  have hh := mul_le_mul_of_nonneg_left hc hF
  have ht := mass_harmonic (K := K) (P := P) (fun _ h => (prime_info.mp h).1)
  change F ≤ _
  apply le_of_mul_le_mul_left _ hl
  unfold F at *
  linarith only [hv,hh,mul_le_mul_of_nonneg_left ht hl.le,
    mul_nonneg hl.le (show 0 ≤ ∏ p ∈ P, (1+recip p) from hF)]
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge
open Real (log)

theorem telescope {K : ℕ} (hk : 1 ≤ K) :
    ∏ p ∈ Icc 2 K, (1 - (p:ℝ)⁻¹ ^ 2) = ((K:ℝ)+1)/(2*K) := by
  induction K, hk using Nat.le_induction with
  | base => norm_num
  | succ K h ih =>
    rw [prod_Icc_succ_top (by omega),ih,Nat.cast_succ]
    have hh : (0:ℝ) < K := by exact_mod_cast h
    field_simp
    ring

theorem factor_lower {K : ℕ} (hk : 8 ≤ K) :
    factor 8 ≤ 16 * (1+10 * log K)^2 * factor K := by
  let P := primes 8 K
  have hp : P ⊆ Icc 2 K := by
    intro p h
    obtain ⟨_,h₁,h₂⟩ := prime_info.mp h
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  have hs : 1/2 ≤ ∏ p ∈ P, (1 - (p:ℝ)⁻¹ ^ 2) := by
    apply le_trans _ (prod_le_prod_of_subset_of_le_one hp _ _)
    · rw [telescope (by omega)]
      have h : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      rw [le_div_iff₀ (by positivity : 0 < 2*(K:ℝ))]
      linarith
    · intro i hi
      have h : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by have := mem_Icc.mp hi;omega)
      exact sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h))
    · intro i _ _
      exact sub_le_self _ (sq_nonneg _)
  have he : (∏ p ∈ P, (1 - (p:ℝ)⁻¹ ^ 2))^2 =
      (∏ p ∈ P, (1+recip p))^2 * (∏ p ∈ P, euler p) := by
    rw [← prod_pow,← prod_pow,← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    unfold recip euler
    ring
  have hf : factor K = (∏ p ∈ P, euler p) * factor 8 :=
    (prod_sdiff (primesLE_mono hk) (f := euler)).symm
  have h₀ : 0 ≤ ∏ p ∈ P, (1+recip p) :=
    prod_nonneg (by intros;unfold recip; positivity)
  have h₁ : 0 ≤ ∏ p ∈ P, euler p :=
    prod_nonneg fun _ h => (euler_pos (prime_info.mp h).1).le
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hs 2
  rw [he] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h₀ (recip_bound hk) 2) h₁)
  rw [hf]
  linarith only [mul_le_mul_of_nonneg_right h₃ (factor_pos 8).le]

theorem explicit_edges {K Y n : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ n+3)
    (hl : 8 * Nat.log 2 (discriminant (n+2)) ≤ K) :
    ((like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)) *
      (factor 8 * log Y ^ 2) ≤ 512*(n+3)*(1+10*log K)^2 := by
  have hu := uniform_edges hk hy ht hl
  by_cases h : 0 ≤ (like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)
  · linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (1+10*log K)),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (factor_lower hk)
        (sq_nonneg (log Y))) h]
  · have := factor_pos 8
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans (by positivity)
end A239428.Sift
#print axioms A239428.Sift.explicit_edges
