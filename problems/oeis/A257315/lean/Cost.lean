import Balance
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def orderCost (l K : ℕ) : ℕ := 2*l*(K+1)
def depth (l K : ℕ) : ℕ := l*2*l^(orderCost l K)

lemma depth_base (hl : 2 ≤ l) : l*2*l^2 ≤ depth l K := by
  unfold depth orderCost
  have h1 : 2 ≤ 2*l*(K+1) := (by omega : 2 ≤ 2*l).trans (Nat.le_mul_of_pos_right (2*l) (Nat.succ_pos K))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h1)

lemma depth_large (hl : 2 ≤ l) : l < depth l K :=
  (energy_exponent hl).trans_le (depth_base hl)

open scoped Classical in
noncomputable def dirty (e p Y : ℕ) : Finset ℕ :=
  (Finset.range (Y+1)).filter fun m => p ∣ m ∧ (m-32).Prime ∧
    ∃ s : ℕ, s.Prime ∧ s^e ≤ p ∧ s ∣ m

lemma mem_dirty : m ∈ dirty e p Y ↔ m ≤ Y ∧ p ∣ m ∧ (m-32).Prime ∧
    ∃ s : ℕ, s.Prime ∧ s^e ≤ p ∧ s ∣ m := by
  classical
  simp [dirty]

lemma dirty_mono (h : X ≤ Y) : dirty e p X ⊆ dirty e p Y := by
  intro m hm
  rw [mem_dirty] at hm ⊢
  exact ⟨hm.1.trans h,hm.2⟩

lemma dirty_pos (h : Stain e p) (hY : p^2 ≤ Y) : 1 ≤ (dirty e p Y).card := by
  obtain ⟨m,hm,h⟩ := h
  exact Finset.card_pos.mpr ⟨m,mem_dirty.mpr ⟨hm.trans hY,h⟩⟩

def Reaches (N p Y : ℕ) : Prop :=
  p.Prime ∧ ∃ i < N, 2 ≤ i ∧ p ∣ a i ∧ a (i+1) = Y

lemma Reaches.sat (h : Reaches N p Y) (hm : m ∈ dirty e p Y) :
    ∃ k, 1 ≤ k ∧ k ≤ N ∧ a k = m := by
  obtain ⟨hp,i,hi,hi2,hd,he⟩ := h
  obtain ⟨hle,hp',ht,_⟩ := mem_dirty.mp hm
  have hsub : m-32+32 = m := by have := ht.two_le; omega
  rcases hle.eq_or_lt with h|h
  · exact ⟨i+1,by omega,hi,he.trans h.symm⟩
  obtain ⟨k,hk,hki,hke⟩ := saturated hi2 hp hd ht (by rwa [hsub]) (by rwa [hsub,he])
  exact ⟨k,hk,by omega,hke.trans hsub⟩

lemma deep_loss (hi : 3 ≤ i) (hcomp : ¬(a i).Prime)
    (hpow : (a (i+1)^2)^e ≤ a i) :
    Real.log e ≤ loss i := by
  by_cases he : e = 0
  · rw [he,Nat.cast_zero,Real.log_zero]; exact loss_nonneg _
  have hg := adjusted_ge (by omega : 3 ≤ i+1)
  have hle := (Nat.pow_le_pow_left (adjusted_bounds (by omega : 3 ≤ i+1)).2 _).trans hpow
  have hh := height_mono (one_lt_pow₀ hg he) hle
  rw [height_power hg (by omega)] at hh
  unfold loss
  rw [adjusted_eq hcomp]
  exact le_max_of_le_left (by linarith)


lemma dirty_loss (hr : Regime l B) (hp : p.Prime)
    (hb : B^(depth l K) < p) (hk : 1 ≤ k) (hm : a k ∈ dirty (depth l K) p Y) :
    (orderCost l K : ℝ) * Real.log l ≤ loss k := by
  obtain ⟨hl,hB,hc,_⟩ := hr
  obtain ⟨_,hd,hmp,s,hs,hsl,hsd⟩ := mem_dirty.mp hm
  have hpm := Nat.le_of_dvd (by have := hmp.two_le; omega : 0 < a k) hd
  have he := depth_large (K := K) hl
  have hbp : 35 < p := (hB.trans (Nat.le_self_pow (by omega : depth l K ≠ 0) _)).trans_lt hb
  have hcomp : ¬(a k).Prime := by
    intro h
    have hps := ((Nat.prime_dvd_prime_iff_eq hs h).mp hsd).trans
      ((Nat.prime_dvd_prime_iff_eq hp h).mp hd).symm
    subst s
    have := Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < depth l K)
    rw [pow_one] at this
    omega
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  have hy := (hc (max B s) (le_max_left _ _)).2 _ (by omega : 2 ≤ k) _
    hs hsd (le_max_right _ _)
  rw [← Real.log_pow,← Nat.cast_pow]
  apply deep_loss hk3 hcomp
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left hy 2) _).trans
  rw [← pow_mul,← pow_mul,← mul_assoc]
  apply le_trans _ hpm
  rcases le_total B s with h|h
  · rwa [max_eq_right h]
  rw [max_eq_left h]
  exact hb.le

open scoped Classical in
noncomputable def lossValues (l K N : ℕ) : Finset ℕ :=
  ((Finset.range (N+1)).filter
    (fun k => 0 < a k ∧ (orderCost l K : ℝ) * Real.log l ≤ loss k)).image a

lemma dirty_subset_lossValues (hr : Regime l B) (hy : Reaches N p Y)
    (hb : B^(depth l K) < p) :
    dirty (depth l K) p Y ⊆ lossValues l K N := by
  classical
  intro m hm
  obtain ⟨k,hk,hkn,rfl⟩ := hy.sat hm
  have := (mem_dirty.mp hm).2.2.1.two_le
  exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by omega,dirty_loss hr hy.1 hb hk hm⟩,rfl⟩


lemma lossValues_bound (hl : 2 ≤ l) :
    ((lossValues l K N).card : ℝ) * ((orderCost l K : ℝ) * Real.log l) ≤
      ∑ i ∈ Finset.range (N+1), loss i := by
  classical
  let S := (Finset.range (N+1)).filter
    (fun k => 0 < a k ∧ (orderCost l K : ℝ) * Real.log l ≤ loss k)
  have hle : (lossValues l K N).card ≤ S.card := Finset.card_image_le
  have hpos := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l)
  apply (mul_le_mul_of_nonneg_right (show ((lossValues l K N).card : ℝ) ≤ S.card by
    exact_mod_cast hle) (by positivity : 0 ≤ (orderCost l K : ℝ) * Real.log l)).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ Finset.range (N+1) from
    Finset.filter_subset _ _) (fun i _ _ => loss_nonneg i))
  exact Finset.sum_le_sum (fun k hk => (Finset.mem_filter.mp hk).2.2)

lemma count_dirty (hr : Regime l B)
    (P : Finset ℕ) (Y : ℕ → ℕ)
    (h : ∀ p ∈ P, B^(depth l K) < p ∧ Reaches N p (Y p) ∧ Y p ≤ p^l) :
    ∑ p ∈ P, (dirty (depth l K) p (Y p)).card ≤ l * (lossValues l K N).card := by
  classical
  let D (p : ℕ) := dirty (depth l K) p (Y p)
  let T (p : ℕ) := (D p).image (fun m => (m,p))
  have hd : Set.PairwiseDisjoint (↑P : Set ℕ) T := by
    intro p _ q _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨n,_,he⟩ := Finset.mem_image.mp hy
    exact hne (congrArg Prod.snd he.symm)
  have ht (p : ℕ) : (dirty (depth l K) p (Y p)).card = (T p).card :=
    (Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)).symm
  simp_rw [ht]
  rw [← Finset.card_biUnion hd]
  have hmem (x : ℕ × ℕ) (hx : x ∈ P.biUnion T) :
      x.1 ∈ lossValues l K N ∧ x.2.Prime ∧ x.2 ∣ x.1 ∧ x.1 ≤ x.2^l := by
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hb,hy,hyl⟩ := h p hp
    obtain ⟨hm',hd,_⟩ := mem_dirty.mp hm
    exact ⟨dirty_subset_lossValues hr hy hb hm,hy.1,hd,hm'.trans hyl⟩
  apply Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun x hx => (hmem x hx).1)
  intro m hm
  let S := (P.biUnion T).filter (fun x => x.1 = m)
  have hinj : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
  have hpos : 0 < m := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp hi).2.1
  rw [← Finset.card_image_of_injOn hinj]
  apply count_big_divisors hpos
  intro q hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  rw [← he]
  exact (hmem _ hx).2


noncomputable def allowance (l K n : ℕ) : ℝ :=
  ((K:ℝ)+1) * Real.log l * n

lemma allowance_total (hr : Regime l B) (P : Finset ℕ) (Y : ℕ → ℕ)
    (h : ∀ p ∈ P, B^(depth l K) < p ∧ Reaches N p (Y p) ∧ Y p ≤ p^l) :
    2 * ∑ p ∈ P, allowance l K (dirty (depth l K) p (Y p)).card ≤
      ∑ i ∈ Finset.range (N+1), loss i := by
  have hl := hr.1
  have hpos := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l)
  have hle : ∑ p ∈ P, ((dirty (depth l K) p (Y p)).card : ℝ) ≤
      (l:ℝ) * (lossValues l K N).card := by exact_mod_cast count_dirty hr P Y h
  unfold allowance
  rw [← Finset.mul_sum]
  apply le_trans _ (lossValues_bound (K := K) hl)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ((K:ℝ)+1) * Real.log l))
    (by norm_num : (0:ℝ) ≤ 2))
  unfold orderCost
  push_cast
  exact le_of_eq (by ring)

#print axioms allowance_total

