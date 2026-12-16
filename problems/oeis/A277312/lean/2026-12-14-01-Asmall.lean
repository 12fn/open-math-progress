import Aap
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Negligible (s : ℕ → Finset ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ R : ℕ in atTop,
    C * Real.log (sizeR R) * (s R).card ≤ sizeR R

lemma Negligible.union {s t : ℕ → Finset ℕ} (hs : Negligible s) (ht : Negligible t) :
    Negligible (fun R => s R ∪ t R) := by
  intro C hc
  filter_upwards [hs (2*C) (by positivity),ht (2*C) (by positivity),
    log_size_top.eventually (eventually_ge_atTop 1)] with R h1 h2 h3
  have hl : 0 ≤ Real.log (sizeR R) := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (card_union_le (s R) (t R))) (by positivity : 0 ≤ C * Real.log (sizeR R))) ?_
  rw [Nat.cast_add]; linarith

lemma Negligible.biUnion {S : Finset ℕ} {s : ℕ → ℕ → Finset ℕ}
    (hs : ∀ l ∈ S, Negligible (s l)) :
    Negligible (fun R => S.biUnion (fun l => s l R)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro C _
    exact Eventually.of_forall (fun R => by simp)
  | @insert a S ha ih =>
    simp only [mem_insert,forall_eq_or_imp] at hs
    simp only [Finset.biUnion_insert]
    exact hs.1.union (ih hs.2)

def smoothImages (R : ℕ) :=
  (smoothSet (sizeR R) (levelR R ^ 1000)).image fun k => k - carmichael k

lemma smooth_negligible : Negligible smoothImages := by
  intro C hc
  filter_upwards [smooth_small, log_size_top.eventually (eventually_ge_atTop C)] with R hs hl
  have ht := hc.trans_le hl
  have hh : ((smoothImages R).card:ℝ) ≤ (sizeR R:ℝ)/(Real.log (sizeR R))^2 :=
    (Nat.cast_le.mpr card_image_le).trans hs
  have hh' := (le_div_iff₀ (by positivity)).mp hh
  refine le_trans ?_ hh'
  rw [mul_comm _ (((smoothImages R).card):ℝ),sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl ht.le) (by positivity)

lemma level_error {C : ℝ} (hc : 0 < C) :
    ∀ᶠ R : ℕ in atTop, C * Real.log (sizeR R) ≤ (levelR R:ℝ)^2 := by
  filter_upwards [log_size_upper,(tendsto_natCast_atTop_atTop.comp level_tendsto).eventually
    (eventually_ge_atTop C)] with R hu h
  change C ≤ (levelR R:ℝ) at h
  have hl : Real.log (sizeR R) ≤ levelR R := by
    linarith [log_size_level R,show (0:ℝ) ≤ 2^(5*R) by positivity]
  rw [sq]
  exact mul_le_mul h hl (le_trans (by positivity) (log_size_low R)) (by positivity)

def smallPrimes (R : ℕ) := Icc 1 (levelR R)

lemma small_negligible : Negligible smallPrimes := by
  intro C hc
  filter_upwards [level_error hc] with R he
  have hh : (smallPrimes R).card = levelR R := by simp [smallPrimes,Nat.card_Icc]
  rw [hh]
  refine (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans ?_
  rw [← pow_succ, sizeR, Nat.cast_pow]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ levelR R by have := level_ge R; omega))
    (by unfold exponentR; omega)

def exceptional (l R : ℕ) := anyCover (sizeR R) (levelR R) (few (sizeR R) (levelR R) R l)

lemma exceptional_negligible {l : ℕ} (hl : l.Prime) : Negligible (exceptional l) := by
  intro C hc
  obtain ⟨D,hD⟩ := few_exp hl
  filter_upwards [hD,W_exp hl D (8*C) (by positivity),eventually_ge_atTop 4,
    size_tendsto.eventually (eventually_ge_atTop 2),
    level_error (C := 2*C) (by positivity)] with R hd hw hR hX he
  let V := levelR R
  let X := sizeR R
  let A := exponentR R
  have hV := level_ge R
  have hv : (1:ℝ) < V := by exact_mod_cast hV
  have hv' := Real.log_pos hv
  have hX' : 0 ≤ (X:ℝ) := by positivity
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hwp := W_pos (show 1 ≤ X by omega)
  have hlog : Real.log X = A * Real.log V := (log_sizes R).2
  have hτ : ∀ m ≤ X, (divs X m).card ≤ V^350 := fun _ h => divs_uniform hR h
  have hbound : ((exceptional l R).card:ℝ) ≤
      4 * X * W X ^ 3 * fewMass X V R l / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 :=
    anyCover_count hX hV hτ (filter_subset _ _)
  let e := Real.exp (D - (R:ℝ)/(4*l))
  have he0 : 0 < e := Real.exp_pos _
  have hmass := hd V
  change fewMass X V R l ≤ e * Real.log X at hmass
  have ht : 8*C*(A:ℝ)^2 * W X ^ 3 * e ≤ 1 := by
    calc
      _ ≤ 8*C*W X ^ 2 * W X ^ 3 * e := by
        have ha : (A:ℝ) ≤ W X := exponent_le_W R
        gcongr
      _ = 8*C*W X ^ 5*e := by ring
      _ ≤ _ := hw
  have hm : C * Real.log X * (4 * X * W X ^ 3 * fewMass X V R l / (Real.log V)^2)
      ≤ (X:ℝ)/2 := by
    calc
      _ ≤ C * Real.log X * (4 * X * W X ^ 3 * (e * Real.log X) / (Real.log V)^2) := by
        gcongr
      _ = (X:ℝ)/2 * (8*C*(A:ℝ)^2 * W X ^ 3 * e) := by rw [hlog]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  have herr : C * Real.log X * ((X:ℝ)/(V:ℝ)^10) ≤ (X:ℝ)/2 := by
    have hl' : 2*C * Real.log X ≤ (V:ℝ)^10 := he.trans
      (pow_le_pow_right₀ hv.le (by decide : 2 ≤ 10))
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hl' hX']
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ C * Real.log X)).trans ?_
  rw [mul_add]
  linarith only [hm,herr]

lemma Negligible.missing {s : ℕ → Finset ℕ} (hs : Negligible s) :
    ∀ᶠ R : ℕ in atTop, ∃ p ∈ Nat.primesLE ⌊(sizeR R:ℝ)/2⌋₊, p ∉ s R := by
  filter_upwards [hs 16 (by norm_num),size_tendsto.eventually prime_lower,
    size_tendsto.eventually (eventually_ge_atTop 2)] with R hh hp hx
  by_contra! h
  have hl := Real.log_pos (show (1:ℝ) < sizeR R by exact_mod_cast hx)
  have hk := hp.trans (Nat.cast_le (α := ℝ) |>.mpr (card_le_card
    (show Nat.primesLE ⌊(sizeR R:ℝ)/2⌋₊ ⊆ s R from h)))
  have hm := (div_le_iff₀ (by positivity)).mp hk
  linarith [show (1:ℝ) < sizeR R by exact_mod_cast hx]

noncomputable def pool (R : ℕ) := Nat.primesLE ⌊(sizeR R:ℝ)/2⌋₊

def Typical (P : ℕ → ℕ → Prop) : Prop :=
  ∃ s : ℕ → Finset ℕ, Negligible s ∧ ∀ᶠ R : ℕ in atTop, ∀ p ∈ pool R, p ∉ s R → P R p

lemma Typical.choose {P : ℕ → ℕ → Prop} (h : Typical P)
    {bad : ℕ → Finset ℕ} (hb : Negligible bad) :
    ∀ᶠ R : ℕ in atTop, ∃ p ∈ pool R, p ∉ bad R ∧ P R p := by
  obtain ⟨s,hs,ht⟩ := h
  filter_upwards [(hs.union hb).missing,ht] with R hh hr
  obtain ⟨p,hp,hout⟩ := hh
  rw [mem_union,not_or] at hout
  exact ⟨p,hp,hout.2,hr _ hp hout.1⟩

theorem many_residues_typical (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l) :
    Typical fun R p => levelR R < p ∧ p.Prime ∧ Real.log p ≤ (2:ℝ)^(5*R) ∧ 2*p ≤ sizeR R ∧
      ∀ k < p^2, k - carmichael k = p → ∀ l ∈ S, R ≤ l * cnt l k := by
  have hs := small_negligible.union (smooth_negligible.union
    (Negligible.biUnion (S := S) (s := exceptional) fun l hl =>
      exceptional_negligible (hS l hl)))
  refine ⟨_,hs,?_⟩
  filter_upwards [log_size_upper] with R htop p hp hout
  obtain ⟨hpl,hpr⟩ := Nat.mem_primesLE.mp hp
  simp only [mem_union,not_or,mem_biUnion,not_exists,not_and] at hout
  let X := sizeR R
  let V := levelR R
  have hV := level_ge R
  have hvp : levelR R < p := lt_of_not_ge fun ht =>
    hout.1 (mem_Icc.mpr ⟨hpr.one_lt.le,ht⟩)
  have h2p : 2*p ≤ X := by
    have hf := (Nat.cast_le (α := ℝ) |>.mpr hpl).trans
      (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)/2))
    exact_mod_cast (show 2*(p:ℝ) ≤ X by linarith)
  have hpu : Real.log p ≤ Real.log X := Real.log_le_log (by have := hpr.pos; positivity)
    (by exact_mod_cast (show p ≤ X by omega))
  refine ⟨hvp,hpr,hpu.trans htop,h2p,?_⟩
  intro k hk he l hl
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ X := by omega
  have hq : ∃ q ∈ k.primeFactors, V^1000 < q := by
    by_contra! h
    apply hout.2.1
    apply mem_image.mpr
    exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq => Nat.mem_primesLE.mpr ⟨h q hq,Nat.prime_of_mem_primeFactors hq⟩⟩,he⟩
  by_contra! hc
  apply hout.2.2 l hl
  refine anyCover_mem hV hpr hvp hpk hx hsq he hn hq ?_
  intro m hm hs' hd hmul
  have hcnt : cnt l m ≤ cnt l k :=
    card_le_card (filter_subset_filter _ (Nat.primeFactors_mono hd hsq.ne_zero))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
    (pow_pos (show 0 < V by unfold V; omega) 1000)).mpr hmul⟩,hs',
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hcnt) hc⟩

theorem many_residues (S : Finset ℕ) (hS : ∀ l ∈ S, Nat.Prime l) :
    ∀ᶠ R : ℕ in atTop, ∃ p > levelR R, p.Prime ∧ Real.log p ≤ (2:ℝ)^(5*R) ∧
      ∀ k < p^2, k - carmichael k = p → ∀ l ∈ S, R ≤ l * cnt l k := by
  filter_upwards [(many_residues_typical S hS).choose small_negligible] with R h
  obtain ⟨p,_,_,hp,pr,ht,_,hh⟩ := h
  exact ⟨p,hp,pr,ht,hh⟩
