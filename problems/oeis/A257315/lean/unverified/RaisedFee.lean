import Raised
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

def LiftBill (p Y c : ℕ) := 2 ≤ c ∧ c < p ∧ (p*c-32).Prime ∧ p*c ≤ Y

open scoped Classical in
noncomputable def bills (p Y : ℕ) := (Finset.range p).filter (LiftBill p Y)

lemma mem_bills : c ∈ bills p Y ↔ LiftBill p Y c := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2.1,h⟩⟩

noncomputable def roughCost (l B p c : ℕ) :=
  height (p*c) - (height (max B c.minFac) + lg l + bonus l)

open scoped Classical in
noncomputable def fullCost (l B p c : ℕ) :=
  max (roughCost l B p c) (if WeightedHit l p c then hitWeight l B p c else 0)

noncomputable def fullSum (l B p Y : ℕ) := ∑ c ∈ bills p Y, fullCost l B p c

lemma fullCost_nonneg (l B p c : ℕ) : 0 ≤ fullCost l B p c := by
  unfold fullCost
  apply le_max_of_le_right
  split
  · exact le_max_right _ _
  exact le_rfl

lemma LiftBill.single (h : LiftBill p Y c) (l B : ℕ) :
    roughCost l B p c ≤ fullSum l B p Y :=
  (le_max_left _ _).trans (Finset.single_le_sum (f := fullCost l B p)
    (fun _ _ => fullCost_nonneg _ _ _ _) (mem_bills.mpr h))

lemma fullSum_hit (hy : p^2 ≤ Y) (l B : ℕ) : hitTotal l B p ≤ fullSum l B p Y := by
  classical
  have hs : weightedHits l p ⊆ bills p Y := by
    intro c hc
    have hh := mem_weightedHits.mp hc
    exact mem_bills.mpr ⟨hh.two,hh.lt,hh.success,
      (Nat.mul_le_mul_left _ hh.lt.le).trans (by rwa [← sq])⟩
  apply le_trans (b := ∑ c ∈ weightedHits l p, fullCost l B p c)
  · apply Finset.sum_le_sum
    intro c hc
    rw [fullCost,if_pos (mem_weightedHits.mp hc)]
    exact le_max_right _ _
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => fullCost_nonneg _ _ _ _)

lemma WeightedHit.lift_cap (h : WeightedHit l p c) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hk : 3 ≤ k) (he : a k = p*c) :
    raised l (k+1) ≤ height (hitCeiling l B c) := by
  have hc := h.two
  by_cases hpr : (a (k+1)).Prime
  · have hd := (prime_neighbors (by omega) hpr).1
    rw [Nat.add_sub_cancel,he] at hd
    have hd' := (hpr.dvd_mul.mp hd).resolve_left
      (mt (Nat.prime_dvd_prime_iff_eq hpr hp).mp (h.next_ne hr hp hg hk he))
    have hle : a (k+1)^2 ≤ hitCeiling l B c :=
      (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd') 2).trans (le_max_left _ _)
    have hh := height_mono (one_lt_pow₀ hpr.one_lt (by decide : 2 ≠ 0)) hle
    rw [height_power hpr.one_lt (by decide),Nat.cast_ofNat] at hh
    rw [raised_prime hpr]
    linarith [(bonus_bounds hr.1).2]
  rw [raised_composite hpr]
  have h1 := (a_odd_and_ge_35 (by omega : 2 ≤ k+1)).2
  exact height_mono (by omega) ((h.small_next hr hk he).trans (le_max_right _ _))

lemma LiftBill.full_bound (h : LiftBill p Y c) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hk : 3 ≤ k) (he : a k = p*c) :
    fullCost l B p c ≤ fallAmt l k := by
  have hc := h.1
  have hb := hr.2.1
  have hl := hr.1
  have hx : ¬(a k).Prime := by rw [he]; exact Nat.not_prime_mul hp.ne_one (by omega)
  unfold fullCost fallAmt
  rw [raised_composite hx,he]
  apply max_le
  · have hd : c.minFac ∣ a k := by rw [he]; exact (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
    have hh := (hr.2.2.1 _ (le_max_left B c.minFac)).2 _ (by omega : 2 ≤ k) _
      (Nat.minFac_prime (by omega)) hd (le_max_right _ _)
    have hy := (a_odd_and_ge_35 (by omega : 2 ≤ k+1)).2
    have hu := height_mono (by omega : 1 < a (k+1)) hh
    rw [height_power (by omega) (by omega)] at hu
    exact le_max_of_le_left (sub_le_sub_left ((raised_bounds hl _).2.trans
      (add_le_add_left hu _)) _)
  split
  · rename_i hw
    exact max_le_max (sub_le_sub_left (hw.lift_cap hr hp hg hk he) _) le_rfl
  exact le_max_right _ _
#print axioms LiftBill.full_bound

lemma LiftBill.paid (h : LiftBill p (a (i+1)) c) (hr : Regime l B) (hi : LiftGain l B p i) :
    ∃ k ≤ i+1, a k = p*c ∧ fullCost l B p c ≤ fallAmt l k := by
  obtain ⟨hp,hd,_⟩ := hi.fact
  have ht := hi.time
  have hpr := h.2.2.1
  have hh := hpr.two_le
  have he : p*c-32+32 = p*c := by omega
  obtain ⟨k,hk,hki,hke⟩ : ∃ k ≥ 1, k ≤ i+1 ∧ a k = p*c := by
    rcases h.2.2.2.eq_or_lt with hh|hh
    · exact ⟨i+1,by omega,le_rfl,hh.symm⟩
    obtain ⟨k,hk,hki,hke⟩ := saturated (by omega : 2 ≤ i) hp hd hpr
      (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
    exact ⟨_,hk,by omega,hke.trans he⟩
  have hk' : 3 ≤ k := by
    have hl := hr.past hi.large
    have hpc := Nat.le_mul_of_pos_right p (by have := h.1; omega : 0 < c)
    by_contra! hn
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl; omega
    have : a 2 = 35 := rfl; omega
  exact ⟨k,hki,hke,h.full_bound hr hp hi.large hk' hke⟩

lemma total_fullSum (hr : Regime l B)
    (hS : ∀ p ∈ S, f p < N ∧ LiftGain l B p (f p)) :
    ∑ p ∈ S, fullSum l B p (a (f p+1)) ≤ ∑ k ∈ Finset.range (N+1), fallAmt l k := by
  let E := S.sigma (fun p => bills p (a (f p+1)))
  have ht (z : Σ _p : ℕ, ℕ) (hz : z ∈ E) :
      z.1.Prime ∧ LiftBill z.1 (a (f z.1+1)) z.2 :=
    ⟨(hS _ (Finset.mem_sigma.mp hz).1).2.fact.1,mem_bills.mp (Finset.mem_sigma.mp hz).2⟩
  have hex : ∀ z ∈ E, ∃ k < N+1, a k = z.1*z.2 ∧ fullCost l B z.1 z.2 ≤ fallAmt l k := by
    intro z hz
    obtain ⟨hn,hh⟩ := hS _ (Finset.mem_sigma.mp hz).1
    obtain ⟨k,hk,he,hk'⟩ := (ht z hz).2.paid hr hh
    exact ⟨k,by omega,he,hk'⟩
  choose! g hg using hex
  have hin : Set.InjOn g E := by
    rintro ⟨p,c⟩ hz ⟨q,d⟩ hw he
    obtain ⟨hp,hc⟩ := ht _ hz
    obtain ⟨hq,hd⟩ := ht _ hw
    have heq : p*c = q*d := (hg _ hz).2.1.symm.trans ((congrArg a he).trans (hg _ hw).2.1)
    have hpq : p = q := by
      apply large_factor_eq (m := p*c) _ hp hq (dvd_mul_right _ _) (by rw [heq]; exact dvd_mul_right _ _)
      · rw [sq]; exact Nat.mul_le_mul_left _ hc.2.1.le
      · rw [heq,sq]; exact Nat.mul_le_mul_left _ hd.2.1.le
      · exact Nat.mul_pos hp.pos (by have : 2 ≤ c := hc.1; omega)
    subst q
    obtain rfl := Nat.eq_of_mul_eq_mul_left hp.pos heq
    rfl
  have hs : E.image g ⊆ Finset.range (N+1) := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hg z hz).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_right _ _))
  rw [Finset.sum_image hin]
  have hh := Finset.sum_le_sum (s := E) (fun z hz => (hg z hz).2.2)
  unfold E at hh
  rw [Finset.sum_sigma] at hh
  exact hh
#print axioms total_fullSum
