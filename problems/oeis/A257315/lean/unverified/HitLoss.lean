import ValueClear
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

structure WeightedHit (l p c : ℕ) : Prop where
  two : 2 ≤ c
  lt : c < p
  success : (p*c-32).Prime
  test : c^l < p*c ∨ c.minFac^l < p

def hitCeiling (l B c : ℕ) := max (c^2) ((max B c.minFac)^l)

noncomputable def hitWeight (l B p c : ℕ) : ℝ :=
  max (height (p*c) - height (hitCeiling l B c)) 0

open scoped Classical in
noncomputable def weightedHits (l p : ℕ) : Finset ℕ :=
  (Finset.range p).filter (WeightedHit l p)

noncomputable def hitTotal (l B p : ℕ) : ℝ :=
  ∑ c ∈ weightedHits l p, hitWeight l B p c

lemma mem_weightedHits : c ∈ weightedHits l p ↔ WeightedHit l p c := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.lt,h⟩⟩

lemma hitTotal_nonneg (l B p : ℕ) : 0 ≤ hitTotal l B p :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma WeightedHit.total (h : WeightedHit l p c) (B : ℕ) :
    height (p*c) - height (hitCeiling l B c) ≤ hitTotal l B p :=
  (le_max_left _ 0).trans (Finset.single_le_sum
    (f := hitWeight l B p) (fun _ _ => le_max_right _ _) (mem_weightedHits.mpr h))

lemma Regime.past (hr : Regime l B) (hg : B^l < p) : 35 < p :=
  (hr.2.1.trans (hr.2.2.1 B le_rfl).1).trans_lt hg

lemma WeightedHit.small_next (h : WeightedHit l p c) (hr : Regime l B)
    (hk : 3 ≤ k) (he : a k = p*c) : a (k+1) ≤ (max B c.minFac)^l := by
  have hd : c.minFac ∣ a k := by rw [he]; exact (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
  exact (hr.2.2.1 _ (le_max_left B c.minFac)).2 _ (by omega : 2 ≤ k) _
    (Nat.minFac_prime (by have := h.two; omega)) hd (le_max_right _ _)

lemma WeightedHit.next_ne (h : WeightedHit l p c) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hk : 3 ≤ k) (he : a k = p*c) :
    a (k+1) ≠ p := by
  intro hnext
  have hc := h.two
  rcases h.test with hh|hh
  · obtain ⟨s,_,_,hs,hle,_⟩ := entered_before hr.2.1 hg (hr.past hg)
      (fun n hn => (hr.2.2.1 _ hn).2) hp hnext (by omega : 1 ≤ k) (by omega) hc he
    exact hh.not_ge (hle.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hs) _))
  have hle := h.small_next hr hk he
  rw [hnext] at hle
  rcases le_total B c.minFac with hb|hb
  · rw [max_eq_right hb] at hle
    exact hh.not_ge hle
  rw [max_eq_left hb] at hle
  exact hg.not_ge hle

lemma WeightedHit.loss_bound (h : WeightedHit l p c) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hk : 3 ≤ k) (he : a k = p*c) :
    hitWeight l B p c ≤ loss k := by
  have hc := h.two
  have hcap : adjusted (k+1) ≤ hitCeiling l B c := by
    by_cases hpr : (a (k+1)).Prime
    · have hd := (prime_neighbors (by omega) hpr).1
      rw [Nat.add_sub_cancel,he] at hd
      have hd' := (hpr.dvd_mul.mp hd).resolve_left
        (mt (Nat.prime_dvd_prime_iff_eq hpr hp).mp (h.next_ne hr hp hg hk he))
      exact ((adjusted_bounds (by omega : 3 ≤ k+1)).2.trans
        (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd') 2)).trans (le_max_left _ _)
    rw [adjusted_eq hpr]
    exact (h.small_next hr hk he).trans (le_max_right _ _)
  have hx : ¬(a k).Prime := by rw [he]; exact Nat.not_prime_mul hp.ne_one (by omega)
  unfold hitWeight loss
  rw [adjusted_eq hx,he]
  exact max_le_max (sub_le_sub_left (height_mono (adjusted_ge (by omega)) hcap) _) le_rfl
#print axioms WeightedHit.loss_bound

lemma WeightedHit.previous (h : WeightedHit l p c) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hi : 3 ≤ i) (hd : p ∣ a i)
    (hlarge : p^2 ≤ a (i+1)) :
    ∃ k ≤ i, 3 ≤ k ∧ a k = p*c ∧ hitWeight l B p c ≤ loss k := by
  have hpr := h.success
  have hm := hpr.two_le
  have he : p*c-32+32 = p*c := by omega
  have hlt : p*c < p^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left h.lt hp.pos
  obtain ⟨k,hk,hki,hke⟩ := saturated (by omega : 2 ≤ i) hp hd hpr
    (by rw [he]; exact dvd_mul_right _ _) (by rw [he]; exact hlt.trans_le hlarge)
  rw [he] at hke
  have hk' : 3 ≤ k := by
    have hh := hr.past hg
    have hb := Nat.le_mul_of_pos_right p (by have := h.two; omega : 0 < c)
    by_contra! hn
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl; omega
    have : a 2 = 35 := rfl; omega
  exact ⟨k,hki,hk',hke,h.loss_bound hr hp hg hk' hke⟩

def GainReach (l B N p : ℕ) : Prop :=
  p.Prime ∧ B^l < p ∧ ∃ i < N, 3 ≤ i ∧ p ∣ a i ∧ p^2 ≤ a (i+1)

lemma sum_hitTotal (hr : Regime l B) (hS : ∀ p ∈ S, GainReach l B N p) :
    ∑ p ∈ S, hitTotal l B p ≤ ∑ k ∈ Finset.range N, loss k := by
  let E := S.sigma (fun p => weightedHits l p)
  have ht (z : Σ _p : ℕ, ℕ) (hz : z ∈ E) : z.1.Prime ∧ WeightedHit l z.1 z.2 :=
    ⟨(hS _ (Finset.mem_sigma.mp hz).1).1,mem_weightedHits.mp (Finset.mem_sigma.mp hz).2⟩
  have hex : ∀ z ∈ E, ∃ k < N, a k = z.1*z.2 ∧ hitWeight l B z.1 z.2 ≤ loss k := by
    intro z hz
    obtain ⟨hp,hg,i,hi,hi',hd,hb⟩ := hS _ (Finset.mem_sigma.mp hz).1
    obtain ⟨k,hk,_,he,hh⟩ := (ht z hz).2.previous hr hp hg hi' hd hb
    exact ⟨k,hk.trans_lt hi,he,hh⟩
  choose! f hf using hex
  have hin : Set.InjOn f E := by
    rintro ⟨p,c⟩ hz ⟨q,d⟩ hw he
    obtain ⟨hp,hc⟩ := ht _ hz
    obtain ⟨hq,hd⟩ := ht _ hw
    have heq : p*c = q*d := (hf _ hz).2.1.symm.trans ((congrArg a he).trans (hf _ hw).2.1)
    have hpq : p = q := by
      apply large_factor_eq (m := p*c) _ hp hq (dvd_mul_right _ _) (by rw [heq]; exact dvd_mul_right _ _)
      · rw [sq]; exact Nat.mul_le_mul_left _ hc.lt.le
      · rw [heq,sq]; exact Nat.mul_le_mul_left _ hd.lt.le
      · exact Nat.mul_pos hp.pos (by have : 2 ≤ c := hc.two; omega)
    subst q
    obtain rfl := Nat.eq_of_mul_eq_mul_left hp.pos heq
    rfl
  have hs : E.image f ⊆ Finset.range N := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hf z hz).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => loss_nonneg k))
  rw [Finset.sum_image hin]
  have hh := Finset.sum_le_sum (s := E) (fun z hz => (hf z hz).2.2)
  unfold E at hh
  rw [Finset.sum_sigma] at hh
  exact hh
#print axioms sum_hitTotal
