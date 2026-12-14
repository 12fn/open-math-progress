import RaisedPowers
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

lemma EarlierPair.cost_size (h : EarlierPair p c k) (hr : Regime l B)
    (hg : B^l < p) (hc : 2 ≤ c) :
    p*c ≤ joint (k-1)^l ∧ p ≤ joint (k-1)^(l-1) := by
  have ht := h.time
  have hl := hr.1
  have hj := joint_spec (by omega : 2 ≤ k-1)
  have hsize := hr.at_divisor hj.1 hj.2.1.two_le hj.2.2.1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),h.value] at hsize
  have hg' := hg.trans_le (Nat.le_mul_of_pos_right p (by omega : 0 < c))
  have hb : B ≤ joint (k-1) := by
    by_contra! hlt
    rw [max_eq_left hlt.le] at hsize
    exact hg'.not_ge hsize
  rw [max_eq_right hb] at hsize
  refine ⟨hsize,Nat.le_of_mul_le_mul_right ?_ hj.2.1.pos⟩
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ l)]
  exact (Nat.mul_le_mul_left p (Nat.le_of_dvd (by omega) h.enter)).trans hsize

lemma EarlierPair.next_raised (h : EarlierPair p c k) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hc : 2 ≤ c) (hlt : c < p) :
    raised l (k+1) ≤ height p := by
  have ht := h.time
  have hl := hr.1
  by_cases hpr : (a (k+1)).Prime
  · have h1 := (joint_spec (by omega : 2 ≤ k-1)).2.1
    have hj := joint_spec (by omega : 2 ≤ k)
    have he := (Nat.prime_dvd_prime_iff_eq hj.2.1 hpr).mp hj.2.2.2
    have hd := ((Nat.coprime_primes h1 hj.2.1).mpr h.change).mul_dvd_of_dvd_of_dvd h.enter h.leave
    rw [he,mul_comm] at hd
    have hu := (Nat.le_of_dvd (by omega) hd).trans hlt.le
    have hle := h.low.le.trans (h.cost_size hr hg hc).2
    have hpow : a (k+1)^l ≤ p^(l-1) := by
      calc
        _ = a (k+1)^(l-1)*a (k+1) := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ l)]
        _ ≤ (a (k+1)*joint (k-1))^(l-1) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hle
        _ ≤ _ := Nat.pow_le_pow_left hu _
    have hh := height_mono (one_lt_pow₀ hpr.one_lt (by omega : l ≠ 0)) hpow
    rw [height_power hpr.one_lt (by omega),height_power hp.one_lt (by omega)] at hh
    rw [raised_prime hpr]
    unfold bonus lg
    linarith
  rw [raised_composite hpr]
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ k+1)).2
  exact height_mono (by omega) h.low.le

lemma EarlierPair.rank_cost (h : EarlierPair p c k) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hc : 2 ≤ c) (hlt : c < p) :
    bonus l ≤ height (p*c) - height p ∧ height (p*c) - height p ≤ fallAmt l k := by
  constructor
  · have hh := (cofactor_iff hr.1 hp.one_lt hc).mp
      ((h.cost_size hr hg hc).1.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) h.enter) _))
    linarith
  have hh := h.next_raised hr hp hg hc hlt
  have hw := (raised_bounds hr.1 k).1
  rw [h.value] at hw
  exact le_max_of_le_left (sub_le_sub hw hh)
#print axioms EarlierPair.rank_cost

lemma LiftGap.small_source (h : LiftGap l B p i j) (hr : Regime l B)
    (hy : a (j+1) < p^2) : i = j ∧ (a j).Prime ∧ a j = p := by
  have hx : (a i).Prime := by
    by_contra hn
    exact hy.not_ge (h.pay_total hr hn).1.le
  have hz : (a j).Prime := by
    by_contra hn
    have ht := h.last.time
    have h1 := (a_odd_and_ge_35 (by omega : 2 ≤ j)).2
    have hs := Nat.minFac_sq_le_self (by omega : 0 < a j) hn
    rw [h.last.factor] at hs
    exact hy.not_ge (hs.trans (h.last.size hr).1.le)
  have he := hx.minFac_eq.symm.trans h.first.factor
  have hf := hz.minFac_eq.symm.trans h.last.factor
  exact ⟨h.order.eq_of_not_lt (fun hlt =>
    a_ne_of_lt (by have := h.first.time; omega : 1 ≤ i) hlt (he.trans hf.symm)),hz,hf⟩

def EarlyTest (l p d e : ℕ) : Prop :=
  (p*d-32).Prime ∧ 2 ≤ d ∧
  (∀ c ∈ earlierSet p d e, TwoFactors c ∧
    ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s*t ∣ c ∧ p*c ≤ s^l) ∧
  ((earlierSet p d e).card:ℝ)*bonus l ≤
    ∑ c ∈ earlierSet p d e, (height (p*c) - height p) ∧
  (∑ c ∈ earlierSet p d e, (height (p*c) - height p)) <
    height (p*e) - (height p + bonus l) ∧
  (((earlierSet p d e).card:ℝ)+1)*bonus l < Real.log 2

lemma LiftGap.rank (h : LiftGap l B p i j) (hr : Regime l B)
    (hy : a (j+1) < p^2) (he : a (j+1) = p*e) :
    ∃ d, EarlyTest l p d e := by
  obtain ⟨rfl,hpr,hx⟩ := h.small_source hr hy
  have hi := h.first.time
  have hp := h.first.fact.1
  have hg := h.first.large
  obtain ⟨d,hd⟩ := (prime_neighbors hi hpr).1
  rw [hx] at hd
  have hd2 : 2 ≤ d := by
    have hh := (a_odd_and_ge_35 (by omega : 2 ≤ i-1)).2
    by_contra! hlt
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
    · rw [mul_zero] at hd; omega
    rw [mul_one] at hd
    exact a_ne_of_lt (by omega : 1 ≤ i-1) (by omega : i-1 < i) (hd.trans hx.symm)
  have hep := Nat.lt_of_mul_lt_mul_left (he.ge.trans_lt (hy.trans_eq (sq p)))
  have hb (c) (hc : c ∈ earlierSet p d e) :
      2 ≤ c ∧ c < p ∧ ∃ k, k+1 < i ∧ EarlierPair p c k := by
    obtain ⟨hlt,hc,hne,hpc⟩ := Finset.mem_filter.mp hc
    have hce := Finset.mem_range.mp hlt
    refine ⟨hc,hce.trans hep,(earlier_success hp (hr.past hg) (by omega : 2 ≤ i)
      hx he hc hce hpc).resolve_left (fun hh => ?_)⟩
    exact hne (Nat.eq_of_mul_eq_mul_left hp.pos (hh.symm.trans hd))
  have h1 : ((earlierSet p d e).card:ℝ)*bonus l ≤
      ∑ c ∈ earlierSet p d e, (height (p*c) - height p) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro c hc
    obtain ⟨hc,hlt,k,_,hk⟩ := hb c hc
    exact (hk.rank_cost hr hp hg hc hlt).1
  have h2 : (∑ c ∈ earlierSet p d e, (height (p*c) - height p)) < height (p*e) - (height p + bonus l) := by
    have hh := h.actual
    rw [he,raised_prime hpr,hx] at hh
    apply lt_of_le_of_lt _ hh
    apply below_charged hp
    intro c hc
    obtain ⟨hc,hlt,k,hki,hk⟩ := hb c hc
    exact ⟨hc,hlt,k,by omega,hk.value,(hk.rank_cost hr hp hg hc hlt).2⟩
  refine ⟨d,by rw [← hd]; exact sub_32_mapsTo (show 1 ≤ i-1 by omega),hd2,?_,h1,h2,?_⟩
  · intro c hc
    obtain ⟨hc,hlt,k,_,hk⟩ := hb c hc
    obtain ⟨s,t,hs,ht,hne,hd⟩ := hk.factors
    have ht' := hk.time
    have hq := (joint_spec (by omega : 2 ≤ k-1)).2.1
    have hr' := (joint_spec (by omega : 2 ≤ k)).2.1
    exact ⟨⟨_,_,hs,ht,hne,hd⟩,_,_,hq,hr',hk.change,
      ((Nat.coprime_primes hq hr').mpr hk.change).mul_dvd_of_dvd_of_dvd hk.enter hk.leave,
      (hk.cost_size hr hg hc).1⟩
  have h3 := height_mono (hp.one_lt.trans (h.bounds hr).1) hy.le
  rw [he,height_power hp.one_lt (by decide),Nat.cast_ofNat] at h3
  linarith
#print axioms LiftGap.rank
