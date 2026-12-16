import Cost
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def LowPrime (i : ℕ) : Prop := (a i).Prime ∧ a (i+1) < a i^2

open scoped Classical in
noncomputable def origin (i : ℕ) : ℕ :=
  if LowPrime i then joint (i-2) else (a i).minFac

open scoped Classical in
noncomputable def arrival (i : ℕ) : ℕ :=
  if LowPrime i then a (i-1) else a (i+1)

def Spike (l p i : ℕ) : Prop :=
  4 ≤ i ∧ 0 < gain i ∧ LowPrime i ∧ ¬Paid i ∧ CheapStep l (a i) ∧
  Shared p (i-2) ∧ p < a i ∧ p^2 < a (i-1) ∧ a (i-1) ≤ p^l

lemma origin_prime (hi : 4 ≤ i) (hg : 0 < gain i) (hp : LowPrime i) :
    Shared (origin i) (i-2) ∧ origin i < a i ∧ origin i ^ 2 < arrival i ∧
    origin i ∣ a (i-1) := by
  classical
  unfold origin arrival
  rw [if_pos hp,if_pos hp]
  let p := joint (i-2)
  have hs : Shared p (i-2) := joint_spec (by omega)
  obtain ⟨d,c,hd,hdc,hcq,ha,_⟩ := split_prime_gain (by omega) hg hp.1 hp.2
  have he : i-2+1 = i-1 := by omega
  have hd' := hs.2.2.2
  rw [he] at hd'
  have hlt : a i < a (i-1) := by rw [ha]; exact lt_mul_of_one_lt_right hp.1.pos hd
  have hne : p ≠ a i := by
    intro hh
    have hb := later_ge hs.1 (by omega : i-2+1 ≤ i) hs.2.1 hs.2.2.1 (dvd_of_eq hh)
    rw [he] at hb
    exact hlt.not_ge hb
  have hpd := (hs.2.1.dvd_mul.mp (ha ▸ hd' : p ∣ a i*d)).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hs.2.1 hp.1).mp h))
  have hle := Nat.le_of_dvd (by omega : 0 < d) hpd
  have hpi := hle.trans_lt (hdc.trans hcq)
  refine ⟨hs,hpi,?_,hd'⟩
  rw [ha,pow_two]
  exact (Nat.mul_lt_mul_of_pos_right hpi hs.2.1.pos).trans_le (Nat.mul_le_mul_left _ hle)

lemma origin_other (hi : 4 ≤ i) (hg : 0 < gain i) (hp : ¬LowPrime i) :
    (origin i).Prime ∧ origin i ∣ a i ∧ origin i ^ 2 ≤ arrival i ∧
      gain i = height (a (i+1)) - height (a i) := by
  classical
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  unfold origin arrival
  rw [if_neg hp,if_neg hp]
  exact ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,gain_other (by omega) hg hp⟩

lemma origin_range (hr : Regime l B) (hi : 4 ≤ i) (hg : 0 < gain i)
    (hb : B ≤ origin i) (hiN : i < N) :
    Reaches N (origin i) (arrival i) ∧ origin i^2 ≤ arrival i ∧ arrival i ≤ origin i^l := by
  classical
  have hc := (hr.2.2.1 _ hb).2
  by_cases hp : LowPrime i
  · obtain ⟨hs,_,hh,_⟩ := origin_prime hi hg hp
    have he : a (i-2+1) = arrival i := by
      unfold arrival; rw [if_pos hp,show i-2+1 = i-1 by omega]
    exact ⟨⟨hs.2.1,i-2,by omega,hs.1,hs.2.2.1,he⟩,hh.le,
      he.ge.trans (hc _ hs.1 _ hs.2.1 hs.2.2.1 le_rfl)⟩
  obtain ⟨hp',hd,h1,_⟩ := origin_other hi hg hp
  have he : a (i+1) = arrival i := by unfold arrival; rw [if_neg hp]
  exact ⟨⟨hp',i,hiN,by omega,hd,he⟩,h1,
    he.ge.trans (hc _ (by omega) _ hp' hd le_rfl)⟩


lemma spike_of_unpaid (hr : Regime l B) (hi : 4 ≤ i) (hg : 0 < gain i)
    (hb : B^(depth l K) < origin i) (hp : LowPrime i) (hn : ¬Paid i) :
    Spike l (origin i) i := by
  classical
  obtain ⟨hl,hB,hc,_⟩ := hr
  have hbb := (Nat.le_self_pow (by have := depth_large (K := K) hl; omega :
    depth l K ≠ 0) _).trans hb.le
  obtain ⟨hs,hlt,hy,_⟩ := origin_prime hi hg hp
  have he : arrival i = a (i-1) := by unfold arrival; rw [if_pos hp]
  have hm := (hc _ hbb).2 _ hs.1 _ hs.2.1 hs.2.2.1 le_rfl
  rw [show i-2+1 = i-1 by omega] at hm
  refine ⟨hi,hg,hp,hn,?_,hs,hlt,hy.trans_eq he,hm⟩
  by_contra hno
  exact hn (paid_prime_gain hl hB hc (by omega) hg hp.1 hp.2
    ((Nat.pow_le_pow_right (by omega : 0 < B) (depth_base hl)).trans_lt (hb.trans hlt)) hno)

def SquareAccess (l p : ℕ) : Prop :=
  p.Prime ∧ ∃ i ≥ 2, p ∣ a i ∧ p^2 ≤ a (i+1) ∧ a (i+1) ≤ p^l

def Loaded (l K p : ℕ) : Prop :=
  ∃ S : Finset ℕ, ∃ j ∈ S, (∀ i ∈ S, Spike l p i ∧ a (i-1) ≤ a (j-1)) ∧
    K * Real.log l * ((dirty (depth l K) p (a (j-1))).card : ℝ) < ∑ i ∈ S, gain i

lemma spike_bound (hl : 2 ≤ l) (S : Finset ℕ) (h : ∀ i ∈ S, Spike l p i ∧ a (i-1) ≤ Y)
    (hn : ¬Loaded l K p) :
    ∑ i ∈ S, gain i ≤ K * Real.log l * ((dirty (depth l K) p Y).card : ℝ) := by
  classical
  have hlog := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l)
  rcases S.eq_empty_or_nonempty with h0|hne
  · rw [h0,Finset.sum_empty]; positivity
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun i => a (i-1)) hne
  have hle : ∑ i ∈ S, gain i ≤ K * Real.log l *
      ((dirty (depth l K) p (a (j-1))).card : ℝ) :=
    le_of_not_gt (fun ht => hn ⟨S,j,hj,fun i hi => ⟨(h i hi).1,hmax i hi⟩,ht⟩)
  exact hle.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card (dirty_mono (h j hj).2))) (by positivity))


def Billable (i : ℕ) : Prop := 4 ≤ i ∧ 0 < gain i ∧ (LowPrime i → ¬Paid i)

lemma source_bound (hr : Regime l B) (hbp : B^(depth l K) < p)
    (hp : p.Prime) (hY : p^2 ≤ Y) (hyl : Y ≤ p^l)
    (ht : Stain (depth l K) p) (hn : ¬Loaded l K p)
    (S : Finset ℕ) (h : ∀ i ∈ S, Billable i ∧ origin i = p ∧ arrival i ≤ Y) :
    ∑ i ∈ S, gain i ≤ allowance l K (dirty (depth l K) p Y).card := by
  classical
  have hl := hr.1
  have h1 := spike_bound hl (S.filter LowPrime) (Y := Y) (by
    intro i hi
    obtain ⟨hi,hlow⟩ := Finset.mem_filter.mp hi
    obtain ⟨⟨hi4,hg,hpaid⟩,he,hb⟩ := h i hi
    unfold arrival at hb
    rw [if_pos hlow] at hb
    rw [← he] at hbp ⊢
    exact ⟨spike_of_unpaid hr hi4 hg hbp hlow (hpaid hlow),hb⟩) hn
  have h2 := total_on_prime (S.filter fun i => ¬LowPrime i) hp
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hY) (by
      intro i hi
      obtain ⟨hi,hlow⟩ := Finset.mem_filter.mp hi
      obtain ⟨⟨hi4,hg,_⟩,he,hb⟩ := h i hi
      obtain ⟨_,hd,_,heq⟩ := origin_other hi4 hg hlow
      unfold arrival at hb
      rw [if_neg hlow] at hb
      exact ⟨by omega,he ▸ hd,hb,heq⟩)
  have h3 := height_mono (hp.one_lt.trans_le
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hY)) hyl
  rw [height_power hp.one_lt (by omega)] at h3
  have h4 : (1:ℝ) ≤ (dirty (depth l K) p Y).card := by exact_mod_cast dirty_pos ht hY
  have h5 := mul_le_mul_of_nonneg_left h4
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l))
  rw [← Finset.sum_filter_add_sum_filter_not S LowPrime gain]
  unfold allowance
  linarith

#print axioms source_bound

