import Funds
open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def denom (i : ℕ) := X i / g i

theorem denom_div {i z L : ℕ} (hd : g i ∣ z) (hl : denom i ∣ L) :
    X i ∣ L*z := by
  obtain ⟨s,rfl⟩ := hd
  obtain ⟨t,rfl⟩ := hl
  refine ⟨t*s,?_⟩
  calc
    _ = (X i / g i * g i)*(t*s) := by unfold denom; ring
    _ = X i*(t*s) := by
      rw [Nat.div_mul_cancel (show g i ∣ X i from Nat.gcd_dvd_right _ _)]

theorem ratio_gap {p q u v L : ℕ} (hp : 0 < p) (hpq : p < q) (hu : u ≤ p)
    (hv : 0 < v) (hvu : v ≤ u) (hl : 0 < L) (hu' : p ∣ L*u) (hv' : q ∣ L*v) :
    q ≤ L*((q-p)+(u-v)) := by
  obtain ⟨z,hz⟩ := hu'
  obtain ⟨w,hw⟩ := hv'
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ Nat.mul_pos hl hv : 0 < q*w)
  have hwz : w < z := Nat.lt_of_mul_lt_mul_left (calc
    p*w < q*w := Nat.mul_lt_mul_of_pos_right hpq hw0
    _ = L*v := hw.symm
    _ ≤ L*u := Nat.mul_le_mul_left L hvu
    _ = p*z := hz)
  have hzl : z ≤ L := Nat.le_of_mul_le_mul_left (by
    rw [← hz, mul_comm p]; exact Nat.mul_le_mul_left _ hu) hp
  have he := Nat.mul_le_mul_right (q-p) hzl
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm z q, mul_comm z p] at he
  rw [Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  have hpz := Nat.mul_le_mul_right z hpq.le
  have hpl := Nat.mul_le_mul_left L hpq.le
  have hvu' := Nat.mul_le_mul_left L hvu
  have hq := Nat.mul_le_mul_left q (show w+1 ≤ z from hwz)
  rw [Nat.mul_add,mul_one] at hq
  omega


def ceiling (x m : ℕ) := (x+m-1)/m

theorem ceiling_le {x m d : ℕ} (hm : 0 < m) (h : x ≤ m*d) : ceiling x m ≤ d := by
  apply Nat.le_of_lt_succ
  rw [ceiling,Nat.div_lt_iff_lt_mul hm,Nat.succ_mul,mul_comm d]
  omega

def toll (b i j : ℕ) : ℕ :=
  ceiling (X j) (if i = b then denom j else Nat.lcm (denom i) (denom j))

def endH (b i : ℕ) := if i=b then 0 else H i + g i

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem denom_pos {i : ℕ} (lo : b < i) (hi : i < n) : 0 < denom i :=
  Nat.div_pos (Nat.le_of_dvd (by unfold X; omega : 0 < X i)
    (show g i ∣ X i from Nat.gcd_dvd_right _ _)) (h.pos_g lo hi)

theorem denom_gap {i j : ℕ} (lo : b < i) (ij : i < j) (hi : j < n) :
    X j ≤ Nat.lcm (denom i) (denom j) * (H j - (H i + g i)) := by
  have hu := h.advance lo (ij.trans hi)
  have hv := h.decrease (i := i+1) (by omega) ij hi.le
  have hxi := (h.size lo (ij.trans hi).le).1
  have hxj := (h.size (lo.trans ij) hi.le).1
  have hdiv : g i ∣ a (i+1) :=
    (Nat.dvd_add_iff_left (dvd_refl (g i))).mpr (hu.symm ▸ (Nat.gcd_dvd_left (a i) (X i) : g i ∣ a i))
  have hxx : X i < X j := by unfold X; omega
  rw [show H j - (H i + g i) = (X j-X i)+(a (i+1)-a j) by unfold H; omega]
  exact ratio_gap (by unfold X; omega) hxx (by omega) (Nat.pos_of_ne_zero (h.mid j (lo.trans ij) hi))
    (by omega) (Nat.lcm_pos (h.denom_pos lo (ij.trans hi)) (h.denom_pos (lo.trans ij) hi))
    (denom_div hdiv (Nat.dvd_lcm_left _ _))
    (denom_div (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_right _ _))


theorem toll_bound {i j : ℕ} (lo : b ≤ i) (ij : i < j) (hi : j < n) :
    toll b i j + endH b i ≤ H j := by
  have hj := lo.trans_lt ij
  have hpos := h.denom_pos hj hi
  rcases lo.eq_or_lt with he | he
  · subst i
    rw [toll,endH,if_pos rfl,if_pos rfl,Nat.add_zero]
    apply ceiling_le hpos
    have hd : g j ∣ H j := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (h.size hj hi.le).1) hd
    exact calc
      X j = denom j * g j := (Nat.div_mul_cancel (show g j ∣ X j from Nat.gcd_dvd_right _ _)).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hle
  · have hgap := h.denom_gap he ij hi
    have hle := ceiling_le (Nat.lcm_pos (h.denom_pos he (ij.trans hi)) hpos) hgap
    have hl := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by unfold X; omega : 0 < X j) hgap)
    rw [toll,endH,if_neg (by omega : i ≠ b),if_neg (by omega : i ≠ b)]
    omega

end Cycle

def selectAt (E : Finset ℕ) (i : ℕ) := i ∈ E ∧ 1 < g i

instance (E : Finset ℕ) (i : ℕ) : Decidable (selectAt E i) := by
  unfold selectAt
  infer_instance

def previousAt (E : Finset ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => b
  | t+1 => if b < t ∧ selectAt E t then t else previousAt E b t

def bills (E : Finset ℕ) (b t : ℕ) :=
  ∑ i ∈ Ico (b+1) t, if selectAt E i then toll b (previousAt E b i) i else 0

def fees (E : Finset ℕ) (b t : ℕ) :=
  ∑ i ∈ Ico (b+1) t, if selectAt E i then min (g i) (C i / g i) else 0

theorem previousAt_base (E : Finset ℕ) {b t : ℕ} (ht : t ≤ b+1) : previousAt E b t = b := by
  induction t with
  | zero => rfl
  | succ t ih => rw [previousAt, if_neg (by omega), ih (by omega)]

theorem previousAt_bound (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    b ≤ previousAt E b t ∧ previousAt E b t < t := by
  induction t, ht using Nat.le_induction with
  | base => rw [previousAt_base E le_rfl]; omega
  | succ t ht ih => rw [previousAt]; split <;> omega


theorem bills_succ (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    bills E b (t+1) = bills E b t + if selectAt E t then toll b (previousAt E b t) t else 0 := by
  unfold bills
  exact sum_Ico_succ_top ht _

theorem fees_succ (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    fees E b (t+1) = fees E b t + if selectAt E t then min (g t) (C t/g t) else 0 := by
  unfold fees
  exact sum_Ico_succ_top ht _

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem bills_bound (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    bills E b t+H t ≤ 10+11*(t-(b+1))+kept E b t+endH b (previousAt E b t) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have hh : H (b+1) = 10 := by rw [H,reset h.pos h.start]; unfold X; omega
    simp [hh,bills]; omega
  | succ t ht ih =>
    specialize ih (by omega)
    have hs := (h.hstep ht hi).1
    have hg := h.pos_g ht hi
    rw [bills_succ E ht,next_kept E ht,previousAt]
    by_cases he : selectAt E t
    · rw [if_pos he,if_pos (show b < t ∧ selectAt E t from ⟨ht,he⟩), show endH b t = H t + g t by rw [endH,if_neg (by omega)]]
      have hl := previousAt_bound E ht
      have := h.toll_bound hl.1 hl.2 hi
      omega
    · rw [if_neg he,if_neg (show ¬(b < t ∧ selectAt E t) from fun hx => he hx.2)]
      have hf : 1 < g t → t ∉ E := fun h1 h2 => he ⟨h2,h1⟩
      by_cases ha : 1 < g t
      · rw [if_pos (show 1 < g t ∧ t ∉ E from ⟨ha,hf ha⟩)]; omega
      · rw [if_neg (show ¬(1 < g t ∧ t ∉ E) from fun ht => ha ht.1)]; omega

theorem bills_total (E : Finset ℕ) : bills E b n ≤ 10+11*(n-(b+1))+kept E b n := by
  have hb := h.bills_bound E h.lt le_rfl
  have hp := (previousAt_bound E h.lt).2
  have he : endH b (previousAt E b n) ≤ H n := by
    rw [endH,show H n = X n by simp [H,h.stop]]
    have hx : X (previousAt E b n) ≤ X n := by unfold X; omega
    split
    · omega
    · have ht := (previousAt_bound E h.lt).1
      have hh := h.advance (i := previousAt E b n) (by omega) hp
      have := (h.size (i := previousAt E b n) (by omega) hp.le).1
      unfold H
      omega
  omega



theorem fee_divisor {t : ℕ} (ht : b < t) (hi : t < n) (hg : 1 < g t) :
    1 < min (g t) (C t/g t) ∧ min (g t) (C t/g t) ∣ C t ∧
    C t / g t ≤ 11 * denom t := by
  have hd : g t ∣ C t :=
    dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  have hp := h.pos_g ht hi
  have hlt := (h.size ht hi.le).1
  have ha := h.advance ht hi
  have hc : 1 < C t/g t := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    unfold C; omega
  refine ⟨by omega,?_,?_⟩
  · rcases le_total (g t) (C t / g t) with hf | hf
    · rw [min_eq_left hf]; exact hd
    · rw [min_eq_right hf]; exact Nat.div_dvd_of_dvd hd
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.div_mul_cancel hd,mul_assoc,denom,
      Nat.div_mul_cancel (show g t ∣ X t from Nat.gcd_dvd_right _ _)]
    unfold C; omega

theorem fees_bound (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∀ q, 1 < q → q ∣ C t →
      t-(b+1) + a t % q < kept E b t + fees E b t + q := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro q hq _
    simpa [fees,kept] using Nat.mod_lt (a (b+1)) (show 0 < q by omega)
  | succ t ht ih =>
    specialize ih (by omega)
    have hs := h.advance ht hi
    have hg := h.pos_g ht hi
    intro q hq hd
    rw [next_kept E ht,fees_succ E ht]
    by_cases hj : 1 < g t
    · obtain ⟨h1,h2,_⟩ := h.fee_divisor ht hi hj
      specialize ih _ h1 h2
      have := Nat.mod_lt (a (t+1)) (show 0 < q by omega)
      by_cases he : t ∈ E
      · rw [if_pos (show selectAt E t from ⟨he,hj⟩)]; omega
      · rw [if_pos (show 1 < g t ∧ t ∉ E from ⟨hj,he⟩)]; omega
    · have hu : g t=1 := by omega
      have eq : C (t+1) = C t := by unfold C X; omega
      rw [eq] at hd
      specialize ih q hq hd
      have hnd : ¬ q ∣ a t := by
        intro hqv
        have hX := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hqv 10)).mpr hd
        have hh : q ∣ g t := Nat.dvd_gcd hqv hX
        rw [hu] at hh
        have := Nat.eq_one_of_dvd_one hh
        omega
      rw [hu] at hs
      have hmod := dec_mod (u := a (t+1)) hq (hs.symm ▸ hnd)
      rw [hs] at hmod
      omega


theorem fees_total (E : Finset ℕ) (hc : ¬ (X n).Prime) :
    n-(b+1) < kept E b n + fees E b n + B b := by
  have hn : X n ≠ 1 := by unfold X; omega
  have hmin := (Nat.minFac_prime hn).one_lt
  have ht : C n = X n := by simp [C,h.stop]
  have hcap := h.candidate_cap h.lt le_rfl
  rw [ht] at hcap
  have hsq : (X n).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self hn hc)).trans (Nat.sqrt_le_sqrt hcap)
  have hh := h.fees_bound E h.lt le_rfl _ hmin (by rw [ht]; exact Nat.minFac_dvd _)
  omega

theorem gap_necessary (E : Finset ℕ) (hc : ¬ (X n).Prime) :
    bills E b n < 11*B b + 12*kept E b n + 11*fees E b n := by
  have := h.bills_total E
  have := h.fees_total E hc
  omega

end Cycle

theorem of_gap_bills
    (h : ∀ b n, N₁ ≤ b → Cycle b n → (X b).Prime →
      ∃ E : Finset ℕ, 11*B b + 12*kept E b n + 11*fees E b n ≤ bills E b n ∨
        2^E.card*(10+22*B b+12*kept E b n) < X b) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,m,hl,hh,hp,hbad,_⟩ := obstruction ⟨n,hn,hz,hc⟩
  obtain ⟨E,hE|hE⟩ := h b m hl hh hp
  · exact (not_le_of_gt (hh.gap_necessary E hbad)) hE
  · exact (not_le_of_gt hE) (hh.kept_necessary hbad E)
end ZeroSpacing

#print axioms ZeroSpacing.of_gap_bills
