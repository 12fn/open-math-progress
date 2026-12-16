import OMAReductions.R_oeis_a198245_R1

namespace QuarterEuler
open Finset OMA.S_oeis_a198245

def term (p n j : ℕ) : ZMod p :=
  if j.Coprime n then ((j : ZMod p)⁻¹) ^ 2 else 0

def pref (p n t : ℕ) : ZMod p :=
  ∑ j ∈ range t, term p n (j + 1)

def total (n : ℕ) : ZMod n :=
  ∑ j ∈ (Icc 1 (n / 4)).filter (fun j => j.Coprime n), ((j : ZMod n)⁻¹) ^ 2

theorem project_eq {n p : ℕ} (hd : p ∣ n) :
    pref p n (n/4) = ZMod.castHom hd (ZMod p) (total n) := by
  let f := ZMod.castHom hd (ZMod p)
  have he : Icc 1 (n / 4) = Ico 1 (n / 4 + 1) := by ext; simp
  rw [total, map_sum, sum_filter, he, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine sum_congr rfl ?_
  intro i _
  rw [Nat.add_comm 1, term]
  split_ifs with hc
  · rw [map_pow]
    congr 1
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
    have hv := hu.map f
    have hw := congrArg f (ZMod.mul_inv_of_unit _ hu)
    rw [map_mul, map_one, map_natCast] at hw
    rw [map_natCast] at hv
    exact left_inv_eq_right_inv (ZMod.inv_mul_of_unit _ hv) hw
  · rfl

theorem project {n p : ℕ} (hd : p ∣ n)
    (hz : (∑ j ∈ (Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0) : pref p n (n / 4) = 0 := by
  rw [project_eq hd, total, hz, map_zero]

theorem term_period {n p : ℕ} (hd : p ∣ n) (i : ℕ) :
    term p n (i + n) = term p n i := by
  simp [term, Nat.coprime_add_self_left, (ZMod.natCast_eq_zero_iff _ _).mpr hd]

theorem term_refl {n p : ℕ} [Fact p.Prime] (hd : p ∣ n) {i j : ℕ} (he : i + j = n) :
    term p n i = term p n j := by
  have hs : (i : ZMod p) + j = 0 := by
    rw [← Nat.cast_add, he, ZMod.natCast_eq_zero_iff]; exact hd
  have hc : i.Coprime n ↔ j.Coprime n := by
    subst n
    simp [Nat.coprime_comm]
  simp [term, hc, eq_neg_of_add_eq_zero_left hs]

theorem pref_period {n p : ℕ} (hd : p ∣ n) (hz : pref p n n = 0) (k t : ℕ) :
    pref p n (n * k + t) = pref p n t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show n*k+n+t = n+(n*k+t) by omega]
    unfold pref at *
    rw [sum_range_add, hz, zero_add, ← ih]
    exact sum_congr rfl fun i _ => by
      rw [show n + i + 1 = (i+1)+n by omega, term_period hd]

theorem mult_sum {n p q : ℕ} [Fact p.Prime] (hq : 0 < q) (hc : q.Coprime n)
    (t : ℕ) :
    (∑ i ∈ (range t).filter (fun i => q ∣ i+1), term p n (i+1)) =
      (q : ZMod p)⁻¹ ^ 2 * pref p n (t/q) := by
  unfold pref
  rw [mul_sum]
  symm
  refine sum_bij' (fun i _ => q*(i+1)-1) (fun j _ => (j+1)/q-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Nat.le_div_iff_mul_le hq).mp (show i+1 ≤ t/q from mem_range.mp hi)
    rw [Nat.mul_comm] at h
    have hh : 0 < q * (i+1) := by positivity
    simp only [mem_filter, mem_range, Nat.sub_add_cancel hh]
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro j hj
    obtain ⟨h,hd⟩ := mem_filter.mp hj
    have hl : q ≤ j+1 := Nat.le_of_dvd (by omega) hd
    have ha := (Nat.le_div_iff_mul_le hq).mpr (show 1*q ≤ j+1 by omega)
    have hb := Nat.div_le_div_right (c := q) (show j+1 ≤ t from mem_range.mp h)
    exact mem_range.mpr (by omega)
  · intro i _
    rw [Nat.sub_add_cancel (by exact Nat.mul_pos hq (Nat.succ_pos i)),
      Nat.mul_div_cancel_left _ hq, Nat.add_sub_cancel]
  · intro j hj
    have hd := (mem_filter.mp hj).2
    have hl := Nat.le_of_dvd (by omega : 0 < j+1) hd
    have ha := (Nat.le_div_iff_mul_le hq).mpr (show 1*q ≤ j+1 by omega)
    rw [Nat.sub_add_cancel ha, Nat.mul_div_cancel' hd, Nat.add_sub_cancel]
  · intro i _
    rw [Nat.sub_add_cancel (by exact Nat.mul_pos hq (Nat.succ_pos i))]
    have hc2 : (q * (i + 1)).Coprime n ↔ (i + 1).Coprime n := Nat.coprime_mul_iff_left.trans (and_iff_right hc)
    simp only [term, hc2]
    simp [mul_pow, mul_ite, mul_comm]

theorem pref_split {n p : ℕ} [Fact p.Prime] (hd : p ∣ n) {a b : ℕ}
    (h : a+b+1=n) : pref p n (n-1) = pref p n a + pref p n b := by
  unfold pref
  rw [show n-1=a+b by omega, sum_range_add]
  congr 1
  rw [← sum_range_reflect (fun j => term p n (j+1)) b]
  refine sum_congr rfl fun i hi => term_refl hd ?_
  have := mem_range.mp hi
  omega

theorem small_units {p : ℕ} (hp : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  constructor
  · change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  · change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega

theorem halves {n p : ℕ} [Fact p.Prime] (hd : p ∣ n) (ho : Odd n) (hp : 5 ≤ p) :
    pref p n (n/2) = 0 ∧ pref p n (n-1) = 0 ∧ pref p n n = 0 := by
  have hn := Nat.odd_iff.mp ho
  have h := pref_split hd (a := n/2) (b := n/2) (by omega)
  have e := mult_sum (p := p) (by decide : 0 < 2) (Nat.coprime_two_left.mpr ho) (n-1)
  rw [show (n-1)/2 = n/2 by omega, Nat.cast_ofNat] at e
  have r : (∑ i ∈ (range (n-1)).filter (fun i => ¬ 2 ∣ i+1), term p n (i+1)) =
      ∑ i ∈ (range (n-1)).filter (fun i => 2 ∣ i+1), term p n (i+1) := by
    refine sum_bij' (fun i _ => n-2-i) (fun i _ => n-2-i) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [mem_filter, mem_range] at *
    all_goals try omega
    exact term_refl hd (by omega)
  have w := sum_filter_add_sum_filter_not (range (n-1)) (fun i => 2 ∣ i+1)
    (fun i => term p n (i+1))
  rw [r, e, ← pref, h] at w
  obtain ⟨h2,h3⟩ := small_units hp
  have hz : pref p n (n/2) = 0 := by
    field_simp at w
    apply mul_eq_zero.mp (show (2 : ZMod p) * 3 * pref p n (n/2) = 0 by linear_combination -w)
      |>.resolve_left (mul_ne_zero h2 h3)
  rw [hz, zero_add] at h
  refine ⟨hz, h, ?_⟩
  calc
    _ = pref p n (n-1) + term p n n := by
      unfold pref
      have hh := sum_range_succ (fun i => term p n (i+1)) (n-1)
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hh
      exact hh
    _ = 0 := by simp [h, term, (ZMod.natCast_eq_zero_iff _ _).mpr hd]

theorem blocks {n m p : ℕ} (hd : p ∣ n) (hz : pref p n n = 0) (ho : Odd m) :
    pref p n (n*m/4) =
      if m%4 = 1 then pref p n (n/4) else pref p n (n*3/4) := by
  have hm := Nat.odd_iff.mp ho
  have h := congrArg (n * ·) (Nat.mod_add_div m 4)
  rw [Nat.mul_add, show n * (4 * (m / 4)) = 4 * (n * (m/4)) by ring] at h
  rw [← h, Nat.add_mul_div_left _ _ (by decide : 0 < 4), add_comm, pref_period hd hz]
  split_ifs with he
  · rw [he, mul_one]
  · rw [show m%4=3 by omega]

theorem scale {n q p : ℕ} [Fact p.Prime] (hd : p ∣ n) (hp : 5 ≤ p)
    (ho : Odd n) (hq : Odd q) :
    pref p n (n*q/4) =
      (if q%4=1 then (1 : ZMod p) else -1) * pref p n (n/4) := by
  have hn := Nat.odd_iff.mp ho
  obtain ⟨_,hh,hz⟩ := halves hd ho hp
  rw [blocks hd hz hq]
  split_ifs
  · simp
  · rw [pref_split hd (a := n*3/4) (b := n/4) (by omega)] at hh
    rw [neg_one_mul]
    exact eq_neg_of_add_eq_zero_left hh

theorem peel {n q p : ℕ} [Fact p.Prime] (hq : q.Prime)
    (t : ℕ) (hc : q.Coprime n) :
    pref p n t = (q : ZMod p)⁻¹ ^ 2 * pref p n (t/q) + pref p (n*q) t := by
  rw [← mult_sum hq.pos hc]
  unfold pref
  rw [← sum_filter_add_sum_filter_not (range t) (fun i => q ∣ i+1)]
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have hh : (i+1).Coprime q ↔ ¬q ∣ i+1 := Nat.coprime_comm.trans hq.coprime_iff_not_dvd
  by_cases he : q ∣ i+1 <;> simp [term, Nat.coprime_mul_iff_right, hh, he]

theorem peel_repeat {n q p : ℕ} (hd : q ∣ n) (t : ℕ) :
    pref p (n*q) t = pref p n t := by
  refine sum_congr rfl fun i _ => ?_
  have h : (i+1).Coprime (n*q) ↔ (i+1).Coprime n :=
    Nat.coprime_mul_iff_right.trans (and_iff_left_of_imp fun h => h.of_dvd_right hd)
  simp [term, h]

def edge (p q : ℕ) : Prop :=
  (q : ZMod p)^2 = if q%4=1 then 1 else -1

theorem local_step {n q p : ℕ} [Fact p.Prime] (hd : p ∣ n) (hp : 5 ≤ p)
    (ho : Odd n) (hq : q.Prime) (hoq : Odd q)
    (hz : pref p (n*q) (n*q/4) = 0) : pref p n (n/4) = 0 ∨ edge p q := by
  have hs := scale hd hp ho hoq
  by_cases h : q ∣ n
  · rw [peel_repeat h, hs] at hz
    left
    split_ifs at hz <;> simpa using hz
  have hc := hq.coprime_iff_not_dvd.mpr h
  have hne : (q : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime _ _).mpr (hc.of_dvd_right hd)).ne_zero
  have he := peel (p := p) hq (n*q/4) hc
  rw [hz, add_zero, hs, Nat.div_div_eq_div_mul, Nat.mul_comm 4,
    ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hq.pos] at he
  by_cases ht : pref p n (n/4) = 0
  · exact .inl ht
  have hw := mul_right_cancel₀ ht he
  right
  unfold edge
  split_ifs at hw ⊢ <;> field_simp at hw
  · exact hw
  · linear_combination -hw

theorem reduce_prime {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (m : ℕ)
    (ho : Odd (p*m)) (hz : pref p (p*m) (p*m/4) = 0) :
    pref p p (p/4) = 0 ∨ ∃ q : ℕ, q.Prime ∧ q ∣ p*m ∧ edge p q := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = 1
    · left; simpa [he] using hz
    obtain ⟨q,hq,k,rfl⟩ := Nat.exists_prime_and_dvd he
    rw [Nat.mul_comm q, ← Nat.mul_assoc] at ho hz ⊢
    obtain ⟨ho,hoq⟩ := Nat.odd_mul.mp ho
    have hk := (Nat.odd_mul.mp ho).2.pos
    rcases local_step (dvd_mul_right p k) hp ho hq hoq hz with h|h
    · have ht : k < q*k := by nlinarith [hq.two_le]
      rcases ih k ht ho h with h|⟨r,hr,hd,he⟩
      · exact .inl h
      · exact .inr ⟨r,hr,dvd_mul_of_dvd_left hd _,he⟩
    · exact .inr ⟨q,hq,dvd_mul_left _ _,h⟩

theorem table_len (k : ℕ) : (eulerTable k).length = k+1 := by
  induction k <;> simp_all [eulerTable]

theorem table_entry {k i : ℕ} (hi : i ≤ k) : (eulerTable k).getD i 0 = eulerE i := by
  induction k, hi using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [eulerTable, List.getD_append _ _ _ _ (by rw [table_len]; omega), ih]

theorem euler_rec (k : ℕ) : eulerE (k+1) =
    -(∑ i ∈ range (k+1), (Nat.choose (2*(k+1)) (2*i) : ℤ) * eulerE i) := by
  rw [eulerE, eulerTable, List.getD_append_right _ _ _ _ (by rw [table_len]),
    table_len, Nat.sub_self]
  change -(∑ i ∈ range (k+1), (Nat.choose (2*(k+1)) (2*i) : ℤ) *
    (eulerTable k).getD i 0) = _
  congr 1
  exact sum_congr rfl fun i hi => by rw [table_entry (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem even_part {R : Type} [CommRing R] (f : ℕ → R) (k : ℕ)
    (h : ∀ j, j < k → f (2*j+1) = 0) :
    ∑ i ∈ range (2*k+1), f i = ∑ j ∈ range (k+1), f (2*j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show 2*k+2+1=2*k+1+1+1 by omega, sum_range_succ,
      sum_range_succ, h k (by omega), add_zero, ih (by intros; apply h; omega),
      sum_range_succ _ (k+1), Nat.mul_succ, show 2*k+1+1=2*k+2 by omega]

theorem binom_even {R : Type} [CommRing R] (x : R) (k : ℕ) :
    (x + 1)^(2*k) + (x - 1)^(2*k) =
      2 * ∑ i ∈ range (k+1), (Nat.choose (2*k) (2*i) : R) * x^(2*i) := by
  have he : (x - 1)^(2*k) = (-x+1)^(2*k) := by
    rw [show -x+1 = -(x-1) by ring, Even.neg_pow (even_two_mul k)]
  rw [he, add_pow, add_pow, ← sum_add_distrib, even_part _ k, mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [Even.neg_pow (even_two_mul i)]
    ring
  · intro j _
    rw [Odd.neg_pow (show Odd (2*j+1) from ⟨j,rfl⟩)]
    ring

def moment (p k : ℕ) : ZMod p :=
  ∑ j ∈ range p, (-1 : ZMod p)^j * (2*j+1 : ZMod p)^(2*k)

theorem moment_zero {p : ℕ} (ho : Odd p) : moment p 0 = 1 := by
  have h (t : ℕ) : (∑ j ∈ range (2*t+1), (-1 : ZMod p)^j) = 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, show 2*t+2+1=2*t+1+1+1 by omega,
        sum_range_succ, sum_range_succ, ih, pow_succ _ (2*t+1)]
      ring
  obtain ⟨t,ht⟩ := ho
  unfold moment
  simp only [mul_zero, pow_zero, mul_one]
  exact ht ▸ h t

theorem moment_rel {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ range (k+1), (Nat.choose (2*k) (2*i) : ZMod p) * moment p i) = 0 := by
  apply mul_left_cancel₀ (small_units hp).1
  rw [mul_zero]
  unfold moment
  simp only [mul_sum]
  rw [sum_comm]
  let g (j : ℕ) := (-1 : ZMod p)^j * (2*j : ZMod p)^(2*k)
  trans ∑ j ∈ range p, (g j - g (j+1))
  · refine sum_congr rfl fun j _ => ?_
    trans (-1 : ZMod p)^j *
      (((2*j+1 : ZMod p) + 1)^(2*k) + ((2*j+1 : ZMod p) - 1)^(2*k))
    · rw [binom_even, mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    · unfold g
      rw [pow_succ, Nat.cast_succ, add_sub_cancel_right,
        show (2*j+1 : ZMod p)+1 = 2*(j+1) by ring]
      ring
  · rw [sum_range_sub']
    simp [g, zero_pow (show 2*k ≠ 0 by omega)]

theorem moment_euler {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ho : Odd p) (k : ℕ) :
    moment p k = (eulerE k : ZMod p) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [moment_zero ho, show eulerE 0 = 1 by rfl, Int.cast_one]
    | succ k =>
      have h := moment_rel hp (k+1) (by omega)
      rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h
      rw [eq_neg_of_add_eq_zero_right h, euler_rec]
      push_cast
      congr 1
      exact sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]

theorem alt_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ho : Odd p)
    (hz : pref p p (p/4) = 0) :
    (∑ i ∈ range (p/2), (-1 : ZMod p)^(i+1) * term p p (i+1)) = 0 := by
  have hh := (halves (dvd_refl p) ho hp).1
  have he := mult_sum (p := p) (by decide : 0 < 2) (Nat.coprime_two_left.mpr ho) (p/2)
  rw [Nat.div_div_eq_div_mul, show 2*2=4 by decide, hz, mul_zero] at he
  trans 2 * (∑ i ∈ (range (p/2)).filter (fun i => 2 ∣ i+1), term p p (i+1)) -
      pref p p (p/2)
  · rw [sum_filter, mul_sum, pref, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [Even.neg_one_pow (even_iff_two_dvd.mpr h)]
      ring
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega : (i+1)%2 = 1))]
      ring
  · rw [he, hh]; ring

theorem power_term {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ho : Odd p)
    {i : ℕ} (hi : i < p/2) :
    ((2 : ZMod p) * (i+1))^(2*((p-3)/2)) =
      (2 : ZMod p)⁻¹ ^ 2 * term p p (i+1) := by
  have hn := Nat.odd_iff.mp ho
  have hnd : ¬p ∣ i+1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos i) h
    omega
  have hc := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnd
  have hu : (i : ZMod p) + 1 ≠ 0 := by
    rw [← Nat.cast_succ, Ne, ZMod.natCast_eq_zero_iff]
    exact hnd
  have hw := mul_ne_zero (small_units hp).1 hu
  rw [term, if_pos hc.symm, Nat.cast_succ, ← mul_pow, ← mul_inv]
  apply mul_right_cancel₀ (pow_ne_zero 2 hw)
  rw [← pow_add, ← mul_pow, inv_mul_cancel₀ hw, one_pow,
    show 2*((p-3)/2)+2 = p-1 by omega, ZMod.pow_card_sub_one_eq_one hw]

theorem sum_halves {R : Type} [CommRing R] (f : ℕ → R) {p : ℕ} (ho : Odd p)
    (hc : f (p/2) = 0) (hr : ∀ i, i < p/2 → f (p/2-1-i) = f (p/2+(i+1))) :
    ∑ j ∈ range p, f j = 2 * ∑ i ∈ range (p/2), f (p/2+(i+1)) := by
  have hn := Nat.odd_iff.mp ho
  conv_lhs => arg 1; rw [show p = p/2+(p/2+1) by omega]
  rw [sum_range_add, sum_range_succ' _ (p/2), add_zero, hc, add_zero,
    ← sum_range_reflect f, two_mul]
  exact congrArg (· + _) (sum_congr rfl fun i hi => hr i (mem_range.mp hi))

theorem lehmer_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ho : Odd p)
    (hz : pref p p (p/4) = 0) : (p : ℤ) ∣ eulerE ((p-3)/2) := by
  have hn := Nat.odd_iff.mp ho
  have hm : (2 : ZMod p) * ↑(p/2) + 1 = 0 := by
    exact_mod_cast (show ((2*(p/2)+1 : ℕ) : ZMod p) = 0 by
      rw [show 2*(p/2)+1 = p by omega, ZMod.natCast_self])
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← moment_euler hp ho, moment]
  rw [sum_halves _ ho]
  · apply mul_eq_zero_of_right
    trans ((-1 : ZMod p)^(p/2) * (2 : ZMod p)⁻¹^2) *
      ∑ i ∈ range (p/2), (-1 : ZMod p)^(i+1) * term p p (i+1)
    · rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [pow_add, Nat.cast_add, Nat.cast_succ,
        show (2 : ZMod p)*(↑(p/2)+(i+1))+1 = 2*(i+1) by linear_combination hm,
        power_term hp ho (mem_range.mp hi)]
      ring
    · rw [alt_zero hp ho hz, mul_zero]
  · rw [hm, zero_pow (by omega : 2*((p-3)/2) ≠ 0), mul_zero]
  · intro i hi
    have hr : (2 : ZMod p) * ↑(p/2-1-i) + 1 = -(2 * ↑(p/2+(i+1)) + 1) := by
      have he : ((p/2-1-i : ℕ) : ZMod p) + ↑(p/2+(i+1)) + 1 = 0 := by
        rw [← Nat.cast_add, ← Nat.cast_succ, show (p/2-1-i+(p/2+(i+1))).succ=p by omega,
          ZMod.natCast_self]
      linear_combination 2*he
    rw [hr, Even.neg_pow (even_two_mul _),
      show p/2+(i+1)=p/2-1-i+2*(i+1) by omega, pow_add,
      Even.neg_one_pow (even_two_mul _), mul_one]

def vanishes (n : ℕ) : Prop :=
  (∑ j ∈ (Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0

theorem exclude {n d p : ℕ} (ho : Odd n) (hz : vanishes n)
    (hd : d ∣ n) (hs : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ d)
    (hp : p ∣ d) (hper : pref p d d = 0)
    (h₁ : pref p d (d/4) ≠ 0) (h₃ : pref p d (d*3/4) ≠ 0) : False := by
  have hc (i : ℕ) : i.Coprime n ↔ i.Coprime d := by
    refine ⟨fun h => h.of_dvd_right hd, fun h => Nat.coprime_of_dvd ?_⟩
    intro q hq hi hn
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hi,hs q hq hn⟩ h
  have ht : pref p d (n/4) = 0 := by
    refine Eq.trans (sum_congr rfl ?_) (project (hp.trans hd) hz)
    intro i _
    simp only [term, hc]
  obtain ⟨m,rfl⟩ := hd
  rw [blocks hp hper (Nat.odd_mul.mp ho).2] at ht
  split_ifs at ht <;> contradiction

theorem extra {n d : ℕ} (hd : d ∣ n) (hl : d < n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ d*q ∣ n := by
  obtain ⟨m,rfl⟩ := hd
  have hm : m ≠ 1 := by rintro rfl; simp at hl
  obtain ⟨q,hq,h⟩ := Nat.exists_prime_and_dvd hm
  exact ⟨q,hq,dvd_mul_of_dvd_right h _,mul_dvd_mul_left _ h⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem small_case {n : ℕ} (hl : 45 < n) (ho : Odd n) (hz : vanishes n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q = 3 ∨ q = 5) : False := by
  by_cases h3 : 3 ∣ n
  · by_cases h5 : 5 ∣ n
    · have hd : 15 ∣ n := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3 h5
      have hb : 75 ∣ n ∨ 135 ∣ n := by
        obtain ⟨q,hq,hqn,h⟩ := extra hd (by omega)
        rcases hs q hq hqn with rfl|rfl
        · obtain ⟨r,hr,hrn,ht⟩ := extra h (by omega)
          rcases hs r hr hrn with rfl|rfl <;> omega
        · exact .inl h
      rcases hb with h|h
      · apply exclude (p := 25) ho hz h
        · intro q hq hdq
          rcases hs q hq hdq with rfl|rfl <;> decide
        all_goals decide +kernel
      · apply exclude (p := 9) ho hz h
        · intro q hq hdq
          rcases hs q hq hdq with rfl|rfl <;> decide
        all_goals decide +kernel
    · obtain ⟨q,hq,hqn,h⟩ := extra h3 (by omega)
      have : q = 3 := (hs q hq hqn).resolve_right (by rintro rfl; contradiction)
      subst q
      apply exclude (p := 3) ho hz h
      · intro r hr hd
        rcases hs r hr hd with rfl|rfl
        · decide
        · contradiction
      all_goals decide +kernel
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have : p = 5 := (hs p hp hd).resolve_left (by rintro rfl; contradiction)
    subst p
    have h := project hd hz
    obtain ⟨m,rfl⟩ := hd
    have hbase : pref 5 5 (5/4) ≠ 0 := by decide +kernel
    have : Fact (Nat.Prime 5) := ⟨hp⟩
    rcases reduce_prime (p := 5) (by decide) m ho h with ht|⟨q,hq,hqn,he⟩
    · exact hbase ht
    · rcases hs q hq hqn with rfl|rfl
      · contradiction
      · exact (by unfold edge; decide +kernel : ¬edge 5 5) he

theorem odd_small {p : ℕ} (hp : p.Prime) (ho : Odd p) (hl : p < 7) :
    p = 3 ∨ p = 5 := by
  have := Nat.odd_iff.mp ho
  have := hp.two_le
  omega

theorem edge_large {p q : ℕ} (hp : p.Prime) (hl : 7 ≤ p) (hq : q.Prime)
    (ho : Odd q) (he : edge p q) : 7 ≤ q := by
  by_contra! h
  unfold edge at he
  rcases odd_small hq ho h with rfl|rfl
  · have hd : p ∣ 10 := by
      rw [← ZMod.natCast_eq_zero_iff]
      norm_num at he ⊢
      linear_combination he
    have := Nat.le_of_dvd (by decide : 0 < 10) hd
    interval_cases p <;> contradiction
  · have hd : p ∣ 24 := by
      rw [← ZMod.natCast_eq_zero_iff]
      norm_num at he ⊢
      linear_combination he
    have hv := hp.dvd_mul.mp (show p ∣ 2 * 12 from hd)
    rcases hv with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    · rcases hp.dvd_mul.mp (show p ∣ 3 * 4 from h) with h|h
      · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
      · have := Nat.le_of_dvd (by decide : 0 < 4) h; omega

def regular (p : ℕ) : Prop :=
  p.Prime ∧ 7 ≤ p ∧ ¬ (p : ℤ) ∣ eulerE ((p-3)/2)

def closed (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ ∀ p ∈ s, regular p ∧ ∃ q ∈ s, edge p q

theorem supported {n : ℕ} (hl : 45 < n) (ho : Odd n) (hz : vanishes n)
    (hn : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ n → ¬ (p : ℤ) ∣ eulerE ((p-3)/2)) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p ∣ n) ∧ closed s := by
  let s := n.primeFactors.filter (7 ≤ ·)
  have hm (p : ℕ) : p ∈ s ↔ p.Prime ∧ p ∣ n ∧ 7 ≤ p := by
    simp [s, Nat.mem_primeFactors, show n ≠ 0 by omega, and_assoc]
  refine ⟨s, fun p h => ((hm p).mp h).2.1, ?_, ?_⟩
  · by_contra hem
    apply small_case hl ho hz
    intro q hq hd
    exact odd_small hq (ho.of_dvd_nat hd) (by
      by_contra! he
      exact hem ⟨q,(hm q).mpr ⟨hq,hd,he⟩⟩)
  · intro p h
    obtain ⟨hp,hd,hb⟩ := (hm p).mp h
    have hne := hn p hp (by omega) hd
    refine ⟨⟨hp,hb,hne⟩, ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have ht := project hd hz
    have hop := ho.of_dvd_nat hd
    obtain ⟨m,hmul⟩ := hd
    rw [hmul] at ht
    rcases reduce_prime (by omega : 5 ≤ p) m (hmul ▸ ho) ht with he|⟨q,hq,hqn,he⟩
    · exact (hne (lehmer_zero (by omega) hop he)).elim
    · rw [← hmul] at hqn
      exact ⟨q,(hm q).mpr ⟨hq,hqn,edge_large hp hb hq (ho.of_dvd_nat hqn) he⟩,he⟩

theorem obstruction (hc : ¬ OMA.R_oeis_a198245_R1.H1) :
    ∃ s : Finset ℕ, closed s := by
  unfold OMA.R_oeis_a198245_R1.H1 at hc
  push Not at hc
  obtain ⟨n,hl,ho,hz,hn⟩ := hc
  obtain ⟨s,_,hs⟩ := supported hl ho hz hn
  exact ⟨s,hs⟩

theorem regular.odd {p : ℕ} (h : regular p) : Odd p :=
  h.1.odd_of_ne_two (by have := h.2.1; omega)

theorem linear_edge {p q : ℕ} (hp : regular p) (hq : regular q) (he : edge p q)
    (h : q%4 = 1) : ∃ b : ℕ, 2 ≤ b ∧ (q+1=b*p ∨ q=b*p+1) := by
  have : Fact p.Prime := ⟨hp.1⟩
  have hl := hq.2.1
  have ho := Nat.odd_iff.mp hp.odd
  rw [edge, if_pos h, sq_eq_one_iff] at he
  rcases he with hs|hs
  · have hd : p ∣ q-1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, hs,
        sub_self]
    obtain ⟨b,hb⟩ := hd
    rw [mul_comm] at hb
    exact ⟨b,by by_contra! hh; interval_cases b <;> simp at hb <;> omega, .inr (by omega)⟩
  · have hd : p ∣ q+1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_succ, hs, neg_add_cancel]
    obtain ⟨b,hb⟩ := hd
    rw [mul_comm] at hb
    exact ⟨b,by by_contra! hh; interval_cases b <;> simp at hb; omega, .inl hb⟩

theorem square_edge {p q : ℕ} (hp : regular p) (hq : regular q) (he : edge p q)
    (h : q%4 ≠ 1) : p%4 = 1 ∧ q%4 = 3 ∧ ∃ d : ℕ, Even d ∧ 2 ≤ d ∧ q^2+1=d*p := by
  have : Fact p.Prime := ⟨hp.1⟩
  rw [edge, if_neg h] at he
  have h1 := ZMod.exists_sq_eq_neg_one_iff.mp (show IsSquare (-1 : ZMod p) from
    ⟨q,by rw [← sq, he]⟩)
  have ho := Nat.odd_iff.mp hp.odd
  have ht := Nat.odd_iff.mp hq.odd
  have hd : p ∣ q^2+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_succ, Nat.cast_pow, he, neg_add_cancel]
  obtain ⟨d,hd⟩ := hd
  rw [mul_comm] at hd
  have hev : Even d := by
    by_contra hn
    have hu := (Nat.not_even_iff_odd.mp hn).mul hp.odd
    rw [← hd] at hu
    have := Nat.odd_iff.mp (show Odd (q^2) from hq.odd.pow)
    have := Nat.odd_iff.mp hu
    omega
  refine ⟨by omega, by omega, d, hev, ?_, hd⟩
  have := Nat.even_iff.mp hev
  by_contra! he
  have : d = 0 := by omega
  simp [this] at hd

def chain (x z : ℕ) : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ B*x+1 ≤ z+B ∧ z+1 ≤ B*x+B ∧
    (B*x+1 = z+B → ∃ k : ℕ, B=2^k ∧ ∀ i ≤ k, Nat.Prime (2^i*(x-1)+1))

theorem chain.base {x : ℕ} (hx : regular x) : chain x x := by
  have := hx.2.1
  refine ⟨1, by decide, by simp, by simp, fun _ => ⟨0,rfl,?_⟩⟩
  intro i hi
  rw [show i=0 by omega, pow_zero, one_mul, Nat.sub_add_cancel (by omega)]
  exact hx.1

theorem chain.step {x p q b : ℕ} (hc : chain x p) (hx : regular x)
    (hq : regular q) (hb : 2 ≤ b) (he : q+1=b*p ∨ q=b*p+1) : chain x q := by
  obtain ⟨B,hB,hl,hu,hc⟩ := hc
  have h₁ : b*p ≤ q+1 := by omega
  have h₂ : q ≤ b*p+1 := by omega
  have h₃ := Nat.mul_le_mul_left b hl
  have h₄ := Nat.mul_le_mul_left b hu
  refine ⟨b*B, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  intro heq
  have he₂ : b = 2 := by nlinarith
  subst b
  obtain ⟨k,hk,hp⟩ := hc (by nlinarith)
  refine ⟨k+1, by rw [pow_succ, mul_comm, hk], ?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with h|h
  · have hq' : 2^i * (x-1)+1 = q := by
      rw [h, pow_succ, ← hk, Nat.mul_sub, mul_one]
      have := hx.2.1
      have : 2*B ≤ B*2*x := by nlinarith
      rw [Nat.mul_comm B 2] at *
      omega
    rw [hq']
    exact hq.1
  · exact hp i (by omega)


def offset (x z : ℕ) : Prop :=
  ∃ B L k : ℕ, 1 ≤ B ∧ 1 ≤ L ∧ z+B=B*x+L ∧ z+1 ≤ B*x+B ∧
    2^k ∣ B ∧ B ≤ 2^k * L

theorem offset.base (x : ℕ) : offset x x :=
  ⟨1,1,0,by decide,by decide,by simp,by simp,by decide,by decide⟩

theorem offset.step {x p q b : ℕ} (hc : offset x p) (hp : regular p) (hq : regular q)
    (hb : 2 ≤ b) (he : q+1=b*p ∨ q=b*p+1) : offset x q := by
  obtain ⟨B,L,k,hB,hL,hl,hu,hk,hbl⟩ := hc
  have hev : 2 ∣ b := by
    by_contra hn
    have hb' := Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega : b%2=1)).mul hp.odd)
    have hq' := Nat.odd_iff.mp hq.odd
    omega
  have h₁ : b*p ≤ q+1 := by omega
  have h₂ : q ≤ b*p+1 := by omega
  have h₃ := congrArg (b * ·) hl
  have h₄ := Nat.mul_le_mul_left b hu
  have h₅ : 2 ≤ b*L := by nlinarith
  have h₆ : b*B*x+1 ≤ q+b*B := by nlinarith
  let M := q+b*B-b*B*x
  have hm : M+b*B*x=q+b*B := Nat.sub_add_cancel (by omega)
  have hb' : b*L ≤ 2*M := by nlinarith
  refine ⟨b*B,M,k+1,by nlinarith,by omega,by omega,by nlinarith,?_,?_⟩
  · rw [pow_succ, mul_comm b B]
    exact mul_dvd_mul hk hev
  · rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_left b hbl, Nat.mul_le_mul_left (2^k) hb']

theorem next_three {s : Finset ℕ} (hs : closed s) {x : ℕ} (hx : x ∈ s) :
    ∃ z ∈ s, ∃ y ∈ s, chain x z ∧ offset x z ∧ z%4=1 ∧ y%4=3 ∧
      ∃ d : ℕ, Even d ∧ 2 ≤ d ∧ y^2+1=d*z := by
  classical
  let t := s.filter (fun z => chain x z ∧ offset x z)
  have ht : t.Nonempty := ⟨x,mem_filter.mpr ⟨hx,chain.base (hs.2 x hx).1,offset.base x⟩⟩
  let z := t.max' ht
  have hzt : z ∈ t := max'_mem _ _
  obtain ⟨hz,hc,hof⟩ := mem_filter.mp hzt
  obtain ⟨hr,y,hy,he⟩ := hs.2 z hz
  have hy' := (hs.2 y hy).1
  by_cases h : y%4=1
  · obtain ⟨b,hb,he⟩ := linear_edge hr hy' he h
    have hyt : y ∈ t := mem_filter.mpr ⟨hy,hc.step (hs.2 x hx).1 hy' hb he,hof.step hr hy' hb he⟩
    have hl : y ≤ z := le_max' t y hyt
    have hz' := hr.2.1
    rcases he with he|he <;> nlinarith
  · exact ⟨z,hz,y,hy,hc,hof,square_edge hr hy' he h⟩

theorem chain_loop {x z d : ℕ} (hx : regular x) (hc : chain x z)
    (hd : Even d) (hl : 2 ≤ d) (he : x^2+1=d*z) :
    ∃ k : ℕ, x+1=2^(k+1) ∧ ∀ i ≤ k, Nat.Prime (2^i*(x-1)+1) := by
  obtain ⟨B,hB,h₁,h₂,h₃⟩ := hc
  have hb := Nat.mul_le_mul_left d h₁
  have ha := Nat.mul_le_mul_left d h₂
  have hx' := hx.2.1
  have ho := Nat.odd_iff.mp hx.odd
  have hv := Nat.even_iff.mp (hd.mul_right B)
  have h₄ : d*B ≤ x+1 := by
    by_contra! ht
    nlinarith [Nat.mul_le_mul_right (x-1) ht, Nat.mul_sub (d*B) x 1,
      Nat.mul_le_mul_left (x-1) ht, Nat.sub_add_cancel (show 1 ≤ x by omega)]
  have h₅ : x ≤ d*B := by
    by_contra! ht
    nlinarith
  have hdb : d*B=x+1 := by omega
  have hd₂ : d=2 := by nlinarith [congrArg (· * x) hdb]
  subst d
  obtain ⟨k,hk,hp⟩ := h₃ (by nlinarith [congrArg (· * x) hdb])
  exact ⟨k,by rw [← hdb, hk, pow_succ, mul_comm],hp⟩

theorem no_chain_short {x k : ℕ} (hx : regular x) (hk : k < 10)
    (he : x+1=2^(k+1)) (ht : ∀ i ≤ k, Nat.Prime (2^i*(x-1)+1)) : False := by
  have ha : ∀ j : Fin 10, let y := 2^(j.val+1)-1; 7 ≤ y → Nat.Prime y →
      Nat.Prime (2^2*(y-1)+1) → False := by decide +kernel
  have hl := hx.2.1
  have hu : 2 ≤ k := by by_contra! h; interval_cases k <;> norm_num at he <;> omega
  have hw := ha ⟨k,hk⟩
  dsimp only at hw
  rw [← he, Nat.add_sub_cancel] at hw
  exact hw hl hx.1 (ht 2 hu)

theorem chain_factor {x k i d : ℕ} (he : x+1=2^(k+1))
    (ht : ∀ j ≤ k, Nat.Prime (2^j*(x-1)+1)) (hi : i ≤ k)
    (hd : 1 < d) (hsmall : d < x) (hf : d ∣ 2^i*(x-1)+1) : False := by
  have h := (Nat.dvd_prime (ht i hi)).mp hf
  have : 1 ≤ 2^i := Nat.one_le_pow i _ (by decide)
  rcases h with h|h
  · omega
  · nlinarith [Nat.mul_le_mul_right (x-1) this, Nat.sub_add_cancel (show 1 ≤ x by omega)]

theorem no_chain_five {x s : ℕ} (hs : 2 ≤ s) (he : x+1=2^(5*s+1))
    (ht : ∀ i ≤ 5*s, Nat.Prime (2^i*(x-1)+1)) : False := by
  have hl' : 2^s+1 < x := by
    have h : 2^(s+2) ≤ (2:ℕ)^(5*s+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at h
    have : 0 < 2^s := by positivity
    omega
  apply chain_factor (i := 2*s-2) (d := 2^s+1) he ht (by omega) (Nat.succ_lt_succ (by positivity)) hl'
  have hm : (2 : ZMod (2^s+1))^s = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_self (2^s+1))
  have hx : ((x-1 : ℕ) : ZMod (2^s+1)) = -4 := by
    have h : (x : ZMod (2^s+1))+1=2^(5*s+1) := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2^s+1)) he
    rw [pow_succ, mul_comm 5, pow_mul, hm] at h
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
    linear_combination h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hx]
  have hv : (2 : ZMod (2^s+1))^(2*s-2)*2^2=1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ 2*s), mul_comm 2 s, pow_mul, hm]
    ring
  linear_combination -hv

theorem no_loop {x z d : ℕ} (hx : regular x) (hc : chain x z)
    (hd : Even d) (hl : 2 ≤ d) (he : x^2+1=d*z) : False := by
  obtain ⟨k,hk,hp⟩ := chain_loop hx hc hd hl he
  by_cases hs : k < 10
  · exact no_chain_short hx hs hk hp
  by_cases h5 : 5 ∣ k
  · obtain ⟨s,rfl⟩ := h5
    exact no_chain_five (by omega) hk hp
  have h11 : 11 < x := by
    have h : 2^11 ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm : ((x-1 : ℕ) : ZMod 11) ≠ 0 := by
    intro h
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one] at h
    have ht : (x : ZMod 11)+1=2^(k+1) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 11) hk
    have hu : (2 : ZMod 11)^(k%10)=1 := by
      rw [pow_succ] at ht
      have hw : (2 : ZMod 11)^k=1 := by
        have : Fact (Nat.Prime 11) := ⟨by decide⟩
        apply mul_right_cancel₀ ((small_units (p := 11) (by decide)).1)
        linear_combination h - ht
      conv_rhs => rw [← hw, ← Nat.mod_add_div k 10, pow_add, pow_mul]
      rw [show (2 : ZMod 11)^10=1 by decide, one_pow, mul_one]
    have hr : k%10 ≠ 0 ∧ k%10 ≠ 5 := by omega
    have hi := Nat.mod_lt k (by decide : 0 < 10)
    generalize k%10 = i at hu hr hi
    interval_cases i <;> first | omega | revert hu; decide
  have hf : ∀ a : ZMod 11, a ≠ 0 → ∃ i : Fin 10, 2^i.val*a+1=0 := by decide +kernel
  obtain ⟨i,hi⟩ := hf _ hm
  apply chain_factor (d := 11) (i := i.val) hk hp (by omega) (by decide) h11
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact hi

theorem many_three (hc : ¬ OMA.R_oeis_a198245_R1.H1) :
    ∃ s : Finset ℕ, closed s ∧ (s.filter (fun p => p%4=3)).Nonempty ∧
      ∀ x ∈ s, x%4=3 → ∃ y ∈ s, y%4=3 ∧ y ≠ x ∧
        ∃ z ∈ s, chain x z ∧ z%4=1 ∧ z ∣ y^2+1 := by
  obtain ⟨s,hs⟩ := obstruction hc
  refine ⟨s, hs, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := hs.1
    obtain ⟨_,_,y,hy,_,_,_,h₃,_⟩ := next_three hs hx
    exact ⟨y,mem_filter.mpr ⟨hy,h₃⟩⟩
  · intro x hx _
    obtain ⟨z,hz,y,hy,ht,_,h1,h₃,d,hd,hl,he⟩ := next_three hs hx
    refine ⟨y,hy,h₃,?_,z,hz,ht,h1,d,he.trans (mul_comm d z)⟩
    rintro rfl
    exact no_loop (hs.2 _ hx).1 ht hd hl he

theorem prod_divides {s : Finset ℕ} {m : ℕ} (h : ∀ p ∈ s, Nat.Prime p)
    (hd : ∀ p ∈ s, p ∣ m) : (∏ p ∈ s, p) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    simp only [forall_mem_insert] at h hd
    rw [prod_insert hn]
    have hc : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes h.1 (h.2 q hq)).mpr (by rintro rfl; contradiction)
    exact hc.mul_dvd_of_dvd_of_dvd hd.1 (ih h.2 hd.2)

theorem edge_ne {p q : ℕ} (hp : p.Prime) (he : edge p q) : p ≠ q := by
  have : Fact p.Prime := ⟨hp⟩
  rintro rfl
  unfold edge at he
  rw [ZMod.natCast_self, zero_pow (by decide : 2 ≠ 0)] at he
  split_ifs at he <;> simp at he

theorem edge_vanish {s : Finset ℕ} (hs : closed s) {p : ℕ} (hp : p ∈ s) :
    pref p (∏ i ∈ s, i) ((∏ i ∈ s, i)/4) = 0 := by
  obtain ⟨hr,q,hq,he⟩ := hs.2 p hp
  have hq' := (hs.2 q hq).1
  have : Fact p.Prime := ⟨hr.1⟩
  let m := ∏ i ∈ s.erase q, i
  have hm : m*q=∏ i ∈ s, i := prod_erase_mul s (fun i => i) hq
  have hd : p ∣ m := dvd_prod_of_mem (fun i => i) (mem_erase.mpr ⟨edge_ne hr.1 he,hp⟩)
  have ho : Odd m := Nat.coprime_two_left.mp (Nat.Coprime.prod_right fun i hi =>
    Nat.coprime_two_left.mpr (hs.2 i (mem_erase.mp hi).2).1.odd)
  have hc : q.Coprime m := Nat.Coprime.prod_right fun i hi =>
    (Nat.coprime_primes hq'.1 (hs.2 i (mem_erase.mp hi).2).1.1).mpr (mem_erase.mp hi).1.symm
  have hw := peel (p := p) hq'.1 (m*q/4) hc
  have h5 : 5 ≤ p := le_trans (by decide : 5 ≤ 7) hr.2.1
  rw [scale hd h5 ho hq'.odd, Nat.div_div_eq_div_mul, Nat.mul_comm 4,
    ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hq'.1.pos, inv_pow, he] at hw
  rw [← hm]
  split_ifs at hw <;> simpa using hw.symm

theorem converse {s : Finset ℕ} (hs : closed s) : ¬ OMA.R_oeis_a198245_R1.H1 := by
  let n := ∏ i ∈ s, i
  have hm (p : ℕ) (hp : p ∈ s) : p ∣ n := dvd_prod_of_mem (fun i => i) hp
  have hpos : 0 < n := prod_pos fun i hi => (hs.2 i hi).1.1.pos
  have : NeZero n := ⟨hpos.ne'⟩
  have hl : 45 < n := by
    obtain ⟨p,hp⟩ := hs.1
    obtain ⟨hr,q,hq,he⟩ := hs.2 p hp
    have hq' := (hs.2 q hq).1
    have hc := (Nat.coprime_primes hr.1 hq'.1).mpr (edge_ne hr.1 he)
    have h := Nat.le_of_dvd hpos (hc.mul_dvd_of_dvd_of_dvd (hm p hp) (hm q hq))
    nlinarith [hr.2.1,hq'.2.1]
  have ho : Odd n := Nat.coprime_two_left.mp (Nat.Coprime.prod_right fun p hp =>
    Nat.coprime_two_left.mpr (hs.2 p hp).1.odd)
  have hzero : total n = 0 := by
    have h : n ∣ (total n).val := by
      apply prod_divides (fun p hp => (hs.2 p hp).1.1)
      intro p hp
      have ht := edge_vanish hs hp
      change pref p n (n/4) = 0 at ht
      rw [project_eq (hm p hp)] at ht
      rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (hm p hp) (ZMod p)),
        ZMod.natCast_zmod_val, ht]
    rw [← ZMod.val_eq_zero]
    exact Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
  intro hc
  obtain ⟨p,hp,_,hd,hE⟩ := hc n hl ho hzero
  obtain ⟨q,hq,h⟩ := (hp.prime.dvd_finsetProd_iff (fun i => i)).mp hd
  have he : q = p := ((hs.2 q hq).1.1.dvd_iff_eq hp.ne_one).mp h
  subst q
  exact (hs.2 p hq).1.2.2 hE

theorem characterization :
    OMA.R_oeis_a198245_R1.H1 ↔ ∀ s : Finset ℕ, ¬ closed s := by
  refine ⟨fun h _ hs => converse hs h, fun h => by_contra ?_⟩
  intro hc
  obtain ⟨s,hs⟩ := obstruction hc
  exact h s hs

def core (s : Finset ℕ) : Prop :=
  closed s ∧ ∀ q ∈ s, ∃ p ∈ s, edge p q

theorem minimal_core {t : Finset ℕ} (ht : closed t) :
    ∃ s : Finset ℕ, s ⊆ t ∧ core s ∧ ∀ u ⊆ s, closed u → s ⊆ u := by
  classical
  let f := t.powerset.filter closed
  have ht' : t ∈ f := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image f Finset.card ⟨t,ht'⟩
  obtain ⟨hst,hsc⟩ := mem_filter.mp hs
  have hm (u : Finset ℕ) (hu : u ⊆ s) (hc : closed u) : s ⊆ u := by
    have hc' := hmin u (mem_filter.mpr
      ⟨mem_powerset.mpr (hu.trans (mem_powerset.mp hst)),hc⟩)
    exact (Finset.eq_of_subset_of_card_le hu hc').symm.subset
  refine ⟨s,mem_powerset.mp hst,⟨hsc,?_⟩,hm⟩
  intro q hq
  by_contra! h
  obtain ⟨hr,r,hr',he⟩ := hsc.2 q hq
  have hn : (s.erase q).Nonempty := ⟨r,mem_erase.mpr ⟨(edge_ne hr.1 he).symm,hr'⟩⟩
  apply (card_erase_lt_of_mem hq).not_ge
  apply hmin
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hst)),hn,?_⟩
  intro p hp
  have hp' := (mem_erase.mp hp).2
  obtain ⟨hr,y,hy,hpy⟩ := hsc.2 p hp'
  exact ⟨hr,y,mem_erase.mpr ⟨fun hyq => h p hp' (hyq ▸ hpy),hy⟩,hpy⟩

theorem extract_core {t : Finset ℕ} (ht : closed t) :
    ∃ s : Finset ℕ, s ⊆ t ∧ core s := by
  obtain ⟨s,hst,hs,_⟩ := minimal_core ht
  exact ⟨s,hst,hs⟩

theorem core_exists (hc : ¬ OMA.R_oeis_a198245_R1.H1) :
    ∃ s : Finset ℕ, core s := by
  classical
  obtain ⟨t,ht⟩ := obstruction hc
  obtain ⟨s,_,hs⟩ := extract_core ht
  exact ⟨s,hs⟩

def factor (q : ℕ) : ℕ := if q%4 = 1 then q^2-1 else q^2+1

theorem edge_factor {p q : ℕ} (hq : regular q) (he : edge p q) : p ∣ factor q := by
  have := hq.2.1
  rw [← ZMod.natCast_eq_zero_iff]
  unfold edge at he
  unfold factor
  split_ifs at he ⊢
  · rw [Nat.cast_sub (by nlinarith : 1 ≤ q^2), Nat.cast_one, Nat.cast_pow, he, sub_self]
  · rw [Nat.cast_succ, Nat.cast_pow, he, neg_add_cancel]

def avoids (s : Finset ℕ) (B : ℕ) : Prop := ∀ p ∈ s, ¬p ∣ B

theorem seed {s : Finset ℕ} (hs : core s) : avoids s 30 := by
  intro p hp hd
  have hr := (hs.1.2 p hp).1
  have hl := hr.2.1
  rcases hr.1.dvd_mul.mp (show p ∣ 5*6 from hd) with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 6) h; omega

theorem extend {s : Finset ℕ} (hs : core s) {B q k : ℕ} (ha : avoids s B)
    (hq : q.Prime) (hf : factor q ∣ B^k) : avoids s (B*q) := by
  intro r hr hd
  have hr' := (hs.1.2 r hr).1.1
  have he := (hr'.dvd_mul.mp hd).resolve_left (ha r hr)
  obtain rfl := (hq.dvd_iff_eq hr'.ne_one).mp he
  obtain ⟨p,hp,he⟩ := hs.2 _ hr
  have hu := edge_factor (hs.1.2 _ hr).1 he
  exact ha p hp ((hs.1.2 p hp).1.1.dvd_of_dvd_pow (hu.trans hf))

def trialBound (q : ℕ) :=
  if q < 49 then 6 else if q < 2401 then 48 else 701

theorem trial_prime {q : ℕ} (h : 2 ≤ q ∧ q < (trialBound q + 1)^2 ∧
    q.gcd (trialBound q).factorial = 1) : q.Prime := by
  obtain ⟨hl,hu,hg⟩ := h
  by_contra hn
  have h₁ := Nat.minFac_sq_le_self (by omega : 0 < q) hn
  have h₂ : q.minFac ≤ trialBound q := by nlinarith
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd q) (hp.dvd_factorial.mpr h₂)
  exact hp.not_dvd_one (hg ▸ hd)

def certify (B : ℕ) : List ℕ → ℕ
  | [] => B
  | q :: qs => if (2 ≤ q ∧ q < (trialBound q + 1)^2 ∧
      q.gcd (trialBound q).factorial = 1) ∧ factor q ∣ B^16 then certify (B*q) qs else 0

theorem certify_sound {s : Finset ℕ} (hs : core s) (qs : List ℕ) {B : ℕ}
    (ha : avoids s B) (hn : certify B qs ≠ 0) : avoids s (certify B qs) := by
  induction qs generalizing B with
  | nil => exact ha
  | cons q qs ih =>
    rw [certify] at hn ⊢
    split_ifs at hn ⊢ with h
    · exact ih (extend hs ha (trial_prime h.1) h.2) hn
    · contradiction
def batch : List ℕ := [
  7, 13, 181, 19, 37, 31, 61, 11, 17, 53, 23, 29,
  41, 43, 47, 449, 67, 1741, 59, 97, 2521, 71, 73, 113,
  83, 829, 4973, 223, 3121, 79, 89, 101, 1061, 103, 229, 107,
  109, 269, 1613, 127, 307, 613, 8581, 131, 137, 4241, 42409, 4951,
  9901, 19801, 199, 397, 2381, 4831, 9661, 139, 149, 173, 557, 439,
  877, 151, 157, 443, 2657, 163, 2789, 167, 433, 179, 191, 193,
  197, 211, 337, 673, 2693, 859, 5153, 227, 233, 239, 241, 251,
  257, 577, 1153, 6917, 263, 36721, 271, 277, 281, 8009, 283, 293,
  353, 311, 313, 317, 1889, 331, 12041, 347, 349, 4957, 359, 13469,
  367, 373, 463, 2777, 35911, 71821, 379, 14669, 383, 389, 401, 409,
  2141, 419, 421, 431, 457, 461, 467, 1289, 479, 641, 487, 809,
  491, 499, 4217, 25301, 503, 509, 521, 1609, 523, 541, 1693, 4987,
  29921, 547, 1093, 563, 569, 9157, 2203, 163021, 571, 701, 941, 5743,
  34457, 587, 593, 599, 601, 7369, 607, 617, 14737, 619, 199081, 631,
  5261, 827, 8269, 643, 1021, 647, 653, 659, 661, 677, 46649, 683,
  1237, 691, 709, 4877, 719, 3109, 727, 733, 5237, 1069, 4027, 8053,
  136531, 273061, 739, 743, 9649, 20143, 282001, 751, 757, 761, 769, 773,
  787, 797, 811, 821, 67733, 823, 3229, 839, 853, 857, 863, 881,
  77969, 883, 2713, 887, 16453, 907, 911, 919, 929, 937, 11329, 45317,
  14947, 89681, 947, 953, 7193, 967, 2393, 971, 977, 7433, 983, 61381,
  122761, 245521, 491041, 991, 997]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem batch_ok : certify 30 batch ≠ 0 ∧ Nat.factorial 1000 ∣ (certify 30 batch)^1000 := by
  decide +kernel

theorem lower {s : Finset ℕ} (hs : core s) {p : ℕ} (hp : p ∈ s) : 1000 < p := by
  by_contra! he
  have ha := certify_sound hs batch (seed hs) batch_ok.1
  have hr := (hs.1.2 p hp).1.1
  exact ha p hp (hr.dvd_of_dvd_pow ((hr.dvd_factorial.mpr he).trans batch_ok.2))

theorem narrow_estimate {x y D E T : ℕ}
    (ho : Odd x) (hd : Even D) (hl : (T+2)^3 < x)
    (h₁ : x < y+T) (h₂ : y < x+T)
    (he : y^2+1+D=D*x+E) (hu : y^2+1 ≤ D*x+D) :
    D+x=2*y+1 ∧ E ≤ (T+1)^2+1 ∧ T*((T+1)^2+1) < D := by
  have hq : y^2+x^2+2*y ≤ 2*x*y+2*x+(T+1)^2 := by
    have ha : (0 : ℤ) ≤ (T+1 : ℤ) - (y-x+1 : ℤ) := by omega
    have hb : (0 : ℤ) ≤ (T+1 : ℤ) + (y-x+1 : ℤ) := by omega
    nlinarith [mul_nonneg ha hb]
  have ha : 2*y ≤ D+x := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (x+1) (show D+x+1 ≤ 2*y by omega)
    nlinarith [sq_nonneg ((y : ℤ)-x-1)]
  have hb : D+x < 2*y+3 := by
    by_contra! h
    have hr : (0 : ℤ) ≤ (D : ℤ)+x-(2*y+3) := by omega
    have hx : (0 : ℤ) ≤ (x : ℤ)-1 := by omega
    nlinarith [mul_nonneg hr hx]
  have ho' := Nat.odd_iff.mp ho
  have hd' := Nat.even_iff.mp hd
  have hv : D+x=2*y+1 := by omega
  refine ⟨hv,?_,?_⟩
  · nlinarith [congrArg (· * x) hv]
  · nlinarith

theorem close_step {x y z d m : ℕ} (ho : Odd x) (hc : offset x z)
    (he : y^2+1=d*z) (hd : Even d)
    (hl : (2^m+2)^3 < x) (h₁ : x < y+2^m) (h₂ : y < x+2^m) :
    ∃ D : ℕ, 2^m ∣ D ∧ D+(x+1)=2*(y+1) := by
  obtain ⟨B,L,k,_,_,heq,hu,hb,hk⟩ := hc
  have h := narrow_estimate (D := d*B) (E := d*L) ho (hd.mul_right _) hl h₁ h₂
    (by nlinarith [congrArg (d * ·) heq]) (by nlinarith [Nat.mul_le_mul_left d hu])
  obtain ⟨ha,hc,ht⟩ := h
  have hmk : m ≤ k := by
    by_contra! hlt
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hlt.le
    have hf := Nat.mul_le_mul_right (d*L) hh
    have hg := Nat.mul_le_mul_left (2^m) hc
    nlinarith [Nat.mul_le_mul_left d hk]
  exact ⟨d*B, dvd_mul_of_dvd_right ((pow_dvd_pow 2 hmk).trans hb) _,by omega⟩

def jump (s : Finset ℕ) (x y : ℕ) : Prop :=
  y ∈ s ∧ y%4=3 ∧ y ≠ x ∧ ∃ z ∈ s, chain x z ∧ offset x z ∧ z%4=1 ∧
    ∃ d : ℕ, Even d ∧ 2 ≤ d ∧ y^2+1=d*z

theorem has_jump {s : Finset ℕ} (hs : closed s) {x : ℕ} (hx : x ∈ s) :
    ∃ y, jump s x y := by
  obtain ⟨z,hz,y,hy,ht,hof,h1,h3,d,hd,hl,he⟩ := next_three hs hx
  refine ⟨y,hy,h3,?_,z,hz,ht,hof,h1,d,hd,hl,he⟩
  rintro rfl
  exact no_loop (hs.2 _ hx).1 ht hd hl he

theorem far_jump {s : Finset ℕ} (hs : closed s) (m : ℕ)
    (hl : ∀ x ∈ s, x%4=3 → (2^m+2)^3 < x) :
    ∃ x ∈ s, x%4=3 ∧ ∃ y, jump s x y ∧ (y+2^m ≤ x ∨ x+2^m ≤ y) := by
  by_contra! hn
  have hall (i : ℕ) (hi : i ≤ m) : ∀ x ∈ s, x%4=3 → 2^i ∣ x+1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro x hx h3
      obtain ⟨y,hy⟩ := has_jump hs hx
      obtain ⟨h₁,h₂⟩ := hn x hx h3 y hy
      obtain ⟨hy,h3y,_,z,_,_,hof,_,d,hd,_,he⟩ := hy
      obtain ⟨D,hD,h⟩ := close_step (hs.2 x hx).1.odd hof he hd (hl x hx h3) h₁ h₂
      have hdiv : 2^(i+1) ∣ D := (pow_dvd_pow 2 hi).trans hD
      apply (Nat.dvd_add_iff_right hdiv).mpr
      rw [h, pow_succ']
      exact mul_dvd_mul_left 2 (ih (by omega) y hy h3y)
  obtain ⟨a,ha⟩ := hs.1
  obtain ⟨x,hx,hx3,_⟩ := has_jump hs ha
  obtain ⟨y,hy⟩ := has_jump hs hx
  obtain ⟨h₁,h₂⟩ := hn x hx hx3 y hy
  have hx' := hall m le_rfl x hx hx3
  have hy' := hall m le_rfl y hy.1 hy.2.1
  rcases lt_or_gt_of_ne hy.2.2.1 with h|h
  · have := Nat.le_of_dvd (show 0 < (x+1)-(y+1) by omega) (Nat.dvd_sub hx' hy')
    omega
  · have := Nat.le_of_dvd (show 0 < (y+1)-(x+1) by omega) (Nat.dvd_sub hy' hx')
    omega

theorem only_large {m z r x : ℕ} (hz : z.Prime) (hr : r.Prime)
    (hx : x < z) (hy : x < r) (hm : 0 < m) (hb : m ≤ x^2+1)
    (hd : z ∣ m) (hd' : r ∣ m) (hl : 1 ≤ x) : r = z := by
  by_contra hn
  have hc := (Nat.coprime_primes hr hz).mpr hn
  have ht := Nat.le_of_dvd hm (hc.mul_dvd_of_dvd_of_dvd hd' hd)
  nlinarith

theorem least_core {s : Finset ℕ} (hs : core s) {x : ℕ} (hx : x ∈ s)
    (hm : ∀ p ∈ s, x ≤ p) :
    x%4=3 ∧ ∃ z ∈ s, edge z x ∧ z%4=1 ∧ 2*x+1 ≤ z ∧
      (∀ p ∈ s, edge p x → p=z) ∧
      (∀ r ∈ s, edge r z → x < r) ∧
      ∃ d : ℕ, 2 ≤ d ∧ 2*d < x ∧ d%8=2 ∧ x^2+1=d*z := by
  obtain ⟨z,hz,he⟩ := hs.2 x hx
  have hrx := (hs.1.2 x hx).1
  have hrz := (hs.1.2 z hz).1
  have hl := hrx.2.1
  have hz' := hm z hz
  have h₁ : x%4 ≠ 1 := by
    intro h
    obtain ⟨b,hb,hb'⟩ := linear_edge hrz hrx he h
    rcases hb' with h|h <;> nlinarith
  obtain ⟨h₁',h₃,d,hd,h2,heq⟩ := square_edge hrz hrx he h₁
  have hbig (r : ℕ) (hr : r ∈ s) (her : edge r z) : x < r := by
    rcases (hm r hr).eq_or_lt with h|h
    · subst r
      obtain ⟨b,hb,hb'⟩ := linear_edge hrx hrz her h₁'
      exact (no_loop hrx ((chain.base hrx).step hrx hrz hb hb') hd h2 heq).elim
    · exact h
  obtain ⟨r,hr,her⟩ := hs.2 z hz
  have hr' := hbig r hr her
  obtain ⟨b,hb,hb'⟩ := linear_edge (hs.1.2 r hr).1 hrz her h₁'
  have hzbig : 2*x+1 ≤ z := by rcases hb' with h|h <;> nlinarith
  refine ⟨h₃,z,hz,he,h₁',hzbig,?_,hbig,d,h2,?_,?_,heq⟩
  · intro p hp hep
    have hrp := (hs.1.2 p hp).1
    have hp' : x < p := lt_of_le_of_ne (hm p hp) (edge_ne hrp.1 hep).symm
    have hd1 := edge_factor hrx he
    have hd2 := edge_factor hrx hep
    rw [factor, if_neg h₁] at hd1 hd2
    exact only_large hrz.1 hrp.1 (by omega : x < z) hp' (by positivity) le_rfl hd1 hd2
      (by omega)
  · by_contra! ht
    nlinarith
  · obtain ⟨k,hk⟩ := hd
    let i := x/4
    let j := z/4
    have hi : x=4*i+3 := by unfold i; omega
    have hj : z=4*j+1 := by unfold j; omega
    have ht : 8*(2*i^2+3*i+1)+2=8*(k*j)+d := by
      rw [hi,hj,hk] at heq
      rw [hk]
      linear_combination heq
    omega

theorem square_cofactor {x z r d a : ℕ} (hx : regular x) (hr : regular r)
    (hxr : x < r) (hd : d%8=2) (hsmall : 2*d < x)
    (he : x^2+1=d*z) (ha : d=a^2+1) : ¬ r ∣ z-1 := by
  have hax : a < x := by nlinarith
  have hao : Odd a := by
    by_contra hn
    have hev := Nat.not_odd_iff_even.mp hn
    have he₂ := Nat.even_iff.mp (show Even (a^2) by rw [sq]; exact hev.mul_right _)
    omega
  intro h
  have hz : 0 < z := by by_contra! ht; simp [show z=0 by omega] at he
  have hfac : (x-a)*(x+a)=d*(z-1) := by
    have hu := Nat.sub_add_cancel (le_of_lt hax)
    have hv := Nat.sub_add_cancel hz
    nlinarith [congrArg (· * (x-a)) hu, congrArg (· * a) hu,
      congrArg (d * ·) hv, congrArg (· ^ 2) hu]
  have hh := dvd_mul_of_dvd_right h d
  rw [← hfac] at hh
  rcases hr.1.dvd_mul.mp hh with h|h
  · have := Nat.le_of_dvd (by omega : 0 < x-a) h
    omega
  · have hev := Nat.even_iff.mp (hx.odd.add_odd hao)
    have hro := Nat.odd_iff.mp hr.odd
    obtain ⟨k,hk⟩ := h
    have hl : k < 2 := by nlinarith
    interval_cases k <;> simp at hk <;> omega

theorem unique_branch {s : Finset ℕ} (hs : core s) {x z d a : ℕ} (hx : x ∈ s)
    (hz : z ∈ s) (hz' : z%4=1) (hr : ∀ r ∈ s, edge r z → x < r)
    (hd : 2 ≤ d) (hl : 2*d < x) (hmod : d%8=2)
    (he : x^2+1=d*z) (ha : d=a^2+1) :
    ∃ r ∈ s, r ∣ z+1 ∧ r ∣ x^2+1+d ∧ ∀ u ∈ s, edge u z → u=r := by
  have hb (u : ℕ) (hu : u ∈ s) (heu : edge u z) : u ∣ z+1 := by
    have hru := (hs.1.2 u hu).1
    obtain ⟨b,hb,hb'⟩ := linear_edge hru (hs.1.2 z hz).1 heu hz'
    rcases hb' with h|h
    · exact ⟨b,h.trans (mul_comm _ _)⟩
    · exfalso
      apply square_cofactor (hs.1.2 x hx).1 hru (hr u hu heu) hmod hl he ha
      rw [h, Nat.add_sub_cancel]
      exact dvd_mul_left _ _
  obtain ⟨r,hR,her⟩ := hs.2 z hz
  have hdv := hb r hR her
  refine ⟨r,hR,hdv,?_,?_⟩
  · rw [he, ← mul_add_one]
    exact dvd_mul_of_dvd_right hdv _
  · intro u hu heu
    have hx' := (hs.1.2 x hx).1.2.1
    exact only_large (hs.1.2 r hR).1.1 (hs.1.2 u hu).1.1 (hr r hR her) (hr u hu heu)
      (by omega : 0 < z+1) (by nlinarith) hdv (hb u hu heu) (by omega)

theorem four_primes {s : Finset ℕ} (hs : core s) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, ∃ w ∈ s, x%4=3 ∧ y%4=3 ∧ z%4=1 ∧ w%4=1 ∧
      x < y ∧ z ≠ w ∧ 2*x+1 ≤ z ∧ 2*x ≤ w+1 := by
  let x := s.min' hs.1.1
  have hx : x ∈ s := min'_mem _ _
  have hmin (p : ℕ) (hp : p ∈ s) : x ≤ p := min'_le _ _ hp
  obtain ⟨h3,z,hz,_,hz1,hzbig,_,hr,_⟩ := least_core hs hx hmin
  obtain ⟨y,hy,hy3,hyx,_⟩ := has_jump hs.1 hx
  obtain ⟨hx',w,hw,he⟩ := hs.1.2 x hx
  have hw' := (hs.1.2 w hw).1
  have hw1 : w%4=1 := by
    by_contra hn
    have := (square_edge hx' hw' he hn).1
    omega
  have hwz : z ≠ w := by
    rintro rfl
    exact (lt_irrefl x) (hr x hx he)
  obtain ⟨b,hb,hb'⟩ := linear_edge hx' hw' he hw1
  refine ⟨x,hx,y,hy,z,hz,w,hw,h3,hy3,hz1,hw1,lt_of_le_of_ne (hmin y hy) hyx.symm,
    hwz,hzbig,?_⟩
  rcases hb' with h|h <;> nlinarith

theorem core_bound {n : ℕ} {s : Finset ℕ} (hs : core s) (hn : 0 < n)
    (hd : ∀ p ∈ s, p ∣ n) : 4000000000000 < n := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,h3,hy3,hz1,hw1,hxy,hzw,hzbig,hwbig⟩ := four_primes hs
  have ht : ({x,y,z,w} : Finset ℕ) ⊆ s := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have hv := prod_divides (s := {x,y,z,w}) (m := n)
    (fun p hp => (hs.1.2 p (ht hp)).1.1) (fun p hp => hd p (ht hp))
  rw [prod_insert (by simp; omega),prod_insert (by simp; omega),
    prod_insert (by simp [hzw]),prod_singleton] at hv
  have hl := lower hs hx
  apply lt_of_lt_of_le _ (Nat.le_of_dvd hn hv)
  have h₁ : 1001 * (1001 * (2001 * 2001)) ≤ x*(y*(z*w)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  omega

theorem bounded {n : ℕ} (hl : 45 < n) (hu : n ≤ 4000000000000)
    (ho : Odd n) (hz : vanishes n) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n ∧ (p : ℤ) ∣ eulerE ((p-3)/2) := by
  by_contra! hn
  obtain ⟨t,hd,ht⟩ := supported hl ho hz hn
  obtain ⟨s,hst,hs⟩ := extract_core ht
  exact hu.not_gt (core_bound hs (by omega : 0 < n) (fun p hp => hd p (hst hp)))

inductive Route (x : ℕ) : ℕ → Prop
  | start (h : regular x) : Route x x
  | step {p q : ℕ} (h : Route x p) (e : edge p q) (r : regular q) (l : x < q) : Route x q

theorem Route.cover {x z : ℕ} (h : Route x z) :
    ∃ s : Finset ℕ, x ∈ s ∧ z ∈ s ∧
      ∀ p ∈ s, regular p ∧ (p=z ∨ ∃ q ∈ s, edge p q) := by
  induction h with
  | start hr =>
    refine ⟨{x},by simp,by simp,?_⟩
    intro p hp
    rw [mem_singleton] at hp
    subst p
    exact ⟨hr,.inl rfl⟩
  | @step p q h he hr hl ih =>
    obtain ⟨s,hx,hp,hs⟩ := ih
    refine ⟨insert q s,mem_insert_of_mem hx,mem_insert_self _ _,?_⟩
    intro r hR
    rcases mem_insert.mp hR with rfl|hR
    · exact ⟨hr,.inl rfl⟩
    obtain ⟨hr',h'⟩ := hs r hR
    refine ⟨hr',.inr ?_⟩
    rcases h' with rfl|⟨u,hu,heu⟩
    · exact ⟨q,mem_insert_self _ _,he⟩
    · exact ⟨u,mem_insert_of_mem hu,heu⟩

theorem first_return : ¬ OMA.R_oeis_a198245_R1.H1 ↔
    ∃ x z d : ℕ, 1000 < x ∧ x%4=3 ∧ 2*x+1 ≤ z ∧ z%4=1 ∧
      2 ≤ d ∧ 2*d < x ∧ d%8=2 ∧ x^2+1=d*z ∧ Route x z := by
  constructor
  · classical
    intro hc
    obtain ⟨t,ht⟩ := obstruction hc
    obtain ⟨s,_,hs,hmin⟩ := minimal_core ht
    let x := s.min' hs.1.1
    have hx : x ∈ s := min'_mem _ _
    have hm (p : ℕ) (hp : p ∈ s) : x ≤ p := min'_le _ _ hp
    obtain ⟨h3,z,hz,_,hz1,hb,_,_,d,hd,hl,hd8,he⟩ := least_core hs hx hm
    refine ⟨x,z,d,lower hs hx,h3,hb,hz1,hd,hl,hd8,he,?_⟩
    have hb' : Route x x := .start (hs.1.2 x hx).1
    have hu : closed (s.filter (Route x)) := by
      refine ⟨⟨x,mem_filter.mpr ⟨hx,hb'⟩⟩,?_⟩
      intro p hp
      obtain ⟨hp,hr⟩ := mem_filter.mp hp
      obtain ⟨hrp,q,hq,he⟩ := hs.1.2 p hp
      refine ⟨hrp,q,mem_filter.mpr ⟨hq,?_⟩,he⟩
      rcases (hm q hq).eq_or_lt with h|h
      · exact h ▸ hb'
      · exact hr.step he (hs.1.2 q hq).1 h
    exact (mem_filter.mp (hmin _ (filter_subset _ _) hu hz)).2
  · rintro ⟨x,z,d,_,h3,_,_,_,_,_,he,hpath⟩
    have he' : edge z x := by
      rw [edge,if_neg (by omega : x%4 ≠ 1)]
      apply eq_neg_of_add_eq_zero_left
      have hd : z ∣ x^2+1 := ⟨d,he.trans (mul_comm _ _)⟩
      simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
    obtain ⟨s,hx,hz,hs⟩ := hpath.cover
    apply converse (s := s)
    refine ⟨⟨x,hx⟩,?_⟩
    intro p hp
    obtain ⟨hr,h⟩ := hs p hp
    refine ⟨hr,?_⟩
    rcases h with rfl|h
    · exact ⟨x,hx,he'⟩
    · exact h

theorem Route.last_three {x z : ℕ} (h : Route x z) (h3 : x%4=3) :
    regular z ∧ ∃ y, x ≤ y ∧ y%4=3 ∧ regular y ∧ Route x y ∧
      chain y z ∧ offset y z ∧ (y=z ∨ 2*y ≤ z+1) := by
  induction h with
  | start hr =>
    exact ⟨hr,x,le_rfl,h3,hr,.start hr,chain.base hr,offset.base _,.inl rfl⟩
  | @step p q h he hr hl ih =>
    by_cases h1 : q%4=1
    · obtain ⟨hp,y,hxy,hy3,hy,hrt,hc,hof,hyp⟩ := ih
      obtain ⟨b,hb,hb'⟩ := linear_edge hp hr he h1
      refine ⟨hr,y,hxy,hy3,hy,hrt,hc.step hy hr hb hb',hof.step hp hr hb hb',.inr ?_⟩
      have hl' := hy.2.1
      have : y ≤ p := by omega
      rcases hb' with h|h <;> nlinarith
    · have hq := Nat.odd_iff.mp hr.odd
      exact ⟨hr,q,hl.le,by omega,hr,h.step he hr hl,chain.base hr,offset.base _,.inl rfl⟩

theorem last_segment {x z d : ℕ} (h : Route x z) (h3 : x%4=3) (hz : z%4=1)
    (hd : 2 ≤ d) (hm : d%8=2) (he : x^2+1=d*z) :
    ∃ y, x < y ∧ y%4=3 ∧ regular y ∧ Route x y ∧ chain y z ∧ offset y z ∧
      2*y ≤ z+1 ∧ d*(2*y) ≤ x^2+1+d := by
  obtain ⟨_,y,hxy,hy3,hy,hrt,hc,hof,hyp⟩ := h.last_three h3
  have hu : 2*y ≤ z+1 := by omega
  rcases hxy.eq_or_lt with h'|h'
  · subst y
    exact (no_loop hy hc (Nat.even_iff.mpr (by omega)) hd he).elim
  · exact ⟨y,h',hy3,hy,hrt,hc,hof,hu,by nlinarith [Nat.mul_le_mul_left d hu]⟩
end QuarterEuler

theorem OMA.solution : OMA.R_oeis_a198245_R1.H1 := by
  by_contra h
  obtain ⟨x,z,d,hx,h3,hz,h1,hd,hs,hm,he,hr⟩ := QuarterEuler.first_return.mp h
  obtain ⟨y,hxy,hy3,hy,hpath,hchain,hoff,hb,hbound⟩ :=
    QuarterEuler.last_segment hr h3 h1 hd hm he
