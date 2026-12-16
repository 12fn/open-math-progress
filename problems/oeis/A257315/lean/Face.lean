import CombineCost
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def face (p x : ℕ) : ℕ := max p (x / p)

lemma face_mul (hp : 0 < p) : face p (p*t) = max p t := by
  simp [face,Nat.mul_div_cancel_left _ hp]

lemma face_lo (p x : ℕ) : p ≤ face p x := le_max_left _ _

lemma face_hi (hx : 0 < x) (hd : p ∣ x) : face p x ≤ x :=
  max_le (Nat.le_of_dvd hx hd) (Nat.div_le_self _ _)

lemma face_square (hd : p ∣ x) : x ≤ face p x ^ 2 := by
  rw [pow_two]
  exact (Nat.mul_div_cancel' hd).ge.trans
    (Nat.mul_le_mul (face_lo _ _) (le_max_right _ _))

lemma face_mono (p : ℕ) (h : x ≤ y) : face p x ≤ face p y :=
  max_le_max le_rfl (Nat.div_le_div_right h)

lemma prime_le_face (hx : 0 < x) (hp : p.Prime) (hd : p ∣ x)
    (hr : r.Prime) (hdr : r ∣ x) : r ≤ face p x := by
  obtain ⟨d,rfl⟩ := hd
  rw [face_mul hp.pos]
  rcases hr.dvd_mul.mp hdr with h|h
  · exact le_max_of_le_left ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).le
  have hpos : 0 < d := Nat.pos_of_ne_zero (by intro hh; rw [hh,mul_zero] at hx; omega)
  exact le_max_of_le_right (Nat.le_of_dvd hpos h)

noncomputable def incoming (i : ℕ) := face (joint (i-1)) (a i)
noncomputable def climb (i : ℕ) : ℝ :=
  max (height (incoming (i+1)) - height (incoming i)) 0
noncomputable def fall (i : ℕ) : ℝ :=
  max (height (incoming i) - height (incoming (i+1))) 0

lemma climb_nonneg (i : ℕ) : 0 ≤ climb i := le_max_right _ _
lemma fall_nonneg (i : ℕ) : 0 ≤ fall i := le_max_right _ _

lemma entering (hi : 3 ≤ i) : (joint (i-1)).Prime ∧ joint (i-1) ∣ a i := by
  have hs := joint_spec (by omega : 2 ≤ i-1)
  have hd := hs.2.2.2
  rw [Nat.sub_add_cancel (by omega)] at hd
  exact ⟨hs.2.1,hd⟩

lemma incoming_bounds (hi : 3 ≤ i) :
    1 < incoming i ∧ incoming i ≤ a i ∧ a i ≤ incoming i ^ 2 := by
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  obtain ⟨hp,hd⟩ := entering hi
  exact ⟨hp.one_lt.trans_le (face_lo _ _),face_hi (by omega) hd,face_square hd⟩

lemma joint_le_incoming (hi : 3 ≤ i) : joint i ≤ incoming i := by
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  obtain ⟨hp,hd⟩ := entering hi
  have hs := joint_spec (by omega : 2 ≤ i)
  exact prime_le_face (by omega) hp hd hs.2.1 hs.2.2.1

lemma incoming_next (i : ℕ) : incoming (i+1) = face (joint i) (a (i+1)) := by
  simp [incoming]

lemma climb_spec (hi : 3 ≤ i) (hg : 0 < climb i) :
    incoming i < incoming (i+1) ∧ a (i+1) = joint i * incoming (i+1) ∧
      joint i^2 < a (i+1) ∧
      climb i = height (incoming (i+1)) - height (incoming i) := by
  have hh : 0 < height (incoming (i+1)) - height (incoming i) :=
    (lt_max_iff.mp hg).resolve_right (lt_irrefl _)
  have hlt : incoming i < incoming (i+1) := by
    by_contra! hle
    exact (sub_pos.mp hh).not_ge (height_mono (incoming_bounds (by omega)).1 hle)
  have hs := joint_spec (by omega : 2 ≤ i)
  have hp := (joint_le_incoming hi).trans_lt hlt
  have he : a (i+1) = joint i * incoming (i+1) := by
    rw [incoming_next] at hp ⊢
    unfold face at *
    rw [max_eq_right ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)).le]
    exact (Nat.mul_div_cancel' hs.2.2.2).symm
  refine ⟨hlt,he,?_,max_eq_left hh.le⟩
  exact (pow_two _).trans_lt ((Nat.mul_lt_mul_of_pos_left hp hs.2.1.pos).trans_eq he.symm)


lemma incoming_change (i : ℕ) :
    height (incoming (i+1)) - height (incoming i) = climb i - fall i := by
  unfold climb fall
  rcases le_total (height (incoming (i+1))) (height (incoming i)) with h|h
  · rw [max_eq_right (by linarith : height (incoming (i+1)) - height (incoming i) ≤ 0),
      max_eq_left (by linarith : 0 ≤ height (incoming i) - height (incoming (i+1)))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ height (incoming (i+1)) - height (incoming i)),
    max_eq_right (by linarith : height (incoming i) - height (incoming (i+1)) ≤ 0),sub_zero]


lemma incoming_telescope (N : ℕ) :
    height (incoming N) - height (incoming 0) =
    ∑ i ∈ Finset.range N, climb i - ∑ i ∈ Finset.range N, fall i := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← incoming_change]
  exact (Finset.sum_range_sub (fun i => height (incoming i)) N).symm


lemma climb_cap (hr : Regime l B) (hi : 3 ≤ i) (hb : B ≤ joint i) :
    climb i ≤ Real.log l := by
  have hl := hr.1
  by_cases hg : 0 < climb i
  · have hs := joint_spec (by omega : 2 ≤ i)
    have hy := (hr.2.2.1 _ hb).2 _ hs.1 _ hs.2.1 hs.2.2.1 le_rfl
    obtain ⟨h1,h2,_⟩ := incoming_bounds (by omega : 3 ≤ i+1)
    have hh := height_mono h1 (h2.trans hy)
    rw [height_power hs.2.1.one_lt (by omega)] at hh
    have := height_mono hs.2.1.one_lt (joint_le_incoming hi)
    rw [(climb_spec hi hg).2.2.2]
    linarith
  exact (not_lt.mp hg).trans (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l)))

def Switch (i : ℕ) : Prop := incoming i < face (joint i) (a i)

lemma switch_shape (hi : 3 ≤ i) (hsw : Switch i) :
    joint i < joint (i-1) ∧ ∃ t ≥ 2, a i = joint (i-1) * (joint i * t) ∧
      joint i * t ≤ incoming i ∧ incoming i < joint (i-1) * t := by
  have hs := joint_spec (by omega : 2 ≤ i)
  obtain ⟨hr,hdr⟩ := entering hi
  have hne : joint i ≠ joint (i-1) := by
    intro he
    unfold Switch incoming at hsw
    rw [he] at hsw
    exact (lt_irrefl _) hsw
  obtain ⟨t,he⟩ := ((Nat.coprime_primes hr hs.2.1).mpr hne.symm).mul_dvd_of_dvd_of_dvd
    hdr hs.2.2.1
  rw [mul_assoc] at he
  have h1 : incoming i = max (joint (i-1)) (joint i * t) := by
    unfold incoming
    rw [he,face_mul hr.pos]
  have h2 : incoming i < joint (i-1) * t := by
    unfold Switch at hsw
    rw [he,mul_left_comm,face_mul hs.2.1.pos] at hsw
    exact (lt_max_iff.mp hsw).resolve_left (joint_le_incoming hi).not_gt
  have h3 : joint i * t ≤ incoming i := by rw [h1]; exact le_max_right _ _
  have h4 : joint (i-1) ≤ incoming i := by rw [h1]; exact le_max_left _ _
  exact ⟨Nat.lt_of_mul_lt_mul_right (h3.trans_lt h2),t,
    Nat.lt_of_mul_lt_mul_left (by simpa only [mul_one] using h4.trans_lt h2 :
      joint (i-1)*1 < joint (i-1)*t),he,h3,h2⟩


def Turn (l p i : ℕ) : Prop :=
  3 ≤ i ∧ 0 < climb i ∧ Switch i ∧ joint i = p ∧
  p^(2*l) < a (i+1)^(l-1) ∧ (a i).minFac^3 < a (i+1) ∧
  ∃ t ≥ 2, p < joint (i-1) ∧ a i = joint (i-1) * (p*t) ∧
    p^2*t < a (i+1) ∧ a (i+1) ≤ t^l

lemma turn_of_switch (hr : Regime l B) (hi : 3 ≤ i) (hg : 0 < climb i)
    (hsw : Switch i) (hb : B^l < joint i) : Turn l (joint i) i := by
  obtain ⟨hl,hB,hc,_⟩ := hr
  have hs := joint_spec (by omega : 2 ≤ i)
  obtain ⟨hlt,he,h2,_⟩ := climb_spec hi hg
  obtain ⟨hrp,t,ht,ha,ht',_⟩ := switch_shape hi hsw
  have hy : joint i^2*t < a (i+1) := by
    rw [he,pow_two,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (ht'.trans_lt hlt) hs.2.1.pos
  have hd : t ∣ a i := by
    rw [ha]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have htp := Nat.minFac_prime (by omega : t ≠ 1)
  have htd := (Nat.minFac_dvd _).trans hd
  have htl := Nat.minFac_le (by omega : 0 < t)
  have hb' : B < t := by
    by_contra! hle
    have hy' := (hc B le_rfl).2 _ hs.1 _ htp htd (htl.trans hle)
    exact (hb.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) _)).not_ge (h2.le.trans hy')
  have hty := (hc t hb'.le).2 _ hs.1 _ htp htd htl
  have hmi := Nat.minFac_le_of_dvd hs.2.1.two_le hs.2.2.1
  have hmt := (Nat.minFac_le_of_dvd htp.two_le htd).trans htl
  refine ⟨hi,hg,hsw,rfl,?_,?_,t,ht,hrp,ha,hy,hty⟩
  · have hpow := Nat.pow_lt_pow_left hy (by omega : l ≠ 0)
    rw [mul_pow,← pow_mul] at hpow
    apply Nat.lt_of_mul_lt_mul_right (a := a (i+1))
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    exact (Nat.mul_le_mul_left _ hty).trans_lt hpow
  rw [show (3:ℕ) = 2+1 by decide,pow_succ]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hmi _) hmt).trans_lt hy


