import RunHeight
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def TallChange (m i : ℕ) : Prop :=
  joint i ≠ joint (i+1) ∧ (joint i)^(2*m+1) < a (i+1)^m

lemma run_cofactor (hp : p.Prime) (he : y = p*c)
    (hy : y^m ≤ p^(2*m+1)) : c^m ≤ p^(m+1) := by
  rw [he,mul_pow,show 2*m+1 = m+(m+1) by omega,pow_add] at hy
  exact Nat.le_of_mul_le_mul_left hy (pow_pos hp.pos _)

lemma factor_power (hr : Regime l B) (hi : 2 ≤ i) (ht : 2 ≤ t)
    (hd : t ∣ a i) (hh : B^l < a (i+1)) : a (i+1) ≤ t^l := by
  have hp := Nat.minFac_prime (by omega : t ≠ 1)
  have hd' := (Nat.minFac_dvd _).trans hd
  have ht' := Nat.minFac_le (by omega : 0 < t)
  have hb : B ≤ t := le_of_not_gt (fun h =>
    hh.not_ge ((hr.2.2.1 B le_rfl).2 _ hi _ hp hd' (ht'.trans h.le)))
  exact (hr.2.2.1 t hb).2 _ hi _ hp hd' ht'

lemma rise_low_exit (hr : Regime l B) (hm : 4*l ≤ m) (h : RunRise l i)
    (hb : B^l < joint i) (hy : ¬TallChange m i) :
    a (i+1) = joint i * joint (i+1) ∧
      joint (i+1)^m ≤ joint i^(m+1) ∧ joint (i+1) < joint i^2 := by
  have hl := hr.1
  have hi := h.index
  have hup := h.up
  let p := joint i
  let r := joint (i+1)
  have hp := (joint_spec hi).2.1
  have hs := joint_spec (by omega : 2 ≤ i+1)
  have hle : a (i+1)^m ≤ p^(2*m+1) := le_of_not_gt (fun ht => hy ⟨hup.ne,ht⟩)
  obtain ⟨t,ht⟩ := h.products.1
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have ht1 : 0 < t := by
    by_contra! hh
    rw [show t = 0 by omega,mul_zero] at ht
    omega
  rw [mul_assoc] at ht
  have hpow := run_cofactor hp ht hle
  have hrm : r^m ≤ p^(m+1) :=
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ ht1) _).trans hpow
  have hr2 : r < p^2 := by
    by_contra! hge
    have hlow := (Nat.pow_le_pow_left hge _).trans hrm
    rw [← pow_mul] at hlow
    exact (Nat.pow_lt_pow_right hp.one_lt (by omega : m+1 < 2*m)).not_ge hlow
  refine ⟨?_,hrm,hr2⟩
  suffices t = 1 by rwa [this,mul_one] at ht
  by_contra hne
  have hn := (a_odd_and_ge_35 (by omega : 2 ≤ i+1+1)).2
  have hrn := Nat.le_of_dvd (by omega : 0 < a (i+1+1)) hs.2.2.2
  have hd : t ∣ a (i+1) := by rw [ht]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hpt := (hup.trans_le hrn).trans_le
    (factor_power hr hs.1 (by omega : 2 ≤ t) hd ((hb.trans hup).trans_le hrn))
  rw [mul_pow,pow_succ] at hpow
  exact (Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hup.le m)
    (hpt.trans_le (Nat.pow_le_pow_right ht1 (by omega))) (pow_pos hs.2.1.pos _)).not_ge hpow



lemma entry_multiplicity (_hl : 2 ≤ l) (hm : 4*l ≤ m)
    (hp : p.Prime) (hpr : r^m ≤ p^(m+1)) (hrp : r < p^2)
    (hqr : q < r) (ht : 2 ≤ t) (hpt : p ≤ t^l)
    (hpow : (p*t)^m ≤ q^(m+1)) : False := by
  have ht' : p^3 ≤ t^m := by
    apply (Nat.pow_le_pow_left hpt 3).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hq : q^(m+1) < (p*t)^m := by
    rw [pow_succ q,mul_pow]
    have hq1 := (Nat.pow_le_pow_left hqr.le _).trans hpr
    apply (Nat.mul_lt_mul_of_le_of_lt hq1 (hqr.trans hrp) (pow_pos hp.pos _)).trans_le
    rw [← pow_add,show m+1+2 = m+3 by omega,pow_add]
    exact Nat.mul_le_mul_left _ ht'
  exact hq.not_ge hpow

lemma rise_low_entry (hr : Regime l B) (hm : 4*l ≤ m) (h : RunRise l i)
    (hb : B^l < joint i) (hy : ¬TallChange m i) (hx : ¬TallChange m (backIndex i)) :
    a (backIndex i+1) = priorPrime i * joint i := by
  obtain ⟨hq,hp,hne,_⟩ := back_pair h.index h.late
  have hjoin := (back_range h.index h.late).2.2 _ (Nat.lt_succ_self _) (back_lt
    ((by decide : 0 < 2).trans_le h.index))
  obtain ⟨_,hrm,hrp⟩ := rise_low_exit hr hm h hb hy
  obtain ⟨t,he⟩ := h.products.2
  have hpos := (a_odd_and_ge_35 hp.1).2
  have ht1 : 0 < t := by
    by_contra! hh
    rw [show t = 0 by omega,mul_zero] at he
    omega
  have hn : joint (backIndex i) ≠ joint (backIndex i+1) := by rw [hjoin]; exact hne
  have hle : a (backIndex i+1)^m ≤ priorPrime i^(2*m+1) :=
    le_of_not_gt (fun ht => hx ⟨hn,ht⟩)
  rw [mul_assoc] at he
  suffices t = 1 by rwa [this,mul_one] at he
  by_contra hnt
  have hh := (a_odd_and_ge_35 (Nat.le_succ_of_le hp.1)).2
  have hpa := Nat.le_of_dvd ((by decide : 0 < 35).trans_le hh) hp.2.2.2
  have hdt : t ∣ a (backIndex i+1) := by rw [he]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hpt := hpa.trans (factor_power hr hp.1 (by omega : 2 ≤ t) hdt (hb.trans_le hpa))
  exact entry_multiplicity hr.1 hm hp.2.1 hrm hrp h.top (by omega) hpt
    (run_cofactor hq.2.1 he hle)

