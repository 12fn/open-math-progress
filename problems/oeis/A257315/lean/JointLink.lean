import LongRun
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

structure JointLink (l b X p r v w : ℕ) : Prop where
  source : p.Prime
  target : r.Prime
  ne : p ≠ r
  src : X^l < p
  dst : X^l < r
  first : (v-32).Prime
  second : (w-32).Prime
  diff : v ≠ w
  prod : p*r ∣ v
  dvd : r ∣ w
  least : r = (Nat.gcd v w).minFac
  bound : v ≤ p^l
  upper : w ≤ p^l
  clear : ClearTo b p v
  factors : ∀ s : ℕ, s.Prime → s ∣ v → X < s ∧ w ≤ s^l ∧ ClearTo b s w

lemma JHigh.link (h : JHigh (X^l) i) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) :
    JointLink l b X (joint i) (joint (i+1)) (a (i+1)) (a (i+2)) := by
  have hi := h.1.1
  have hp := joint_spec hi
  have hq := joint_spec (Nat.le_succ_of_le hi)
  have hl := hr.1
  have hle := Nat.le_self_pow (by omega : l ≠ 0) X
  have hgt := hle.trans_lt h.2.1
  have hc := (hr.2.2.1 _ (hx.trans hgt.le)).2
  have ha := (a_odd_and_ge_35 hi).2
  have hpD := hd.trans_lt hgt
  have h1 := hpD.trans_le (Nat.le_of_dvd (by omega) hp.2.2.1)
  have h2 := hpD.trans_le (Nat.le_of_dvd
    ((by decide : 0 < 35).trans_le (a_odd_and_ge_35 hq.1).2) hp.2.2.2)
  have h3 := h.2.2.trans_le (Nat.le_of_dvd
    ((by decide : 0 < 35).trans_le (a_odd_and_ge_35 (Nat.le_succ_of_le hq.1)).2) hq.2.2.2)
  refine ⟨hp.2.1,hq.2.1,h.1.2,h.2.1,h.2.2,
    sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)),
    sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos (i+1))),
    a_ne_of_lt (Nat.succ_pos i) (Nat.lt_succ_self _),h.1.product,hq.2.2.2,rfl,
    hc _ hi _ hp.2.1 hp.2.2.1 le_rfl,hc _ hq.1 _ hp.2.1 hp.2.2.2 le_rfl,
    hs.2 _ hi h1 _ hp.2.1 hp.2.2.1,fun s hsp hsd => ?_⟩
  have hgt' : X < s := lt_of_not_ge fun hle' =>
    h3.not_ge ((hr.2.2.1 X hx).2 _ hq.1 _ hsp hsd hle')
  exact ⟨hgt',(hr.2.2.1 _ (hx.trans hgt'.le)).2 _ hq.1 _ hsp hsd le_rfl,
    hs.2 _ hq.1 h2 _ hsp hsd⟩

variable {w v' w' : ℕ}

lemma JointLink.extra (h : JointLink l b X p r v w) (hne : v ≠ p*r) :
    p*r*X < v := by
  obtain ⟨t,ht⟩ := h.prod
  have hne' : t ≠ 1 := fun he => hne (by rw [ht,he,mul_one])
  have hv := h.first.two_le
  have ht' : 0 < t := Nat.pos_of_ne_zero (by intro hh; rw [ht,hh,mul_zero] at hv; omega)
  have htm := (h.factors t.minFac (Nat.minFac_prime hne') ((Nat.minFac_dvd t).trans
    (by rw [ht]; exact dvd_mul_left _ _))).1
  rw [ht]
  exact Nat.mul_lt_mul_of_pos_left (htm.trans_le (Nat.minFac_le ht'))
    (Nat.mul_pos h.source.pos h.target.pos)

structure JointOrder (p v w v' w' : ℕ) : Prop where
  ne : v ≠ v'
  first : p ∣ v' → v < v'
  second : p ∣ w' → v < w'
  after : ∀ s : ℕ, s.Prime → s ∣ v →
    (s ∣ v' → w ≤ v') ∧ (s ∣ w' → w < w')

lemma joint_order (hi : 2 ≤ i) (hij : i < j) :
    JointOrder (joint i) (a (i+1)) (a (i+2)) (a (j+1)) (a (j+2)) := by
  have hp := joint_spec hi
  have hne := a_ne_of_lt (Nat.succ_pos i) (by omega : i+1 < j+1)
  refine ⟨hne,fun h => (later_ge hi (by omega) hp.2.1 hp.2.2.1 h).lt_of_ne hne,
    fun h => (later_ge hi (by omega) hp.2.1 hp.2.2.1 h).lt_of_ne
      (a_ne_of_lt (Nat.succ_pos i) (by omega)),fun s hs hd => ?_⟩
  exact ⟨fun h => later_ge (by omega : 2 ≤ i+1) (by omega) hs hd h,
    fun h => (later_ge (by omega : 2 ≤ i+1) (by omega) hs hd h).lt_of_ne
      (a_ne_of_lt (by omega : 1 ≤ i+2) (by omega))⟩

#print axioms JHigh.link
#print axioms joint_order
