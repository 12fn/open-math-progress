import FilterActive
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def EvenFactors (m t p c : ℕ) : Prop :=
  ∀ s : ℕ, s.Prime → s ∣ c → (t+2:ℝ)*lg s ≤ m*lg (p*c)

def LinkFactor (l m t p s : ℕ) : Prop :=
  p < s^(4*l) ∧ s ≤ p^l ∧ ActiveAt m (t+1) s

structure Retained (l m t p : ℕ) : Prop where
  prime : p.Prime
  current : ActiveAt m t p
  nofall : ClearFall m t p
  ceil : t ≤ l*m
  floor : 2*m ≤ t+1
  size : l ≤ m

lemma Retained.half (h : Retained l m t p) (hc : Tested m t p c)
    (hi : 4 ≤ i) (he : a i = p*c) :
    (t+1:ℝ)*lg (p*c) < 2*(t+2:ℝ)*lg (a (i+1)) := by
  have hb := lg_le (capped_pos (by omega : 3 ≤ i+1)) (capped_bounds (by omega)).2
  rw [lg_pow] at hb
  norm_num at hb
  linarith [h.nofall c hc i hi he,
    mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ t+2)]

lemma Retained.factor_range (h : Retained l m t p) (hr : Regime l B)
    (hb : B^(4*l) < p) (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p*c)
    (hs : s.Prime) (hd : s ∣ c) : p < s^(4*l) ∧ s ≤ p^l := by
  have hl := hr.1
  have h2 := hc.1
  have hpl := lg_pos h.prime.one_lt
  have hpc := lg_prod h.prime.pos (by omega : 0 < c)
  have hnext := h.half hc hi he
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hly := lg_pos (by omega : 1 < a (i+1))
  have hle : lg p < 4*lg (a (i+1)) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ t+1)
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hly.le,
      mul_lt_mul_of_pos_left (by linarith [lg_pos hc.1] : lg p < lg (p*c))
        (by positivity : (0:ℝ) < t+1)]
  have hcontrol := hr.at_divisor (by omega : 2 ≤ i) hs.two_le
    (hd.trans (by rw [he]; exact dvd_mul_left _ _))
  have hgt : p < (max B s)^(4*l) := by
    have hg := lg_le (by omega : 0 < a (i+1)) hcontrol
    rw [lg_pow] at hg
    apply lt_of_lg (pow_pos (by have := hs.pos; omega) _)
    rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  refine ⟨?_,(Nat.le_of_dvd (by omega : 0 < c) hd).trans
    ((Nat.le_mul_of_pos_left _ h.prime.pos).trans (hc.bound (by have := h.size; omega)
      h.ceil h.prime))⟩
  rcases le_total B s with hl|hl
  · rwa [max_eq_right hl] at hgt
  rw [max_eq_left hl] at hgt
  omega

lemma Retained.partial (h : Retained l m t p) (hr : Regime l B)
    (hb : B^(4*l) < p) (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p*c)
    (hs : s.Prime) (hd : s ∣ c) (hsmall : 2*(t+2:ℝ)*lg s ≤ m*lg (p*c)) :
    LinkFactor l m t p s := by
  obtain ⟨hlo,hhi⟩ := h.factor_range hr hb hc hi he hs hd
  refine ⟨hlo,hhi,hs,i,by omega,hd.trans (by rw [he]; exact dvd_mul_left _ _),?_⟩
  push_cast
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*(t+2))
  linarith [mul_le_mul_of_nonneg_left hsmall (by positivity : (0:ℝ) ≤ t+1),
    mul_le_mul_of_nonneg_left (h.half hc hi he).le (Nat.cast_nonneg (α := ℝ) m)]


lemma Retained.smooth_rise (h : Retained l m t p) (hc : Tested m t p c)
    (hi : 4 ≤ i) (he : a i = p*c) (hf : EvenFactors m t p c) (hne : a (i+1) ≠ p) :
    (t+1:ℝ)*lg (p*c) < (t+2:ℝ)*lg (a (i+1)) := by
  by_cases hu : (a (i+1)).Prime
  · have hd := (prime_neighbors (by omega : 3 ≤ i+1) hu).1
    rw [Nat.add_sub_cancel,he] at hd
    have hd' := (hu.dvd_mul.mp hd).resolve_left (fun hh =>
      hne ((Nat.prime_dvd_prime_iff_eq hu h.prime).mp hh))
    have hfloor : 2*(m:ℝ) ≤ t+1 := by exact_mod_cast h.floor
    have hpos := lg_pos (by have := hc.positive; omega : 1 < p*c)
    exfalso
    linarith [hf _ hu hd',mul_le_mul_of_nonneg_right hfloor hpos.le,h.half hc hi he]
  have h' := h.nofall c hc i hi he
  rwa [capped_eq hu] at h'

lemma Retained.all_links (h : Retained l m t p) (hr : Regime l B)
    (hb : B^(4*l) < p) (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p*c)
    (hf : EvenFactors m t p c) (hne : a (i+1) ≠ p)
    (hs : s.Prime) (hd : s ∣ c) : LinkFactor l m t p s := by
  obtain ⟨hlo,hhi⟩ := h.factor_range hr hb hc hi he hs hd
  refine ⟨hlo,hhi,hs,i,by omega,hd.trans (by rw [he]; exact dvd_mul_left _ _),?_⟩
  push_cast
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < t+2)
  linarith [mul_le_mul_of_nonneg_left (hf _ hs hd) (by positivity : (0:ℝ) ≤ t+1),
    mul_le_mul_of_nonneg_left (h.smooth_rise hc hi he hf hne).le (Nat.cast_nonneg (α := ℝ) m)]

lemma Retained.entered (h : Retained l m t p) (hr : Regime l B)
    (hb : B^(4*l) < p) (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p*c)
    (hf : EvenFactors m t p c) (hnext : a (i+1) = p) :
    (p-32).Prime ∧ ∃ s, s ∣ c ∧ LinkFactor l m t p s := by
  have hB := hr.2.1
  have hl := hr.1
  have hp := (Nat.pow_le_pow_right (by omega : 0 < B) (show l ≤ 4*l by omega)).trans_lt hb
  obtain ⟨s,_,hs,hd,_,j,hj,hje⟩ := entered_before hB hp
    (hB.trans_lt ((hr.2.2.1 B le_rfl).1.trans_lt hp)) (fun x hx => (hr.2.2.1 _ hx).2)
    h.prime hnext (by omega : 1 ≤ i) (by omega) hc.1 he
  obtain ⟨hlo,hhi⟩ := h.factor_range hr hb hc hi he hs hd
  refine ⟨by rw [← hnext]; exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _)),
    s,hd,hlo,hhi,hs,j,hj.1,hj.2.2.1,?_⟩
  rw [hje,Nat.cast_add,Nat.cast_one]
  linarith [hf _ hs hd,lg_pos hs.one_lt]

#print axioms Retained.entered


lemma ActiveAt.gap (h : ActiveAt m t p) (hs : Sealed b D)
    (hb : D < p) (hm : 1 ≤ m) : GapThrough b p t m := by
  obtain ⟨hp,i,hi,hd,hh⟩ := h
  have hx := (a_odd_and_ge_35 hi).2
  have hclear := hs.2 i hi (hb.trans_le (Nat.le_of_dvd (by omega) hd)) p hp hd
  intro z hz hdz hsm
  have hlt := lt_of_not_ge (fun hle => hclear z hz hdz hle hsm)
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  apply lt_of_lg (pow_pos (by omega) _)
  rw [lg_pow,lg_pow]
  exact hh.trans_lt (mul_lt_mul_of_pos_left (lg_lt (by omega) hlt) (by positivity))

lemma Retained.gap (h : Retained l m t p) (hc : Tested m t p c)
    (hi : 4 ≤ i) (he : a i = p*c)
    (hs : Sealed b D) (hb : D < p) (hr : s.Prime) (hd : s ∣ c)
    (hz : z.Prime) (hdz : s ∣ z+32) (hsm : Small b (z+32)) :
    (p*c)^(t+1) < (z+32)^(2*(t+2)) := by
  have hle := hb.trans_le (Nat.le_mul_of_pos_right p (by have := hc.1; omega : 0 < c))
  have hclear := hs.2 i (by omega) (by rwa [he]) s hr
    (hd.trans (by rw [he]; exact dvd_mul_left _ _))
  have hlt := lt_of_not_ge (fun hle => hclear z hz hdz hle hsm)
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  apply lt_of_lg (pow_pos (by omega) _)
  rw [lg_pow,lg_pow]
  push_cast
  exact (h.half hc hi he).trans_le
    (mul_le_mul_of_nonneg_left (lg_le (by omega) hlt.le) (by positivity))

#print axioms Retained.gap
