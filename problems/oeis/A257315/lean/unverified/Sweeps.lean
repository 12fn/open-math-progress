import FiveBands
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}

structure Sweep (X Y t u : ℕ) : Prop where
  start : 2 ≤ t
  lt : t < u
  low : joint t ≤ X
  high : Y < joint u
  mid : ∀ j, t < j → j < u → X < joint j ∧ joint j ≤ Y

structure SweepAt (X Y i t u : ℕ) : Prop extends Sweep X Y t u where
  stop : u ≤ i
  tail : ∀ j, t < j → j ≤ i → X < joint j

lemma SweepBand.ax (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C) :
    C ≤ A ∧ A ≤ X ∧ X ≤ Y ∧ Y ≤ R₁ := by
  rw [← h.upper]
  exact ⟨(Nat.le_self_pow (by decide) _).trans h.base,
    ((w.grows A).trans (w.grows _)).trans h.lower,w.grows _,(w.grows _).trans (by rw [h.upper]; exact h.ceiling)⟩

lemma SweepBand.sweep (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (i : Falls joint F X) : ∃ t u, SweepAt X Y i.val t u := by
  obtain ⟨hc,ha,hx,_⟩ := h.ax w
  have h2 := w.initial.trans (hc.trans ha)
  have hgt := h.upper.symm.trans_lt i.property.2.1
  have hi : 2 < i.val := by
    have hi' := i.property.1
    rcases hi'.eq_or_lt with he|hl
    · rw [← he] at hgt; omega
    exact hl
  obtain ⟨t,ht,hti,hl,htail⟩ := final_before (P := fun j => joint j ≤ X) h2 hi
  have hs (j : ℕ) (hj : t < j) (hle : j ≤ i.val) : X < joint j := by
    rcases hle.eq_or_lt with rfl|h'
    · exact hx.trans_lt hgt
    exact lt_of_not_ge (htail j hj h')
  have hex : ∃ u, t < u ∧ Y < joint u := ⟨i.val,hti,hgt⟩
  obtain ⟨hu,hh⟩ := Nat.find_spec hex
  have hu' := Nat.find_min' hex (show t < i.val ∧ Y < joint i.val from ⟨hti,hgt⟩)
  refine ⟨t,Nat.find hex,⟨ht,hu,hl,hh,fun j hj hj' => ?_⟩,hu',hs⟩
  exact ⟨hs j hj (hj'.le.trans hu'),le_of_not_gt (fun hlt => hj'.not_ge
    (Nat.find_min' hex ⟨hj,hlt⟩))⟩

lemma SweepAt.separate (h : SweepAt X Y i t u) (h' : SweepAt X Y j v x)
    (hlo : joint (i+1) ≤ X) (hij : i < j) : u < v := by
  have hu := h.stop
  by_contra! hle
  exact (h'.tail (i+1) (by omega) hij).not_ge hlo

lemma Sweep.between (h : Sweep X Y t u) (hlo : X ≤ V)
    (hr : RiseAt joint V u i) : t ≤ i ∧ i < u := by
  refine ⟨le_of_not_gt (fun hl => ?_),hr.2.1⟩
  exact (hr.2.2.2.1 t hl h.lt.le).not_ge (h.low.trans hlo)

#print axioms SweepBand.sweep


lemma Sweep.above (h : Sweep X Y t u) (hxy : X ≤ Y) (hi : t < i) (hi' : i ≤ u) :
    X < joint i := by
  rcases hi'.eq_or_lt with rfl|hl
  · exact hxy.trans_lt h.high
  exact (h.mid i hi hl).1

def SimpleStep (A R₁ i : ℕ) : Prop :=
  a (i+1) = joint i ∨ ∃ c : ℕ, A < c ∧ c ≤ R₁ ∧ c.Prime ∧ a (i+1) = joint i*c

lemma SweepBand.simple (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ U, F U ^ e ≤ U^(e+1))
    (hs : Sweep X Y t u) (hi : t < i) (hi' : i < u) : SimpleStep A R₁ i := by
  obtain ⟨hc,ha,hx,_⟩ := h.ax w
  have ht := hs.start
  have hj := joint_spec (by omega : 2 ≤ i)
  obtain ⟨hlo,hup⟩ := hs.mid i hi hi'
  obtain ⟨c,hev⟩ := hj.2.2.2
  have h2 := (a_odd_and_ge_35 (Nat.le_succ_of_le hj.1)).2
  by_cases hc1 : c = 1
  · exact Or.inl (by rwa [hc1,mul_one] at hev)
  have hc2 : 2 ≤ c := by
    by_contra! hlt
    rw [show c = 0 by omega,mul_zero] at hev
    change 35 ≤ a (i+1) at h2
    omega
  have hle := w.bound Y (by omega) i hj.1 _ hj.2.1 hj.2.2.1 hup
  rw [hev] at hle
  have hcr := (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hle)).trans h.ceiling
  have hgood : A < c ∧ c.Prime := by
    by_contra hn
    have hh := w.composite_fall he hp h.base h.narrow hj.2.1
      (h.lower.trans_lt hlo) hj.1 hev hc2 hcr hn
    exact (hs.above hx (by omega : t < i+1) hi').not_ge (hh.2.trans ha)
  exact Or.inr ⟨c,hgood.1,hcr,hgood.2,hev⟩

lemma SimpleStep.product (h : SimpleStep A R₁ i) (hi : JChange i) :
    a (i+1) = joint i * joint (i+1) := by
  have hp := joint_spec hi.1
  have hq := joint_spec (Nat.le_succ_of_le hi.1)
  have hd := hq.2.2.1
  change joint (i+1) ∣ a (i+1) at hd
  rcases h with he | ⟨c,_,_,hc,he⟩
  · rw [he] at hd
    exact (hi.2 ((Nat.prime_dvd_prime_iff_eq hq.2.1 hp.2.1).mp hd).symm).elim
  rw [he] at hd
  have hcd := (hq.2.1.dvd_mul.mp hd).resolve_left
    (fun hh => hi.2 ((Nat.prime_dvd_prime_iff_eq hq.2.1 hp.2.1).mp hh).symm)
  rwa [(Nat.prime_dvd_prime_iff_eq hq.2.1 hc).mp hcd]

#print axioms SweepBand.simple

