import Sweeps
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ}

structure SweepMark (H₁ : ℕ → ℕ) (X u j i : ℕ) : Prop where
  rise : RiseAt joint (H₁^[j] X) u i
  lo : H₁^[j] X < joint (i+1)
  hi : joint (i+1) ≤ H₁^[j+1] X
  shoulder : Shoulder joint (H₁^[j] X) (joint (i+1))

structure Row (H₁ : ℕ → ℕ) (X Y n t u : ℕ) (f : ℕ → ℕ) : Prop extends Sweep X Y t u where
  marks : ∀ j < n, SweepMark H₁ X u j (f j)

lemma Ramp.iter_mono (w : Ramp joint H₁ B) (X : ℕ) :
    Monotone (fun j => H₁^[j] X) :=
  monotone_nat_of_le_succ fun j => by rw [Function.iterate_succ_apply']; exact w.grows _

lemma Sweep.row (h : Sweep X Y t u) (w : Ramp joint H₁ B)
    (hx : B ≤ X) (hy : H₁^[n] X ≤ Y) : ∃ f, Row H₁ X Y n t u f := by
  have hex (j : ℕ) (hj : j < n) : ∃ i, SweepMark H₁ X u j i := by
    have hs := h.start
    have hl := h.lt
    have hh : H₁ (H₁^[j] X) < joint u := by
      rw [← Function.iterate_succ_apply' H₁ j X]
      exact ((w.iter_mono X hj).trans hy).trans_lt h.high
    obtain ⟨i,hi,h1,h2,h3⟩ := w.rise_shoulder (hx.trans (w.iter_le X j)) (by omega : 2 ≤ u) hh
    exact ⟨i,hi,h1,by rw [Function.iterate_succ_apply']; exact h2,h3⟩
  choose! f hf using hex
  exact ⟨f,h,hf⟩

lemma Row.where_mark (h : Row H₁ X Y n t u f) (w : Ramp joint H₁ B)
    (hj : j < n) : t ≤ f j ∧ f j < u :=
  h.toSweep.between (w.iter_le X j) (h.marks j hj).rise

lemma Row.order (h : Row H₁ X Y n t u f) (w : Ramp joint H₁ B)
    (hjk : j < k) (hk : k < n) : f j < f k := by
  have h1 := h.marks j (hjk.trans hk)
  have h2 := h.marks k hk
  have hh := h1.hi.trans (w.iter_mono X hjk)
  by_contra! hn
  exact hh.not_gt (h2.rise.2.2.2.1 _ (Nat.lt_succ_of_le hn) h1.rise.2.1)

lemma Row.distinct (h : Row H₁ X Y n t u f) (h' : Row H₁ X Y n v x g)
    (w : Ramp joint H₁ B) (hsep : u < v)
    (hj : j < n) (hk : k < n) : joint (f j+1) ≠ joint (g k+1) := by
  have h1 := h.marks j hj
  have h2 := h'.marks k hk
  rcases lt_trichotomy j k with hl|rfl|hl
  · exact ((h1.hi.trans (w.iter_mono X hl)).trans_lt h2.lo).ne
  · intro he
    obtain ⟨z,hl,hz,hq,hgt⟩ := h1.rise.2.2.2.2.2
    have hs := w.common z (by have := h1.rise.1; omega)
    rw [hq] at hs
    have hev := h2.rise.2.2.2.2.1
    rw [← he] at hev
    have hgt' := h'.where_mark w hj
    have hd : joint (f j+1) ∣ a (g j+1) := by rw [hev]; exact dvd_mul_left _ _
    have hh := later_ge hs.1 (by omega : z+1 ≤ g j+1) hs.2.1 hs.2.2.1 hd
    apply hgt.not_ge
    rw [hev,mul_comm] at hh
    exact hh.trans (Nat.mul_le_mul_left _ h2.rise.2.2.1)
  exact ((h2.hi.trans (w.iter_mono X hl)).trans_lt h1.lo).ne'

#print axioms Row.distinct


def GoodCenter (A R₁ U u i : ℕ) : Prop :=
  A < joint i ∧ joint i ≤ U ∧ U < joint (i+1) ∧
  a (i+1) = joint i * joint (i+1) ∧
  ∃ z, i < z ∧ z < u ∧ joint z = joint (i+1) ∧ joint z ≠ joint (z+1) ∧
    U < joint (z+1) ∧ joint (z+1) ≤ R₁ ∧ a (z+1) = joint z * joint (z+1) ∧
    ∀ c ≥ 2, c ≤ joint (z+1) → (joint z*c-32).Prime → A < c ∧ c.Prime

lemma GoodCenter.cut (h : GoodCenter A R₁ U u i) (hi : 2 ≤ i) :
    PureCut A R₁ U (joint (i+1)) := by
  obtain ⟨h1,h2,h3,he,z,hiz,_,hz,hne,hr,hr',he',ht⟩ := h
  refine ⟨(joint_spec (Nat.le_succ_of_le hi)).2.1,joint i,joint (z+1),h1,h2,hr,hr',
    (h2.trans_lt h3).ne,?_,(joint_spec hi).2.1,(joint_spec (by omega : 2 ≤ z+1)).2.1,?_,?_,?_⟩
  · rwa [← hz,ne_comm]
  · rw [mul_comm,← he]; exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
  · rw [← hz,← he']; exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos z))
  rwa [← hz]

lemma SweepBand.chosen (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ U, F U ^ e ≤ U^(e+1)) (hs : Sweep X Y t u)
    (hlo : X ≤ U) (hr : RiseAt joint U u i)
    (hh : joint (i+1) ≤ Y)
    (hno : joint (i+1) ∉ badPrimes F A X Y R₁) :
    GoodCenter A R₁ U u i := by
  obtain ⟨hc,ha,hx,hy⟩ := h.ax w
  have hi := hr.1
  have hiu := hr.2.1
  have hlt : i+1 < u := by
    have hgt := hs.high
    by_contra! hle
    rw [show u = i+1 by omega] at hgt
    omega
  have hu := hr.2.2.2.1 (i+1) (Nat.lt_succ_self _) hiu
  have hix := hlo.trans_lt hu
  have hq : (joint (i+1)).Prime := (joint_spec (Nat.le_succ_of_le hi)).2.1
  have ho : ¬Stained joint F A R₁ (joint (i+1)) :=
    fun hs => hno (mem_badPrimes.mpr ⟨hix,hh,hq,hs⟩)
  have hgood (c : ℕ) (h2 : 2 ≤ c) (hle : c ≤ R₁) (hex : ∃ j ≥ 1, a j = joint (i+1)*c) :
      A < c ∧ c.Prime := by
    have hx' := h.lower
    have hv : F (F A) ≤ joint (i+1)-1 := by omega
    exact w.entire he hp h.base h.narrow hv
      (Y := joint (i+1)) (fun p hl hu _ => by rwa [show p = joint (i+1) by omega])
      _ hq (by omega) le_rfl c h2 hle hex
  have hpr := (joint_spec hi).2.1
  have hle := hr.2.2.1.trans (hu.le.trans (hh.trans hy))
  have hs' := hgood (joint i) hpr.two_le hle ⟨i+1,by omega,by rw [hr.2.2.2.2.1,mul_comm]⟩
  refine ⟨hs'.1,hr.2.2.1,hu,hr.2.2.2.2.1,?_⟩
  obtain ⟨z,hiz,hzu,hz,hfinal⟩ := final_before (P := fun z => joint z = joint (i+1)) rfl hlt
  have hne : joint z ≠ joint (z+1) := by
    rw [hz]
    intro heq
    rcases (show z+1 ≤ u from hzu).eq_or_lt with heq'|hl
    · rw [heq'] at heq
      exact hs.high.not_ge (heq ▸ hh)
    exact hfinal _ (Nat.lt_succ_self _) hl heq.symm
  have ht := hs.between hlo hr
  have hz2 : 2 ≤ z := by omega
  have hprod := (h.simple w he hp hs (by omega : t < z) hzu).product ⟨hz2,hne⟩
  have hzb := w.bound Y (by omega) z hz2 _ (joint_spec hz2).2.1 (joint_spec hz2).2.2.1 (hz.symm ▸ hh)
  rw [hprod] at hzb
  have hzR := (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hzb)).trans h.ceiling
  refine ⟨z,hiz,hzu,hz,hne,hr.2.2.2.1 _ (by omega) hzu,hzR,hprod,?_⟩
  intro c h2 hle' hpr'
  have h0 : joint z*c-32+32 = joint z*c := by have := hpr'.two_le; omega
  obtain ⟨j,hj,he'⟩ := saturated_incl hz2 (joint_spec hz2).2.1 (joint_spec hz2).2.2.1 hpr'
    (by rw [h0]; exact dvd_mul_right _ _) (by rw [h0,hprod]; exact Nat.mul_le_mul_left _ hle')
  apply hgood _ h2 (hle'.trans hzR)
  exact ⟨j,hj,by rw [← hz]; exact he'.trans h0⟩

#print axioms SweepBand.chosen

