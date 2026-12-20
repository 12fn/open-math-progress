import Defs
namespace Plane
open Complex
open scoped ComplexConjugate

def turn (w : ℂ) (v : V5) : V5 :=
  ![v 0, w*v 1, w*v 2, w^2*v 3, w*v 4, w*v 5, w^2*v 6, w^2*v 7, v 8, v 9]

theorem turn_simple {w : ℂ} (hw : w^3 = 1) {v : V5} (hv : simple5 v) :
    simple5 (turn w v) := by
  obtain ⟨hp,h1,h2,h3⟩ := hv
  simp only [simple5, turn, Matrix.cons_val]
  refine ⟨hp,?_,?_,?_⟩
  · linear_combination w^2 * h1
  · linear_combination h2 + (v 3 * v 4 - v 1 * v 6) * hw
  · linear_combination h3 + (v 3 * v 5 - v 2 * v 6) * hw

theorem turn_ip (w z : ℂ) (u v : V5) :
    prod5 (turn w u) (turn z v) =
    B0 u v + (conj w*z) * B1 u v + (conj w*z)^2 * B2 u v := by
  simp [prod5,turn,B0,B1,B2,Matrix.cons_val]
  ring

noncomputable def phase (s : ℝ) : Fin 3 → ℂ := ![1,⟨-1/2,s/2⟩,⟨-1/2,-s/2⟩]

theorem roots {s : ℝ} (hs : s^2 = 3) (i : Fin 3) : phase s i ^ 3 = 1 := by
  fin_cases i <;> apply Complex.ext <;>
    simp [phase, Matrix.cons_val, pow_succ, mul_re, mul_im] <;>
    ring_nf <;> nlinarith [show s^3 = 3*s by rw [pow_succ, hs]]

theorem phase_self {s : ℝ} (hs : s^2 = 3) (i : Fin 3) :
    conj (phase s i) * phase s i = 1 := by
  fin_cases i <;> apply Complex.ext <;>
    simp [phase, Matrix.cons_val, mul_re, mul_im] <;> nlinarith

theorem phase_other {s : ℝ} (hs : s^2 = 3) (i j : Fin 3) (hne : i ≠ j) :
    conj (phase s i)*phase s j = (⟨-1/2,s/2⟩:ℂ) ∨
    conj (phase s i)*phase s j = (⟨-1/2,-s/2⟩:ℂ) := by
  fin_cases i <;> fin_cases j <;> try exact False.elim (hne rfl)
  all_goals
    first
    | left; apply Complex.ext <;> simp [phase, Matrix.cons_val,mul_re,mul_im] <;> nlinarith
    | right; apply Complex.ext <;> simp [phase, Matrix.cons_val,mul_re,mul_im] <;> nlinarith

theorem diagonal (s : ℝ) (j : Fin 4) :
    (h 0 s j j : ℂ) + 1 * h 1 s j j + 1^2 * h 2 s j j = ((2 + t s : ℝ):ℂ) := by
  by_cases hj : j = 0 <;> simp +decide [h,hj,t,Matrix.cons_val] <;> ring

theorem cross (s : ℝ) (j k : Fin 4) (hj : j ≠ k) :
    normSq ((h 0 s j k : ℂ) + 1 * h 1 s j k + 1^2 * h 2 s j k) = c s ^ 2 := by
  by_cases h0 : j = 0 <;> by_cases h1 : k = 0
  · exact False.elim (hj (h0.trans h1.symm))
  all_goals simp +decide [h, hj, h0, h1, c,Matrix.cons_val,
    Complex.normSq_apply]; ring

theorem other (s : ℝ) (hs : s^2 = 3) (d : ℂ)
    (hd : d = ⟨-1/2,s/2⟩ ∨ d = ⟨-1/2,-s/2⟩) (j k : Fin 4) :
    normSq ((h 0 s j k : ℂ) + d * h 1 s j k + d^2 * h 2 s j k) = c s ^ 2 := by
  have root : d^2 = -1-d := by
    rcases hd with rfl|rfl <;> apply Complex.ext <;>
      simp [pow_two, mul_re,mul_im] <;> nlinarith
  have nad : normSq ((1:ℂ)+2*d) = 3 := by
    rcases hd with rfl|rfl <;> norm_num [Complex.normSq_apply,mul_re,mul_im] <;> nlinarith
  rw [root]
  by_cases hj : j = 0
  · by_cases hk : k = 0
    · subst j k
      have e : (h 0 s 0 0 : ℂ) + d * h 1 s 0 0 + (-1-d) * h 2 s 0 0 = -(c s:ℂ) := by
        simp +decide [h,t,c]; ring
      rw [e, normSq_neg, normSq_ofReal, pow_two]
    · subst j
      simp +decide [h,hk,pow_two]
  · by_cases hk : k = 0
    · subst k
      simp +decide [h,hj,pow_two]
    · have e : (h 0 s j k : ℂ) + d * h 1 s j k + (-1-d) * h 2 s j k =
          ((t s / 3 : ℝ):ℂ) * (1+2*d) := by
        simp +decide [h,hj,hk,t,Matrix.cons_val]
        ring
      rw [e, map_mul, normSq_ofReal, nad]
      unfold t c
      linear_combination -hs/6

theorem orbit {s : ℝ} (hs : s^2 = 3) {Z : Fin 4 → V5} (hz : Model s Z) :
    Code simple5 prod5 (fun q : Fin 3 × Fin 4 => turn (phase s q.1) (Z q.2))
      (2+t s) (c s) := by
  obtain ⟨simpZ,h0,h1,h2⟩ := hz
  refine ⟨fun q => turn_simple (roots hs _) (simpZ _), ?_, ?_⟩
  · rintro ⟨i,j⟩
    rw [turn_ip,phase_self hs,h0,h1,h2]
    exact diagonal s j
  · rintro ⟨i,j⟩ ⟨l,k⟩ hne
    rw [turn_ip,h0,h1,h2]
    by_cases he : i = l
    · subst l
      rw [phase_self hs]
      exact cross s j k (fun e => hne (Prod.ext rfl e))
    · exact other s hs _ (phase_other hs i l he) j k
end Plane
