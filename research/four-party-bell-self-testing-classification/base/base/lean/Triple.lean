import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/- Symmetric, separately affine expression in three phases. -/
namespace Bell
open Complex
noncomputable section

def tri (a b c d u v w : ℂ) :=
  a + b*(u+v+w) + c*(u*v+v*w+w*u) + d*u*v*w

private lemma line (A B : ℂ) (k : ℝ) :
    ‖A + ↑k*B‖^2 = ‖A‖^2 + k*(2*(A.re*B.re + A.im*B.im)) + k^2*‖B‖^2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im]
  ring

private lemma chord (A B : ℂ) (k : ℝ) :
    (2+k)*‖A + ↑(2:ℝ)*B‖^2 + (2-k)*‖A + ↑(-2:ℝ)*B‖^2 =
    4*‖A + ↑k*B‖^2 + 4*(4-k^2)*‖B‖^2 := by
  rw [line,line,line]
  ring

private lemma midpoint {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    ∃ (t : ℂ) (k : ℝ), ‖t‖ = 1 ∧ t*t = u*v ∧ u+v = ↑k*t ∧ k^2 < 4 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (u*v) (show 0 < 2 by decide)
  have ht1 : ‖t‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow, ht, norm_mul, hu, hv]
    norm_num
  have hc (a : ℂ) (ha : ‖a‖ = 1) : star a*a = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ha]
    norm_num
  rw [sq] at ht
  have h : (u+v)*star t = star ((u+v)*star t) := by
    rw [star_mul, star_add, star_star]
    calc
      _ = (u * (star t * t) * (star v * v) + v * (star t * t) * (star u * u))*star t := by
        rw [hc t ht1,hc v hv,hc u hu]; ring
      _ = (t * (star u + star v)) * (star t * t) * (star t * t) := by
        linear_combination (t*(star t)^2*(star v+star u)) * (-ht)
      _ = _ := by rw [hc t ht1]; ring
  let k := ((u+v)*star t).re
  have hk : (k:ℂ) = (u+v)*star t := by
    have hh := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at hh
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im, Complex.star_def]; linarith
  have he : u+v = ↑k*t := by rw [hk,mul_assoc,hc t ht1,mul_one]
  refine ⟨t,k,ht1,ht,he,?_⟩
  have aux := parallelogram_law_with_norm ℝ u v
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, ht1, mul_one, sq_abs, hu, hv] at aux
  nlinarith [norm_sub_pos_iff.mpr hne]

private lemma pair (a b c d u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hmax : ∀ s : ℂ, ‖s‖ = 1 → ‖tri a b c d s s w‖^2 ≤ ‖tri a b c d u v w‖^2)
    (htie : ∀ s : ℂ, ‖s‖ = 1 → ‖tri a b c d s s w‖^2 = ‖tri a b c d u v w‖^2 →
      ‖s+s+w‖^2 ≤ ‖u+v+w‖^2) : u = v := by
  by_contra hn
  obtain ⟨t,k,ht,ht2,he,hk⟩ := midpoint hu hv hn
  let A := a+b*w+c*(u*v)+d*u*v*w
  let B := (b+c*w)*t
  have h1 : tri a b c d u v w = A + ↑k*B := by
    unfold tri A B
    rw [mul_left_comm (↑k) _ t, ← he]
    ring
  have h2 : tri a b c d t t w = A + ↑(2:ℝ)*B := by
    unfold tri A B
    rw [← ht2, show d*u*v*w = d*(u*v)*w by ring, ← ht2]
    push_cast
    ring
  have h3 : tri a b c d (-t) (-t) w = A + ↑(-2:ℝ)*B := by
    unfold tri A B
    rw [← ht2, show d*u*v*w = d*(u*v)*w by ring, ← ht2]
    push_cast
    ring
  have ht' : ‖-t‖ = 1 := by rw [norm_neg, ht]
  have hplus : 0 < 2+k := by nlinarith [sq_nonneg (k+2)]
  have hminus : 0 < 2-k := by nlinarith [sq_nonneg (k-2)]
  have aux := chord A B k
  rw [←h1, ←h2, ←h3] at aux
  have hpos := mul_nonneg (sub_nonneg.mpr hk.le) (sq_nonneg ‖B‖)
  have ep := hmax t ht
  have em := hmax (-t) ht'
  have ep' := mul_le_mul_of_nonneg_left ep hplus.le
  have em' := mul_le_mul_of_nonneg_left em hminus.le
  have tp := htie t ht (ep.eq_or_lt.resolve_right fun h => by
    linarith only [aux, em', hpos, mul_lt_mul_of_pos_left h hplus])
  have tm := htie (-t) ht' (em.eq_or_lt.resolve_right fun h => by
    linarith only [aux, ep', hpos, mul_lt_mul_of_pos_left h hminus])
  have aux' := chord w t k
  rw [ht, ← he, add_comm w (u+v), show w + ↑(2:ℝ)*t = t+t+w by push_cast; ring,
      show w + ↑(-2:ℝ)*t = -t + -t+w by push_cast; ring] at aux'
  linarith only [aux',hk,mul_le_mul_of_nonneg_left tp hplus.le,
    mul_le_mul_of_nonneg_left tm hminus.le]

private lemma select (F G : ℂ × ℂ × ℂ → ℝ) (cf : Continuous F) (cg : Continuous G) :
    ∃ i j k : ℂ, ‖i‖ = 1 ∧ ‖j‖ = 1 ∧ ‖k‖ = 1 ∧
      (∀ u v w : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → F (u,v,w) ≤ F (i,j,k)) ∧
      (∀ u v w : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 →
       F (u,v,w) = F (i,j,k) → G (u,v,w) ≤ G (i,j,k)) := by
  let S := {z : ℂ | ‖z‖ = 1}
  have sc : IsCompact S := by
    simpa [S, Metric.sphere, dist_zero_right] using isCompact_sphere (0:ℂ) 1
  let K := S ×ˢ S ×ˢ S
  have kc : IsCompact K := sc.prod (sc.prod sc)
  have init : (1,1,1) ∈ K := ⟨norm_one,norm_one,norm_one⟩
  obtain ⟨p,pm,ph⟩ := kc.exists_isMaxOn ⟨_,init⟩ cf.continuousOn
  obtain ⟨⟨i,j,k⟩,⟨⟨hi,hj,hk⟩,eq⟩,gh⟩ :=
    (kc.inter_right (isClosed_eq cf (continuous_const (y := F p)))).exists_isMaxOn
      ⟨p,pm,rfl⟩ cg.continuousOn
  change F (i,j,k) = F p at eq
  have maxF : ∀ z ∈ K, F z ≤ F (i,j,k) := fun z hz => (ph hz).trans_eq eq.symm
  have maxG : ∀ z ∈ K, F z = F (i,j,k) → G z ≤ G (i,j,k) :=
    fun z hz he => gh (show z ∈ K ∩ {s | F s = F p} from ⟨hz,he.trans eq⟩)
  exact ⟨i,j,k,hi,hj,hk,fun _ _ _ h1 h2 h3 => maxF _ ⟨h1,h2,h3⟩,
    fun _ _ _ h1 h2 h3 => maxG _ ⟨h1,h2,h3⟩⟩

theorem diagonal (a b c d u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ‖tri a b c d u v w‖ ≤ ‖tri a b c d t t t‖ := by
  let F := fun z : ℂ × ℂ × ℂ => ‖tri a b c d z.1 z.2.1 z.2.2‖^2
  let G := fun z : ℂ × ℂ × ℂ => ‖z.1 + z.2.1 + z.2.2‖^2
  have cf : Continuous F := by unfold F tri; fun_prop
  have cg : Continuous G := by unfold G; fun_prop
  obtain ⟨i,j,k,hi,hj,hk,maxF,maxG⟩ := select F G cf cg
  have eij := pair a b c d i j k hi hj
    (fun s hs => maxF s s k hs hs hk)
    (fun s hs he => maxG s s k hs hs hk he)
  have switch (m n o : ℂ) : tri a b c d m n o = tri a b c d m o n := by unfold tri; ring
  have eik : i = k := by
    apply pair a b c d i k j hi hk
    · intro s hs
      rw [switch s s j, switch i k j]
      exact maxF s j s hs hj hs
    · intro s hs ee
      rw [switch s s j, switch i k j] at ee
      rw [add_right_comm s s j, add_right_comm i k j]
      exact maxG s j s hs hj hs ee
  have H := maxF u v w hu hv hw
  rw [← eij, ← eik] at H
  refine ⟨i,hi,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact H
end
end Bell
