import Zones
namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

theorem paired (g : Setup n Z Y K L) (f : Factor n Z p)
    (ht : Active n Z Y K L t) (hu : Active n Z Y K L u)
    (ha : aim (unit (8*n+1)) (t+u)) :
    ∃ R, Test 1 n Z R (top n p) (gain K L / 2) := by
  have hw := width_pos g.fine.1 g.posL
  have hp := active_pos g ht
  have hq := active_pos g hu
  have hl := g.short g.orderL
  rw [Nat.cast_ofNat] at hl
  obtain ⟨R,hr,hf,hl₁,hx⟩ := chooseR g (show zone _ (t+u) from ha) (by positivity) hl
  obtain ⟨hd,_,he⟩ := f.interval g.min
  refine ⟨R,hr,?_⟩
  intro A i hi
  obtain ⟨h₁,h₂⟩ := left_box hr hi
  obtain ⟨h₃,h₄⟩ := right_small (hr.trans_le (by omega)) hr (hf.trans hd) hl₁ he g.min hi
  have h₀ : root n ≤ 4*root n := by omega
  have h₅ := h₂.trans (hf.trans h₀)
  have h₆ := h₄.trans h₀
  refine ⟨hr.trans_le h₁,h₅,h₃,h₆,?_⟩
  obtain ⟨hv,hv'⟩ := hx _ h₁ h₂
  let X := leftEnd R A i
  have hh : 0 < X := hr.trans_le h₁
  obtain ⟨B,hb,hs,hm⟩ := active_bin g ht (by linarith : t+width Z L ≤ Real.log X) hh
  obtain ⟨T,hb',hs',hm'⟩ := active_bin g hu (by linarith : u+width Z L ≤ Real.log X) hh
  have hz := (MainWeight.root_bound g.small).trans g.big
  have he := mixed g.posK g.fine hh (h₅.trans hz) g.orderL hp.le hq.le hw.le
    (gauss_valid g.fine.1 X n) hb hs hb' hs' hm hm' g.cells hv hv'
  have hh' : -cost Z K ≤ pred 1 n Z X - part (ps Z X) (gauss n) (Real.log X) :=
    (abs_le.mp (pred_error g.fine (h₅.trans hz) hh g.big 1)).1
  unfold X at *
  linarith only [he,hh',g.power,pos_one g.posK g.fine h₃ g.big (h₆.trans hz)]

theorem last_band (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ Tight.band P z 4990 5002, Tight.rate p ≤ 0.02 := by
  have hz' : 0 < z := by linarith
  have he := interval_upper (P:=Tight.band P z 4990 5002) (by positivity : 0 ≤ 4990*z)
    (by linarith : 4990*z ≤ 5002*z) (by
      intro p h
      exact ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 4990*z)
  linarith only [he,hz]

theorem second (g : Setup n Z Y K L) (f : Factor n Z p) :
    (∃ R, Test 1 n Z R (top n p) (gain K L / 2)) ∨ Test 2 n Y (root n) (8*n+1) 0.008 := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have h₀ : 0 < unit (8*n+1) := by linarith only [g.min]
  let Hot := fun t => Active n Z Y K L t ∧ t ≤ 4990*unit (8*n+1)
  have hh (t : ℝ) (ha : Hot t) : slot (unit (8*n+1)) t := by
    obtain ⟨ht,hi⟩ := ha
    apply miss_slots (L:=L) h₀ (active_pos g ht) hi
    · unfold unit
      have hv := (RedLog.log_bound (by omega) g.small_scale).trans
        (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg _))
      linarith only [hv]
    exact fun k hk hl ha => h (conditioned g f ht hk hl ha)
  have hv : width Z L ≤ unit (8*n+1) := by
    have ht := g.short (show 1 ≤ L from g.posL)
    rw [Nat.cast_one,one_mul] at ht
    linarith only [ht,g.logs,h₀]
  let P := ps Y (4*root n)
  have hP : ∀ p ∈ P, p.Prime := fun p h => (mem_ps.mp h).2.2
  obtain ⟨T,hT,hsub⟩ := avoid h₀ hv hh (fun t u ht hu ha =>
    h (paired g f ht.1 hu.1 ha)) hP g.min
  let S := T ∪ Tight.band P (unit (8*n+1)) 4990 5002
  have hS : ∑ p ∈ S, Tight.rate p ≤ 0.987 := by
    apply (union_rate ..).trans
    linarith only [hT,last_band g.min hP]
  have hp : ∀ t, Active n Z Y K L t → ∀ p ∈ ps Y (4*root n), t ≤ Real.log p →
      Real.log p ≤ t+width Z L → p ∈ S := by
    intro t ht p hp hl hu
    by_cases hv' : t ≤ 4990*unit (8*n+1)
    · exact mem_union_left _ (hsub t ⟨ht,hv'⟩ p hp hl hu)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,by linarith,by
      linarith only [hu,ht.2.1,(log_root n).2,hv,g.min]⟩)
  have hu := cool g.fine.1 g.order g.posL ((MainWeight.root_bound g.small).trans g.big) hp
  have hm := low_dec g.ready.fine.1 hS hu
  have hr : 0 < root n := Nat.le_sqrt.mpr (by have := g.small;omega)
  have hf : fits (8*n+1) (4*root n) := fits.log (by omega) (by positivity)
    (by linarith only [g.root,h₀])
  refine ⟨hr,?_⟩
  intro A i hi
  obtain ⟨h₂,h₃,h₄,h₅⟩ := MainWeight.ends g.small hi
  have ha := hf.le.trans g.small_scale
  exact ⟨h₂,h₃,h₄,h₅,by
    linarith only [two_near g.ready g.steady g.small_scale h₂ h₃ ha hm,
      two_near g.ready g.steady g.small_scale h₄ h₅ ha hm]⟩

end
end A262954.LongLine
