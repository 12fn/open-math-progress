import TmInside
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_negative_flip {a h : ℝ} (ha : 0<a) (_hb : a<1)
    (hh : a<h) (hh' : h<1) (ht : 1/a*h-a*h<1) :
    tmCarry ((1/a)*(-h)) (a*(-h)) := by
  have h1 : 1<1/a*h := by rw [div_mul_eq_mul_div,lt_div_iff₀ ha];linarith
  have h2 : a*h<1 := by nlinarith
  have h3 : 0<a*h := by nlinarith
  refine ⟨-1,-2,?_⟩
  push_cast
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma tm_split {ι : Type} [Fintype ι] [DecidableEq ι] (s : TmSystem ι)
    (S R : Finset ι) {b : ℝ} (hb : 0<b) (hb' : b<1)
    (ha : ∀ j ∈ S, b≤ s.a j ∧ s.a j<1) (hr : ∀ j ∈ S, j∈R ↔ s.a j=b) :
    ∃ u δ : ℝ, 0<u ∧ 0<δ ∧ ∀ᶠ i in atTop, ∀ ℓ : ℕ, ℓ.Prime →
      (s.q i:ℝ)/u<ℓ → (ℓ:ℝ)<(1+δ)*((s.q i:ℝ)/u) → ∀ j ∈ S,
        if j ∈ R then (s.x j i-1)%ℓ<s.y j i%ℓ else s.y j i%ℓ<(s.x j i-1)%ℓ := by
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] b, b<h ∧ h<1 :=
    Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb'))
  have h1 : ∀ᶠ h : ℝ in 𝓝[>] b, 1/b*h-b*h<1 := by
    have hc : Continuous (fun h : ℝ => 1/b*h-b*h) := by fun_prop
    apply mem_nhdsWithin_of_mem_nhds
    exact (hc.tendsto b).eventually (gt_mem_nhds (by rw [div_mul_cancel₀ _ hb.ne'];nlinarith))
  have h2 : ∀ᶠ h : ℝ in 𝓝[>] b, ∀ j ∈ S, j∉R → h<s.a j := by
    rw [eventually_all_finset]
    intro j hj
    by_cases ht : j∈R
    · exact .of_forall (by simp [ht])
    have hl := lt_of_le_of_ne (ha j hj).1 (fun h => ht ((hr j hj).mpr h.symm))
    exact (show ∀ᶠ h in 𝓝[>] b, h<s.a j from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)).mono
      (fun _ hx _ => hx)
  obtain ⟨h,⟨hh,hh'⟩,h3,h4⟩ := (h0.and (h1.and h2)).exists
  let a' := fun j => if j ∈ R then 1/s.a j else s.a j
  let b' := fun j => if j ∈ R then s.a j else 1/s.a j
  let d := fun j => if j ∈ R then s.y j else fun i => s.x j i-1
  let e := fun j => if j ∈ R then (fun i => s.x j i-1) else s.y j
  have hd : ∀ j∈S, TmLim s.q (d j) (a' j) := by
    intro j hj
    unfold d a'
    split
    · exact tm_y s (hb.trans_le (ha j hj).1)
    · exact tm_k s j
  have he : ∀ j∈S, TmLim s.q (e j) (b' j) := by
    intro j hj
    unfold e b'
    split
    · exact tm_k s j
    · exact tm_y s (hb.trans_le (ha j hj).1)
  have hf : ∀ j ∈ S, tmCarry (a' j*(-h)) (b' j*(-h)) := by
    intro j hj
    unfold a' b'
    split
    next h5 =>
      rw [(hr j hj).mp h5]
      exact tm_negative_flip hb hb' hh hh' h3
    next h5 => exact tm_carry_neg (hb.trans hh) (h4 j hj h5) (ha j hj).2
  obtain ⟨u,δ,hu,hδ,hg⟩ := tm_interval S a' b' d e s.top hd he (by linarith : -1 < -h) hf
  refine ⟨u,δ,hu,hδ,?_⟩
  filter_upwards [hg] with i hi ℓ hl hx hy j hj
  by_cases h5 : j∈R <;> simpa only [d,e,h5,if_true,if_false] using hi ℓ hl hx hy j hj
