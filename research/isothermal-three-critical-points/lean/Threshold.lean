import Classify
open Set
namespace Wedge
noncomputable section

def T (k x : ℝ) := if k = 1 then
  4 - 122*x + 165*x^2 - 133*x^3 + 32*x^4
  else 4 - 242*x + 819*x^2 - 1017*x^3 + 432*x^4

def model (k s : ℝ) (hk : k = 1 ∨ k = 2) (hs : 0 < s) (ht : s < 1/20) : Params :=
  ⟨s,k*s,hs,ht,by rcases hk with rfl|rfl <;> positivity,
    by rcases hk with rfl|rfl <;> linarith⟩

lemma disc (k s : ℝ) (hk : k = 1 ∨ k = 2) (hs : 0 < s) (ht : s < 1/20) :
    (model k s hk hs ht).Δ = 4*(1-s)*(1-(k+1)*s)^2*T k s := by
  rcases hk with rfl|rfl <;>
    norm_num [Params.Δ,Params.A,Params.B,Params.C,Params.D,model,T] <;> ring

lemma decrease (k : ℝ) : StrictAntiOn (T k) (Icc 0 (1/20)) := by
  intro x hx y hy hxy
  have x0 := hx.1
  have y1 := hy.2
  have y0 := hy.1
  have hu : x+y ≤ 1/10 := by linarith
  have h2 : x^2+y^2 ≤ 1/100 := by nlinarith [hx.2]
  have h3 : x^3+x^2*y+x*y^2+y^3 ≤ 1/1000 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h2)]
  have hn : 0 ≤ x^2+x*y+y^2 := by positivity
  unfold T
  split
  · have hh : 0 < 122-165*(x+y)+133*(x^2+x*y+y^2)-32*(x^3+x^2*y+x*y^2+y^3) := by linarith
    linarith [mul_pos (sub_pos.mpr hxy) hh]
  · have hh : 0 < 242-819*(x+y)+1017*(x^2+x*y+y^2)-432*(x^3+x^2*y+x*y^2+y^3) := by linarith
    linarith [mul_pos (sub_pos.mpr hxy) hh]

def lo (k : ℝ) : ℝ := if k = 1 then 34337773350117197/10^18 else 17548588567670424/10^18
def hi (k : ℝ) := lo k + 1/10^18

theorem threshold (k : ℝ) (hk : k = 1 ∨ k = 2) :
    ∃ t ∈ Ioo (lo k) (hi k), T k t = 0 ∧
      ∀ (s : ℝ) (hs : 0 < s) (ht : s < 1/20),
        let q := model k s hk hs ht
        (0 < q.Δ ↔ s < t) ∧ (q.Δ = 0 ↔ s = t) ∧ (q.Δ < 0 ↔ t < s) := by
  have H : 0 < lo k ∧ lo k < hi k ∧ hi k < 1/20 ∧ T k (hi k) < 0 ∧ 0 < T k (lo k) := by
    rcases hk with rfl|rfl <;> norm_num [T,hi,lo]
  obtain ⟨h1,h2,h3,h4,h5⟩ := H
  have hc : Continuous (T k) := by unfold T; split <;> fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' h2.le hc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨h4.le,h5.le⟩)
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,he,?_⟩
  · intro h; rw [h] at h5; linarith
  · intro h; rw [h] at he; linarith
  intro s hs hu
  dsimp only
  rw [disc]
  have hq : 0 < 1-(k+1)*s := by rcases hk with rfl|rfl <;> linarith
  have hr : 0 < 1-s := by linarith
  have hp : 0 < 4*(1-s)*(1-(k+1)*s)^2 := by positivity
  have tm : t ∈ Icc (0:ℝ) (1/20) := ⟨h1.le.trans ht.1,ht.2.trans h3.le⟩
  have sm : s ∈ Icc (0:ℝ) (1/20) := ⟨hs.le,hu.le⟩
  rcases lt_trichotomy s t with h|h|h
  · have v := mul_pos hp (he ▸ decrease k sm tm h : 0 < T k s)
    grind
  · subst s; simp [he]
  · have v := mul_neg_of_pos_of_neg hp (he ▸ decrease k tm sm h : T k s < 0)
    grind
end
end Wedge
