import TfCross
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def tfOffset (a b x y : ℝ) : Prop :=
  -1<x ∧ x<0 ∧ -1<y ∧ y<0 ∧ ((a<b ∧ y<x) ∨ (b<a ∧ x<y))

lemma tf_offset_good {a b x y u : ℝ} (h : tfOffset a b x y) (hu : 0<u) {m n : ℤ}
    (hm : a*u=m+x) (hn : b*u=n+y) : tfGood (a*u) (b*u) 0 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  rcases h5 with ⟨ha,hb⟩|⟨ha,hb⟩
  · left
    refine ⟨by rw [add_zero];exact mul_lt_mul_of_pos_right ha hu,n-1,m-1,?_⟩
    push_cast
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · right
    refine ⟨by rw [add_zero];exact mul_lt_mul_of_pos_right ha hu,m-1,n-1,?_⟩
    push_cast
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma tf_offset_event {a b h g : ℝ} (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (hh : 0<h) (ha' : a*h<1) (hb' : b*h<1) :
    ∀ᶠ r : ℝ in 𝓝 0, tfOffset a b (g*r-a*h) (-b*h) := by
  have hl : Tendsto (fun r : ℝ => g*r-a*h) (𝓝 0) (𝓝 (-a*h)) := by
    rw [show -a*h=g*0-a*h by ring]
    exact (show Continuous (fun r : ℝ => g*r-a*h) by fun_prop).tendsto 0
  have h1 : -1 < -a*h := by linarith
  have h2 : -a*h<0 := by nlinarith
  filter_upwards [hl.eventually (lt_mem_nhds h1),hl.eventually (gt_mem_nhds h2),
    (show ∀ᶠ r : ℝ in 𝓝 0, (a<b ∧ -b*h<g*r-a*h) ∨ (b<a ∧ g*r-a*h < -b*h) from by
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · exact (hl.eventually (lt_mem_nhds (show -b*h < -a*h by nlinarith))).mono
          fun _ he => .inl ⟨hlt,he⟩
      exact (hl.eventually (gt_mem_nhds (show -a*h < -b*h by nlinarith))).mono
        fun _ he => .inr ⟨hlt,he⟩)] with r hr hr' hr''
  exact ⟨hr,hr',by linarith,by nlinarith,hr''⟩

lemma tf_repeat {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 0, P r) (c : ℝ) :
    ∃ (k : ℕ) (m : ℤ), 0<k ∧ P (k*c-m) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hn0 : (0:ℝ)<n := lt_trans (by positivity) hn
  obtain ⟨k,hk,_,he⟩ := Real.exists_nat_abs_mul_sub_round_le c (by exact_mod_cast hn0 : 0<n)
  refine ⟨k,round ((k:ℝ)*c),hk,hb ?_⟩
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt he
  rw [div_lt_iff₀ (by positivity)]
  have := (div_lt_iff₀ hδ).mp hn
  linarith
