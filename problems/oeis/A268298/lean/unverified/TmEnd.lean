import TmSystem
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_end_thin {ι : Type} [Fintype ι] (s : TmSystem ι) {j : ι}
    (h : s.a j=0 ∨ s.a j=1) : TfThin s.q (s.W j) := by
  have hk := tm_k s j
  have hh : TfThin s.q (fun i => ((s.y j i).choose (s.x j i-1):ℤ)) := by
    rcases h with h|h
    · rw [h] at hk
      refine tm_thin_small s.top ?_ hk
      filter_upwards with i
      have h1 := s.lower j i
      have h2 := s.xy j i
      refine ⟨by omega,by omega,?_⟩
      exact (Nat.mul_le_mul_left (s.y j i) (Nat.sub_le _ _)).trans
        ((mul_comm _ _).le.trans ((s.factor j i).symm.le.trans (s.small i)))
    · have h1 := tm_y s (by rw [h];norm_num : 0<s.a j)
      rw [h,div_one] at h1
      rw [h] at hk
      exact tm_thin_close s.top (by norm_num) h1 hk
  apply tm_thin_le (tf_thin_add s.top hh (tm_thin_one _))
  filter_upwards with i
  exact (s.bound j i).trans (le_abs_self _)

lemma tm_sparse_sum {ι : Type} [Fintype ι] (s : TmSystem ι) (S : Finset ι) (hne : S.Nonempty)
    (ha : ∀ j ∈ S, s.a j≤1/3) :
    ∀ᶠ i in atTop, ∑ j ∈ S, s.W j i ≠ 0 := by
  classical
  have h : ∀ᶠ i in atTop, ∀ j ∈ S, 44*(s.x j i)^2≤5*s.P i := by
    rw [eventually_all_finset]
    intro j hj
    have h1 := (s.range_a j).1
    have h2 := ha j hj
    have h3 : 44*(s.a j)^2<5 := by nlinarith
    have h4 : Tendsto (fun i => (44:ℝ)*((s.x j i:ℝ)/s.q i)^2) atTop (𝓝 (44*(s.a j)^2)) :=
      ((s.rate j : Tendsto _ _ _).pow 2).const_mul _
    filter_upwards [h4.eventually (gt_mem_nhds h3)] with i hi
    have hq := s.pos i
    rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity : 0<(s.q i:ℝ)^2)] at hi
    exact (show 44*(s.x j i)^2≤5*(s.q i)^2 by exact_mod_cast hi.le).trans
      (Nat.mul_le_mul_left 5 (s.big i))
  filter_upwards [h] with i hi
  apply tm_signed_sparse S (fun j => s.x j i) (fun j => s.W j i) hne
    (s.inj i).injOn (fun j _ => Nat.zero_lt_of_lt (s.lower j i)) hi
  intro j hj
  have h1 := hi j hj
  rw [s.factor j i] at h1
  have h2 := s.lower j i
  have h3 : s.x j i+1<s.y j i := by nlinarith
  rw [s.coef j i h3, mag_prod (by omega : 0<s.x j i) (s.factor j i)]

lemma tm_carry_neg {h a : ℝ} (hh : 0<h) (ha : h<a) (ha' : a<1) :
    tmCarry (a*(-h)) ((1/a)*(-h)) := by
  have ha0 := hh.trans ha
  have h1 : 1/a*h<1 := by rw [div_mul_eq_mul_div,div_lt_iff₀ ha0];linarith
  have h2 := tm_gap_real ha0 ha'
  refine ⟨-1,-1,?_⟩
  push_cast
  exact ⟨by linarith,by nlinarith [div_pos (by norm_num : (0:ℝ)<1) ha0],
    by nlinarith,by nlinarith,by nlinarith⟩
