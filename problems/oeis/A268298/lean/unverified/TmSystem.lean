import TmInterval
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

structure TmSystem (ι : Type) [Fintype ι] where
  q : ℕ → ℕ
  P : ℕ → ℕ
  x : ι → ℕ → ℕ
  y : ι → ℕ → ℕ
  W : ι → ℕ → ℤ
  a : ι → ℝ
  top : Tendsto q atTop atTop
  pos : ∀ i, 0<q i
  big : ∀ i, q i ^ 2 ≤ P i
  small : ∀ i, P i ≤ 4*q i ^ 2
  size : Tendsto (fun i => (P i:ℝ)/(q i:ℝ)^2) atTop (𝓝 1)
  lower : ∀ j i, 1<x j i
  xy : ∀ j i, x j i ≤ y j i
  factor : ∀ j i, P i = x j i*y j i
  inj : ∀ i, Function.Injective (fun j => x j i)
  coef : ∀ j i, x j i+1<y j i → |W j i| = ((y j i).choose (x j i-1):ℤ)
  bound : ∀ j i, |W j i| ≤ ((y j i).choose (x j i-1):ℤ)+1
  rate : ∀ j, TmLim q (x j) (a j)
  range_a : ∀ j, a j ∈ Set.Icc 0 1
  total : ((∀ i, ∑ j, W j i = 0) ∧ ∃ j, a j=0) ∨
    (TfThin q (fun i => ∑ j, W j i) ∧
      ∀ S : Finset ι, (∀ j, j∉S → a j=0) → ∀ᶠ i in atTop, ∑ j ∈ S, W j i≠0)

lemma tm_y {ι : Type} [Fintype ι] (s : TmSystem ι) {j : ι} (ha : 0<s.a j) :
    TmLim s.q (s.y j) (1/s.a j) := by
  refine (s.size.div (s.rate j) ha.ne').congr' ?_
  filter_upwards with i
  have hq := s.pos i
  have hx : 0<s.x j i := Nat.zero_lt_of_lt (s.lower j i)
  rw [Pi.div_apply,s.factor j i,Nat.cast_mul]
  field_simp

lemma tm_k {ι : Type} [Fintype ι] (s : TmSystem ι) (j : ι) :
    TmLim s.q (fun i => s.x j i-1) (s.a j) := by
  have h : TmLim s.q (fun _ => 1) 0 := by
    simp only [TmLim,Nat.cast_one,one_div]
    exact (tendsto_natCast_atTop_atTop.comp s.top : Tendsto (fun i => (s.q i:ℝ)) atTop atTop).inv_tendsto_atTop
  simpa only [sub_zero] using tm_lim_sub (s.rate j) h
    (Filter.Eventually.of_forall fun i => (s.lower j i).le)

lemma tm_gap_real {a : ℝ} (ha : 0<a) (hb : a<1) : a<1/a :=
  (lt_div_iff₀ ha).mpr (by nlinarith)

lemma tm_coef {ι : Type} [Fintype ι] (s : TmSystem ι) {j : ι}
    (ha : 0<s.a j) (hb : s.a j<1) :
    ∀ᶠ i in atTop, |s.W j i| = ((s.y j i).choose (s.x j i-1):ℤ) := by
  have h1 : Tendsto (fun i => ((s.x j i:ℝ)+1)/s.q i) atTop (𝓝 (s.a j)) := by
    have hh := Filter.Tendsto.add (s.rate j)
      (tendsto_natCast_atTop_atTop.comp s.top : Tendsto (fun i => (s.q i:ℝ)) atTop atTop).inv_tendsto_atTop
    simpa only [add_zero,add_div,one_div,Pi.inv_apply,Function.comp_apply] using hh
  filter_upwards [h1.eventually_lt (tm_y s ha) (tm_gap_real ha hb)] with i hi
  have hq := s.pos i
  apply s.coef
  exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : 0<(s.q i:ℝ))).mp hi
