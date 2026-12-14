import TmSmall
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def TmRatio (q : ℕ → ℕ) (v b : ℕ → ℤ) : Prop :=
  ∃ D N : ℕ → ℤ, TfThin q D ∧ TfThin q N ∧
    ∀ᶠ i in atTop, D i≠0 ∧ v i*D i=b i*N i

lemma tm_ratio_rev {q : ℕ → ℕ} {v b : ℕ → ℤ} (h : TmRatio q v b)
    (hv : ∀ᶠ i in atTop, v i≠0) : TmRatio q b v := by
  obtain ⟨D,N,hD,hN,hh⟩ := h
  refine ⟨N,D,hN,hD,?_⟩
  filter_upwards [hh,hv] with i hi h0
  exact ⟨right_ne_zero_of_mul (hi.2 ▸ mul_ne_zero h0 hi.1),hi.2.symm⟩

lemma tm_ratio_trans {q : ℕ → ℕ} {a b c : ℕ → ℤ} (h : TmRatio q a b) (h' : TmRatio q b c) :
    TmRatio q a c := by
  obtain ⟨D,N,hD,hN,hh⟩ := h
  obtain ⟨E,M,hE,hM,hh'⟩ := h'
  refine ⟨_,_,tm_thin_mul hD hE,tm_thin_mul hN hM,?_⟩
  filter_upwards [hh,hh'] with i hi hj
  refine ⟨mul_ne_zero hi.1 hj.1,?_⟩
  rw [←mul_assoc,hi.2,mul_right_comm,hj.2]
  ring

lemma tm_ratio_add {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {a b c : ℕ → ℤ}
    (h : TmRatio q a c) (h' : TmRatio q b c) : TmRatio q (fun i => a i+b i) c := by
  obtain ⟨D,N,hD,hN,hh⟩ := h
  obtain ⟨E,M,hE,hM,hh'⟩ := h'
  refine ⟨_,_,tm_thin_mul hD hE,tf_thin_add hq (tm_thin_mul hN hE) (tm_thin_mul hM hD),?_⟩
  filter_upwards [hh,hh'] with i hi hj
  refine ⟨mul_ne_zero hi.1 hj.1,?_⟩
  linear_combination E i*hi.2 + D i*hj.2

lemma tm_ratio_sum {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {ι : Type}
    (S : Finset ι) (v : ι → ℕ → ℤ) (b : ℕ → ℤ) (h : ∀ j ∈ S, TmRatio q (v j) b) :
    TmRatio q (fun i => ∑ j ∈ S, v j i) b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_,fun _ => 0,tm_thin_one q,
      tm_thin_le (tm_thin_one q) (by filter_upwards with i;simp),?_⟩
    filter_upwards with i;simp
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact tm_ratio_add hq (h a (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma tm_ratio_sign {q : ℕ → ℕ} {a b : ℕ → ℤ} (h : ∀ᶠ i in atTop, |a i|=b i) :
    TmRatio q a b := by
  let s := fun i => if a i<0 then (-1:ℤ) else 1
  refine ⟨_,s,tm_thin_one q,tm_thin_le (tm_thin_one q) ?_,?_⟩
  · filter_upwards with i;unfold s;split <;> simp
  filter_upwards [h] with i hi
  rw [←hi]
  unfold s
  split
  next hl => simp [abs_of_neg hl]
  next hl => simp [abs_of_nonneg (not_lt.mp hl)]
