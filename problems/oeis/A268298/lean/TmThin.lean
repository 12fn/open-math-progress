import TmStep
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_thin_mul {q : ℕ → ℕ} {v w : ℕ → ℤ} (hv : TfThin q v) (hw : TfThin q w) :
    TfThin q (fun i => v i*w i) := by
  intro ε hε
  filter_upwards [hv _ (half_pos hε),hw _ (half_pos hε)] with i hi hj
  rw [Int.cast_mul,abs_mul,show ε*(q i:ℝ)=ε/2*q i+ε/2*q i by ring,Real.exp_add]
  exact mul_le_mul hi hj (abs_nonneg _) (Real.exp_pos _).le

lemma tm_thin_le {q : ℕ → ℕ} {v w : ℕ → ℤ} (hv : TfThin q v)
    (h : ∀ᶠ i in atTop, |w i| ≤ |v i|) : TfThin q w := by
  intro ε hε
  filter_upwards [hv ε hε,h] with i hi hj
  exact (show |(w i:ℝ)|≤|(v i:ℝ)| by exact_mod_cast hj).trans hi

lemma tm_thin_one (q : ℕ → ℕ) : TfThin q (fun _ => 1) := by
  intro ε hε
  filter_upwards with i
  simp only [Int.cast_one,abs_one]
  exact Real.one_le_exp (by positivity)

lemma tm_thin_sum {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {ι : Type} (S : Finset ι)
    (v : ι → ℕ → ℤ) (h : ∀ j ∈ S, TfThin q (v j)) :
    TfThin q (fun i => ∑ j ∈ S, v j i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact tm_thin_le (tm_thin_one q) (by filter_upwards with i;simp)
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact tf_thin_add hq (h a (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma tm_thin_close {q n k : ℕ → ℕ} {a : ℝ} (hq : Tendsto q atTop atTop)
    (ha : 0<a) (hn : Tendsto (fun i => (n i:ℝ)/q i) atTop (𝓝 a))
    (hk : Tendsto (fun i => (k i:ℝ)/q i) atTop (𝓝 a)) :
    TfThin q (fun i => (n i).choose (k i)) := by
  intro ε hε
  obtain ⟨r,hr,h1⟩ := tf_weight_small ha hε
  have h2 := (hn.mul_const (Real.log (r+1:ℝ))).sub (hk.mul_const (Real.log r))
  filter_upwards [h2.eventually (gt_mem_nhds h1),hq.eventually (eventually_gt_atTop 0)] with i hi hq'
  rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
  refine (tf_weight _ _ hr).trans (Real.exp_le_exp.mpr ?_)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,div_lt_iff₀ (by positivity : 0<(q i:ℝ))] at hi
  exact hi.le
