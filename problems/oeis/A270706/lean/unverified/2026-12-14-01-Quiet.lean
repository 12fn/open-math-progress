import Threshold
namespace A270706.Fine
open Finset Real Filter
open A270706.Moment (depth magnify magnify_ge level level_top level_base order order_id order_even
  piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

lemma support_lt {t : ℕ} (ht : 0 < t) :
    (t^400)^rangePower ≤ magnify t^400 := by
  rw [magnify,←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right ht (by decide)

lemma quiet_sum {t n : ℕ} (ht : 320 ≤ t) (hn : n < magnify t^2020)
    {v : Finset ℕ} (hv : v ⊆ Ioc (t^400) (magnify t^400)) (hs : n ∉ noisy t v) :
    |∑ q ∈ v, coeffMean n q| ≤ 1/(8*penalty (t^400)) := by
  have hb : 2 ≤ t^400 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) t)
  have hp := penalty_pos hb
  have h (j : ℕ) (hj : j ∈ range depth) :
      |∑ q ∈ piece t j v, coeffMean n q| ≤ 1/(320*penalty (t^400)) :=
    le_of_not_gt fun he => hs (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_range.mpr hn,he.le⟩⟩)
  exact (partition_abs (by omega) hv h).trans_eq (by field_simp; ring)

def steady (r : ℕ) := ∃ s : Finset ℕ, s.card ≤ 80*r^1641 ∧
  ∀ n < r^2020, n ∉ s → 1/(4*(r:ℝ)) ≤ ∑ q ∈ Icc 1 (r^400), coeffMean n q

lemma combine {P r a b c : ℝ} (hp : 0 < P) (hr : P ≤ r)
    (ha : 1 ≤ 2*a*P) (hb : |b| ≤ 1/(8*P)) (hc : |c| ≤ 1/(8*P)) :
    1/(4*r) ≤ a + (b+c) := by
  have hi : 1/(4*r) ≤ 1/(4*P) := one_div_le_one_div_of_le (by positivity) (by linarith)
  apply hi.trans
  have h1 : 1/(2*P) ≤ a := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [(abs_le.mp hb).1,(abs_le.mp hc).1,
    show 1/(2*P)=2*(1/(4*P)) by ring,show 1/(4*P)=2*(1/(8*P)) by ring]

theorem regular {t : ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C) (ht : 320 ≤ t)
    (hw : penalty (t^400) ≤ t)
    (hc : ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ) ∧ C^order j ≤ (magnify t:ℝ))
    (ha : ∀ n < magnify t^2020, ∀ v ⊆ Icc (t^400) (magnify t^400), (∀ q ∈ v, thin q) →
      |∑ q ∈ v, coeffMean n q| ≤ 1/(8*penalty (t^400))) :
    steady (magnify t) := by
  classical
  have ht0 : 0 < t := by omega
  have hb : 2 ≤ t^400 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) t)
  have hp := penalty_pos hb
  obtain ⟨u,hu,hu',hu''⟩ := uniform_major hb
  let S := Icc 1 (magnify t^400)
  have hs : u ⊆ S := hu'.trans (Icc_subset_Icc le_rfl (support_lt ht0))
  let v := (S \ u).filter fun q => ¬thin q
  let w := (S \ u).filter thin
  have hsu : S \ u ⊆ Ioc (t^400) (magnify t^400) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun he => h2 (hu (mem_Icc.mpr ⟨(mem_Icc.mp h1).1,he⟩)),
      (mem_Icc.mp h1).2⟩
  refine ⟨noisy t v,rare_all hC hE ht hw hc v (fun _ h => (mem_filter.mp h).2),?_⟩
  intro n hn hs'
  have hv := quiet_sum ht hn (v := v) ((filter_subset ..).trans hsu) hs'
  have hw' := ha n hn w ((filter_subset ..).trans (hsu.trans Ioc_subset_Icc_self))
    (fun _ h => (mem_filter.mp h).2)
  have he : ∑ q ∈ S, coeffMean n q = (∑ q ∈ u, coeffMean n q) +
      ((∑ q ∈ w, coeffMean n q) + ∑ q ∈ v, coeffMean n q) := by
    rw [add_comm]
    exact ((congrArg (· + ∑ q ∈ u, coeffMean n q)
      (sum_filter_add_sum_filter_not (S \ u) thin (coeffMean n))).trans (sum_sdiff hs)).symm
  rw [he]
  exact combine hp (hw.trans (by exact_mod_cast magnify_ge t)) (hu'' n) hw' hv

theorem steady_large :
    ∀ᶠ T : ℕ in atTop, steady (magnify (T^100)) := by
  obtain ⟨C,hC,hE⟩ := edge_exists
  have ht : Tendsto (fun T : ℕ => T^100) atTop atTop :=
    tendsto_pow_atTop (by decide)
  filter_upwards [thin_uniform, ht.eventually (constants_small C hC),
      ht.eventually small_penalty,ht.eventually (eventually_ge_atTop 320)] with T ha hc hw ht'
  exact regular hC hE ht' hw hc ha
end
end A270706.Fine
