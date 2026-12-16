import TailMoment
namespace A270706.Fine
open Finset Real
open A270706.Moment (avg box mem_box simple)
noncomputable section
theorem high_moment {B H : ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C) (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q) (s N : ℕ) :
    ∑ n ∈ range N, (∑ q ∈ v, coeffMean n q)^s ≤
      N * constant s / push B^s + (H:ℝ)^s * (C*edge H)^s := by
  let U : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ => v)
  obtain ⟨m,hm,hd,_⟩ := cutoff_lcm H
  have hx (u : Fin s → ℕ) (hu : u ∈ U) (i : Fin s) : B ≤ u i ∧ u i ≤ H :=
    mem_Icc.mp (hv (Fintype.mem_piFinset.mp hu i))
  have hu : U ⊆ box s m := by
    intro u hu
    exact mem_box.mpr fun i => Nat.mem_divisors.mpr
      ⟨hd _ (mem_Icc.mpr ⟨hB.trans_le (hx u hu i).1,(hx u hu i).2⟩),hm.ne'⟩
  have hb : 0 < push B := by unfold push; positivity
  have he : ∑ u ∈ U, |avg m (simple u)| ≤ constant s / push B^s := by
    rw [le_div_iff₀ (by positivity),mul_comm,mul_sum]
    apply le_trans _ (moment_bound hm s)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (f := fun u => |avg m (tensor u)|)
      (fun _ _ _ => abs_nonneg _))
    exact sum_le_sum fun u h => simple_ave hB (fun i => (hx _ h i).1) (fun i => ht _ (Fintype.mem_piFinset.mp h i))
  have hc : U.card ≤ H^s := by
    have hv' : v.card ≤ H := by
      have hj := card_le_card (hv.trans (Icc_subset_Icc hB le_rfl))
      simpa using hj
    simpa [U] using Nat.pow_le_pow_left hv' s
  simp_rw [sum_pow']
  rw [sum_comm]
  change ∑ u ∈ U, ∑ n ∈ range N, simple u n ≤ _
  apply le_trans (sum_le_sum fun u h => (le_abs_self _).trans
    (simple_sum (s := s) (H := H) hC hE hm (hu h) (fun i => (hx _ h i).2) (fun i => ht _ (Fintype.mem_piFinset.mp h i)) N))
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold edge; positivity))

theorem rare {B H s N : ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C) (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q) (hs : Even s) {E : Finset ℕ} (he : E ⊆ range N)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n ∈ E, r ≤ |∑ q ∈ v, coeffMean n q|) :
    (E.card:ℝ)*r^s ≤ N * constant s / push B^s + (H:ℝ)^s * (C*edge H)^s := by
  apply le_trans _ (high_moment hC hE hB hv ht s N)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he
    (f := fun n => (∑ q ∈ v, coeffMean n q)^s) (fun n _ _ => hs.pow_nonneg _))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun n hn => (pow_le_pow_left₀ hr (h n hn) s).trans_eq (hs.pow_abs _)

end
end A270706.Fine
