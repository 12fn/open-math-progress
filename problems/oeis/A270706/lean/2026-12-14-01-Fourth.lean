import Survivors
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma avg_part {m Q t X : ℕ} {u : Fin 4 → ℕ} (hm : 0 < m) (ht : Tau (Q^2) t)
    (h : ∀ i, Good (u i)) (hl : ∀ i, u i ≤ Q) :
    avg m (part u univ X) ≤ (t:ℝ)^12 := by
  have hq : Q ≤ Q^2 := Nat.le_self_pow (by decide) _
  rw [avg,div_le_iff₀ (by positivity),mul_comm]
  apply (sum_le_sum (g := fun _ => (t:ℝ)^12) ?_).trans (by simp)
  intro n _
  apply (le_abs_self _).trans
  rw [part,Finset.abs_prod]
  apply (prod_le_prod (fun i _ => abs_nonneg _)
      (fun i _ => resid_bound ht (h i) ((hl i).trans hq) X n)).trans
  simp [←pow_mul]

theorem fourth {m Q t : ℕ} (hm : 0 < m) (ht : Tau (Q^2) t)
    (hd : ∀ d ∈ Icc 1 (Q^4), d ∣ m) {v : Finset ℕ}
    (hv : ∀ q ∈ v, Good q ∧ q ≤ Q) (X : ℕ) :
    avg m (fun n => (∑ q ∈ v, resid X q n)^4) ≤ (Q:ℝ)^2*t^16 := by
  let U : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => v)
  have hx (u : Fin 4 → ℕ) (hu : u ∈ U) (i : Fin 4) :=
    hv _ (Fintype.mem_piFinset.mp hu i)
  rw [avg]
  simp_rw [sum_pow']
  rw [sum_comm,sum_div]
  change ∑ u ∈ U, avg m (part u univ X) ≤ _
  rw [←sum_filter_of_ne (p := fun u => u ∈ cover Q) (by
    exact fun u hu hn => covered (fun i => (hx u hu i).1) (fun i => (hx u hu i).2) hd hn)]
  refine (sum_le_sum (g := fun _ => (t:ℝ)^12) fun u hu => ?_).trans ?_
  · have hi := (mem_filter.mp hu).1
    exact avg_part hm ht (fun i => (hx u hi i).1) (fun i => (hx u hi i).2)
  rw [sum_const,nsmul_eq_mul]
  have hc : (U.filter fun u => u ∈ cover Q).card ≤ Q^2*t^4 :=
    (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (cover_card ht)
  have hc1 : ((U.filter fun u => u ∈ cover Q).card:ℝ) ≤ (Q:ℝ)^2*t^4 := by exact_mod_cast hc
  apply (mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ (t:ℝ)^12)).trans
  exact le_of_eq (by ring)

lemma powered {Q : ℕ} {v : Finset ℕ} (hv : ∀ q ∈ v, Good q ∧ q ≤ Q) (X k : ℕ) :
    Fourier.band (Q^k) (fun n => ((∑ q ∈ v, resid X q n)^k:ℝ)) := by
  let U : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => v)
  simp_rw [sum_pow',Complex.ofReal_sum]
  apply Fourier.band_sum U (fun u n => (part u univ X n:ℂ))
  intro u hu
  have h (i : Fin k) := hv _ (Fintype.mem_piFinset.mp hu i)
  have hp : 0 < ∏ i, u i := prod_pos fun i _ => (h i).1.pos
  have hl : ∏ i, u i ≤ Q^k := by
    simpa using prod_le_prod' (s := univ) (f := u) (g := fun _ => Q) (fun i _ => (h i).2)
  exact Fourier.periodic hp hl (part_cycle (fun i => (h i).1.pos) univ X)



lemma over_set {Q t : ℕ} (hq : 0 < Q) (ht : Tau (Q^2) t) {v E : Finset ℕ}
    (hv : ∀ q ∈ v, Good q ∧ q ≤ Q) (he : E ⊆ range (Q^4)) (X : ℕ) :
    (∑ q ∈ v, ∑ n ∈ E, resid X q n)^4 ≤ 9*(Q:ℝ)^6*t^16*E.card^3 := by
  obtain ⟨m,hm,hd,_⟩ := cutoff_lcm (Q^4)
  have h2 : Q^2 ≤ Q^4 := Nat.pow_le_pow_right hq (by decide)
  let F := fun n => ∑ q ∈ v, resid X q n
  have hs := Fourier.transfer (by positivity : 0 < Q^4) (by rw [←pow_mul] : (Q^2)^2 ≤ Q^4)
    hm (fun i hi => hd i (Icc_subset_Icc le_rfl h2 hi)) he (f := fun n => F n ^ 2) (powered hv X 2)
  simp only [←pow_mul,show 2*2=4 by rfl,Nat.cast_pow] at hs
  have h4 := hs.trans (mul_le_mul_of_nonneg_right (fourth hm ht hd hv X) (by positivity))
  have h3 : (∑ n ∈ E, F n)^2 ≤ (E.card:ℝ) * ∑ n ∈ E, F n^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) F
  rw [sum_comm,show 4 = 2*2 by rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h3 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (E.card:ℝ)^2)).trans
  exact le_of_eq (by ring)

end
end A270706.Level
