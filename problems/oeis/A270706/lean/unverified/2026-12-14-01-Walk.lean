import Step
namespace A270706.Grid
open Finset Real Filter Sift
noncomputable section
set_option exponentiation.threshold 5000

def mass (n X M B : ℕ) := (X:ℝ)/M*density n (small B)
def drift (up : Bool) (n X M a B : ℕ) :=
  let s := ((survivors n X (small B) M a).card:ℝ)
  if up then s-mass n X M B else mass n X M B-s
lemma mass_nn (n X M B : ℕ) : 0 ≤ mass n X M B :=
  mul_nonneg (by positivity) (density_pos (small_admissible B) n).le

lemma small_mono : Monotone small := by
  intro a b h p hp
  obtain ⟨h1,h2⟩ := small_spec.mp hp
  exact small_spec.mpr ⟨h1.trans h,h2⟩

lemma extend_small {p : ℕ} (h : p+1 ∈ small (p+1)) :
    small (p+1) = insert (p+1) (small p) := by
  ext q
  rw [mem_insert]
  constructor
  · intro hq
    by_cases he : q = p+1
    · exact Or.inl he
    obtain ⟨h1,h2⟩ := small_spec.mp hq
    exact Or.inr (small_spec.mpr ⟨by omega,h2⟩)
  · rintro (rfl|he)
    · exact h
    exact small_mono (Nat.le_succ p) he

lemma mass_step {p : ℕ} (h : p+1 ∈ small (p+1)) (n X M : ℕ) :
    mass n X M p - mass n X M (p+1) =
      ((rootsAt n (p+1)).card:ℝ)*mass n X (M*(p+1)) p := by
  have hn : p+1 ∉ small p := fun e => (Nat.lt_irrefl p) (small_spec.mp e).1
  simp only [mass,extend_small h,density,prod_insert hn,Nat.cast_mul]
  ring

lemma drift_step {p M : ℕ} (h : p+1 ∈ small (p+1)) (hc : M.Coprime (p+1))
    {n X : ℕ} (a : ℕ) {up : Bool} {e : ℝ}
    (he : ∀ r, drift (!up) n X (M*(p+1)) r p ≤ mass n X (M*(p+1)) p*e) :
    drift up n X M a (p+1) ≤ drift up n X M a p +
      (mass n X M p - mass n X M (p+1))*e := by
  let f (r : ℕ) := (Nat.chineseRemainder hc a r).val
  have h1 := sum_le_sum (s := rootsAt n (p+1)) fun r _ => he (f r)
  rw [sum_const,nsmul_eq_mul,←mul_assoc,←mass_step h] at h1
  have hh := survivor_partition hc (Nat.succ_pos p) n X a (small p)
  rw [←extend_small h] at hh
  have h2 : ((survivors n X (small (p+1)) M a).card:ℝ) +
      ∑ r ∈ rootsAt n (p+1), ((survivors n X (small p) (M*(p+1)) (f r)).card:ℝ) =
      (survivors n X (small p) M a).card := by exact_mod_cast hh
  cases up <;>
    simp only [drift,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,
      sum_sub_distrib,sum_const,nsmul_eq_mul,←mass_step h] at h1 ⊢ <;> linarith


lemma step_limit {p b : ℕ} (hp : p+1 ∈ small (p+1)) (hb : 1 < b) (hbp : b ≤ p)
    (n X M : ℕ) :
    (mass n X M p - mass n X M (p+1))*log b ≤
      mass n X M p*(2*(Sift.V (p+1)-Sift.V p)) := by
  obtain ⟨_,hi,h5⟩ := small_spec.mp hp
  have h1 := jump hi
  unfold W at h1
  have h2 : Sift.V (p+1)-Sift.V p = 2*log (↑(p+1:ℕ):ℝ)/(↑(p+1:ℕ):ℝ) := by linarith
  have h3 : ((rootsAt n (p+1)).card:ℝ) ≤ 4 := by exact_mod_cast roots_bound hi.1 h5.le
  have h4 : log b ≤ log (↑(p+1:ℕ):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ_of_le hbp)
  have h5' := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb.le)
  have h6 : mass n X (M*(p+1)) p = mass n X M p/(↑(p+1:ℕ):ℝ) := by
    rw [mass,mass,Nat.cast_mul];ring
  rw [mass_step hp,h2,h6]
  calc
    _ ≤ 4*(mass n X M p/(↑(p+1:ℕ):ℝ))*log (↑(p+1:ℕ):ℝ) := by
      have := mass_nn n X M p;gcongr
    _ = _ := by ring

lemma walk {n X M b B : ℕ} (hb : 1 < b) (hle : b ≤ B)
    (hc : ∀ p ∈ small B, M.Coprime p)
    {e : ℝ} {up : Bool} (a : ℕ)
    (he : ∀ p, b ≤ p → p+1 ∈ small B → ∀ r,
      drift (!up) n X (M*(p+1)) r p ≤ mass n X (M*(p+1)) p*e) :
    mass n X M B ≤ mass n X M b ∧
    (mass n X M b - mass n X M B)*log b ≤ mass n X M b*(2*(Sift.V B-Sift.V b)) ∧
    drift up n X M a B ≤ drift up n X M a b + (mass n X M b - mass n X M B)*e := by
  induction B,hle using Nat.le_induction with
  | base => simp
  | succ p hbp ih =>
    have hm := small_mono (Nat.le_succ p)
    obtain ⟨h1,h2,h3⟩ := ih (fun q hq => hc q (hm hq)) (fun i hi h => he i hi (hm h))
    have hv : Sift.V p ≤ Sift.V (p+1) := by
      have := W_mono (Nat.le_succ p)
      unfold W at this
      linarith
    by_cases hp : p+1 ∈ small (p+1)
    · have h4 := step_limit hp hb hbp n X M
      have h5 := drift_step hp (hc _ hp) a (he p hbp hp)
      have h6 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*(Sift.V (p+1)-Sift.V p) by linarith)
      refine ⟨le_trans ?_ h1,by linarith,by linarith⟩
      rw [←sub_nonneg,mass_step hp]
      exact mul_nonneg (by positivity) (mass_nn ..)
    · have hh : small (p+1) = small p := by
        apply Subset.antisymm _ hm
        intro q hq
        have hne : q ≠ p+1 := by rintro rfl; contradiction
        obtain ⟨hl,h⟩ := small_spec.mp hq
        exact small_spec.mpr ⟨by omega,h⟩
      have hd : mass n X M (p+1) = mass n X M p := by rw [mass,hh,mass]
      have hf : drift up n X M a (p+1) = drift up n X M a p := by rw [drift,hh,hd,drift]
      rw [hf,hd]
      exact ⟨h1,h2.trans (mul_le_mul_of_nonneg_left (by linarith) (mass_nn ..)),h3⟩

end
end A270706.Grid
