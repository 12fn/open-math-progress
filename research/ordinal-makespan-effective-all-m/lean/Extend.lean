import Tail

open Finset
namespace OrdinalSched
variable {m K N H : ℕ} {a : ℕ → Fin m} {r : ℝ}

-- A simultaneous bound charging machine i a fraction of the entire unused volume.
def fluid (a : ℕ → Fin m) (K : ℕ) (f z : Fin m → ℝ) : Prop :=
  ∀ p : ℕ → ℝ, (∀ j, 0 ≤ p j) → Antitone p →
    ∀ b : ℕ → Fin m, (∀ i, work b K p i ≤ 1) → ∀ i,
    work a K p i + f i * (m - ∑ j ∈ range K, p j) ≤ z i

def splice (a : ℕ → Fin m) (K : ℕ) (w : ℕ → Fin m) (j : ℕ) :=
  if j < K then a j else w (j-K)

def repeats (a : ℕ → Fin m) (K N : ℕ) : Prop := ∀ j, a (K+(N+j)) = a (K+j)

theorem normalized {u : ℕ → Fin m} (L : ℕ)
    (h : ∀ (n : ℕ), L ≤ n → ∀ p : ℕ → ℝ, (∀ j, 0 ≤ p j) → Antitone p →
      ∀ b : ℕ → Fin m, (∀ i, work b n p i ≤ 1) → ∀ i, work u n p i ≤ r) :
    competitive u r := by
  apply (equivalence u r).mpr
  intro X g t f i
  obtain ⟨b,rfl⟩ := word t
  obtain ⟨n,e⟩ := finiteEnds X
  have e' : ends X (L+n) := fun j hj => (e j hj).trans (by omega)
  have nonneg (j : ℕ) : 0 ≤ price X (j+1) := by
    rw [← (ev X).map_zero]
    apply eval_mono g
    intro k
    simp [unitAt]; split <;> norm_num
  rw [byJob u X (L+n) e']
  exact h (L+n) (by omega) _ nonneg (fun _ _ le => ordered g (by omega)) b
    (fun l => by rw [← byJob b X _ e' l]; exact f l) i

theorem install {f z : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) (one : ∑ i, f i = 1)
    (den : ∀ i, ∃ u : ℕ, f i * N = u) (hn : 0 < N) (hz : ∀ i, z i ≤ r)
    (good : fluid a K f z) :
    ∃ u, (∀ j < K, u j = a j) ∧ repeats u K N ∧ competitive u (r + m / ((K:ℝ)+1)) := by
  obtain ⟨w,per,hw⟩ := block hf one den hn
  refine ⟨splice a K w, fun j hj => if_pos hj, ?_, ?_⟩
  · intro j
    simp [splice, per]
  apply normalized (K+1)
  intro n hn' p hp dec b fit i
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ n by omega)
  have vol := capacity fit
  have first : p K ≤ m / ((K:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    calc
      _ = ∑ _j ∈ range (K+1), p K := by simp
      _ ≤ ∑ j ∈ range (K+1), p j :=
        sum_le_sum (fun j hj => dec (Nat.le_of_lt_succ (mem_range.mp hj)))
      _ ≤ ∑ j ∈ range (K+t), p j :=
        sum_le_sum_of_subset_of_nonneg (range_mono hn') (fun j _ _ => hp j)
      _ ≤ _ := vol
  have pre := good p hp dec b
    (fun l => (work_mono b hp l (Nat.le_add_right K t)).trans (fit l)) i
  have tail := quota_work hw i t (p := fun j => p (K+j)) (fun j _ => hp _)
    (fun _ _ h => dec (Nat.add_le_add_left h K)) (hp _)
  have eq : work (splice a K w) K p i = work a K p i := by
    apply sum_congr rfl
    intro j hj
    simp [splice, mem_range.mp hj]
  rw [work_add, eq, show (fun j => splice a K w (K+j)) = w by funext j; simp [splice]]
  rw [sum_range_add] at vol
  simp only [Nat.add_zero] at tail
  have hmass := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr vol) (hf i)
  linarith [hz i]

noncomputable def freq (a : ℕ → Fin m) (K N : ℕ) (i : Fin m) :=
  rc (profile (fun j => a (K+j))) i N / N

theorem freq_rules (a : ℕ → Fin m) (K : ℕ) (hn : 0 < N) :
    (∀ i, 0 ≤ freq a K N i) ∧ ∑ i, freq a K N i = 1 ∧
    (∀ i, freq a K N i * N = rc (profile (fun j => a (K+j))) i N) ∧
    (∀ i, freq a K N i ≤ 1) := by
  have pos (i) : 0 ≤ freq a K N i := by unfold freq rc; positivity
  have one : ∑ i, freq a K N i = 1 := by
    unfold freq rc
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, Schedule.total]
    exact mul_inv_cancel₀ (by positivity)
  refine ⟨pos,one,fun i => div_mul_cancel₀ _ (by positivity),fun i => ?_⟩
  rw [← one]
  exact single_le_sum (f := freq a K N) (fun j _ => pos j) (mem_univ i)

noncomputable def loss (m K N : ℕ) := (m:ℝ) * (K + (m:ℝ) - 1) / ((K:ℝ) + N + m - 1)

theorem residual (h : horizon a (K+N) r) (hk : 0 < K) (hn : 0 < N) :
    fluid a K (freq a K N) (fun i => r + freq a K N i * loss m K N) := by
  intro p hp dec b fit i
  let P := ∑ j ∈ range K, p j
  let D := (K:ℝ) + N + m - 1
  let d := ((m:ℝ)-P) / D
  have posK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have posN : (0:ℝ) < N := by positivity
  have posM : (0:ℝ) ≤ m := by positivity
  have posD : 0 < D := by unfold D; linarith
  have nonP : 0 ≤ P := sum_nonneg (fun j _ => hp j)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (capacity fit)) posD.le
  have eq : d * D = m - P := div_mul_cancel₀ _ posD.ne'
  obtain ⟨c,hc⟩ := test_pack hp dec (H := K+N) fit hd (by
    push_cast
    change P + D*d ≤ m
    rw [mul_comm,eq]; linarith)
  have high := h _ (fun j => hd.trans (above _ _ _ _)) (test_dec dec K d) c hc i
  rw [work_add] at high
  have pre : work a K p i ≤ work a K (test p K d) i := by
    apply work_le
    intro j hj
    simp [test,hj]
  have tail := work_le (fun j => a (K+j)) N i (p := fun _ => d)
    (q := fun j => test p K d (K+j)) (fun j _ => above _ _ _ _)
  obtain ⟨pos,_,count,_⟩ := freq_rules a K hn
  rw [work_const, ← count] at tail
  have basic := (add_le_add pre tail).trans high
  have bound : (K + (m:ℝ) - 1)*d ≤ loss m K N := by
    have ht : d ≤ m / D := div_le_div_of_nonneg_right (by linarith) posD.le
    apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ K + (m:ℝ) - 1 by linarith)).trans
    unfold loss D
    exact le_of_eq (by ring)
  change work a K p i + freq a K N i * (m - P) ≤ _
  rw [← eq]
  unfold D
  linarith [mul_le_mul_of_nonneg_left bound (pos i)]

end OrdinalSched
