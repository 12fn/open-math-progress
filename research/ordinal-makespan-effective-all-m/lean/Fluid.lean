import Effective

open Finset
namespace OrdinalSched
variable {m K N L : ℕ} {r : ℝ}

def shareCosts (m K : ℕ) : Set ℝ :=
  {r | ∃ (a : ℕ → Fin m) (f : Fin m → ℝ), (∀ i, 0 ≤ f i) ∧
    ∑ i, f i = 1 ∧ fluid a K f (fun _ => r)}

noncomputable def fluidRatio (m K : ℕ) := sInf (shareCosts m K)

theorem finite_lb (hr : r ∈ shareCosts m K) : finiteRatio m K ≤ r := by
  obtain ⟨a,f,hf,_,h⟩ := hr
  have hh : horizon a K r := by
    intro p hp dec b fit i
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (hf i)
      (sub_nonneg.mpr (capacity fit)))) (h p hp dec b fit i)
  exact csInf_le ⟨0,by rintro _ ⟨_,h'⟩; exact horizon_zero h'⟩ ⟨a,hh⟩

theorem from_finite (hm : 0 < m) (hk : 0 < K) (hn : 0 < N) :
    finiteRatio m (K+N) + loss m K N ∈ shareCosts m K := by
  obtain ⟨a,ha⟩ := attained hm (K+N)
  obtain ⟨pos,one,_,_⟩ := freq_rules a K hn
  refine ⟨a,_,pos,one,fun p hp dec b fit i => ?_⟩
  exact (residual ha hk hn p hp dec b fit i).trans
    (add_le_add_right ((improve ha hk hn i).trans (min_le_left _ _)) _)

theorem share_nonempty (hm : 0 < m) (hk : 0 < K) : (shareCosts m K).Nonempty :=
  ⟨_,from_finite hm hk Nat.one_pos⟩

theorem share_lower (hm : 0 < m) (hk : 0 < K) : fluidRatio m K ≤ ratio m := by
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨n,hn⟩ := exists_nat_gt (((m:ℝ)*(K + (m:ℝ) - 1))/ε)
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast hk
  have D : 0 < (K:ℝ) + (↑(n+1 : ℕ):ℝ) + m - 1 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have bound : loss m K (n+1) ≤ ε := by
    unfold loss
    rw [div_le_iff₀ D, ← div_le_iff₀' ep]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := (strong_bound hm hk (Nat.succ_pos n)).1
  exact (csInf_le ⟨finiteRatio m K,fun _ hr => finite_lb hr⟩
    (from_finite hm hk (Nat.succ_pos n))).trans (add_le_add (sub_nonneg.mp h) bound)

-- Round the target proportions to a prescribed denominator, then rebuild the block.
theorem grid_plan (hr : r ∈ shareCosts m K) (hl : 0 < L) :
    ∃ u : ℕ → Fin m, repeats u K L ∧
      competitive u (r + m / (L:ℝ) + m / ((K:ℝ)+1)) := by
  obtain ⟨a,f,pos,one,h⟩ := hr
  obtain ⟨w,hw⟩ := capped pos one
  let g := freq w 0 L
  obtain ⟨gp,gs,gd,_⟩ := freq_rules w 0 hl
  have gc (i) : g i ≤ f i + 1 / (L:ℝ) := by
    have c := Nat.ceil_lt_add_one (mul_nonneg (pos i) (Nat.cast_nonneg (α := ℝ) L))
    have j : ((profile w).c i L : ℝ) ≤ ↑⌈f i * L⌉₊ := by exact_mod_cast hw i L
    unfold g freq rc
    simp only [zero_add]
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact j.trans c.le
  have ok : fluid a K g (fun _ => r + m / (L:ℝ)) := by
    intro p hp dec b fit i
    have s := capacity fit
    have hi := mul_le_mul_of_nonneg_right (gc i) (sub_nonneg.mpr s)
    have j := mul_le_mul_of_nonneg_left (sum_nonneg (s := range K) (fun j _ => hp j))
      (show 0 ≤ 1 / (L:ℝ) by positivity)
    have e : (1 / (L:ℝ)) * m = m / (L:ℝ) := by ring
    linarith [h p hp dec b fit i]
  obtain ⟨u,_,per,good⟩ := install gp gs (fun i => ⟨_,gd i⟩) hl
    (fun _ => le_rfl) ok
  exact ⟨u,per,good⟩

theorem fluid_bound (hm : 0 < m) (hk : 0 < K) :
    finiteRatio m K ≤ fluidRatio m K ∧ fluidRatio m K ≤ ratio m ∧
    ratio m ≤ fluidRatio m K + m / ((K:ℝ)+1) := by
  refine ⟨le_csInf (share_nonempty hm hk) (fun _ h => finite_lb h),share_lower hm hk,?_⟩
  apply sub_le_iff_le_add.mp
  apply le_csInf (share_nonempty hm hk)
  intro r hr
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨n,hn⟩ := exists_nat_gt ((m:ℝ)/ε)
  have pos := Nat.succ_pos n
  have e : (m:ℝ) / (↑(n+1 : ℕ):ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity), ← div_le_iff₀' ep]
    push_cast; linarith
  obtain ⟨u,_,ok⟩ := grid_plan hr pos
  have le : ratio m ≤ _ := csInf_le
    ⟨0,by rintro _ ⟨_,h'⟩; exact horizon_zero (restrict 0 h')⟩ ⟨u,ok⟩
  linarith

theorem short_word {ε : ℝ} (hm : 0 < m) (ep : 0 < ε) :
    let K := ⌈2*(m:ℝ)/ε⌉₊
    ∃ u : ℕ → Fin m, repeats u K K ∧ competitive u (fluidRatio m K + ε) := by
  intro K
  have k : 2*(m:ℝ)/ε ≤ K := Nat.le_ceil _
  have hk : 0 < K := by exact_mod_cast (lt_of_lt_of_le (show (0:ℝ) < _ by positivity) k)
  have e1 : (m:ℝ)/K ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ ep).mp k]
  have e2 : (m:ℝ)/((K:ℝ)+1) < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_le_iff₀ ep).mp k]
  have l : fluidRatio m K < fluidRatio m K + ε - m / (K:ℝ) - m / ((K:ℝ)+1) := by
    linarith
  obtain ⟨r,hr,lt⟩ := exists_lt_of_csInf_lt (share_nonempty hm hk) l
  obtain ⟨u,per,ok⟩ := grid_plan hr hk
  exact ⟨u,per,competitive_mono ok (by linarith)⟩

#print axioms fluid_bound
#print axioms grid_plan
#print axioms short_word
end OrdinalSched
