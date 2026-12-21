import Extend

open Finset
namespace OrdinalSched
variable {m K N H : ℕ} {a : ℕ → Fin m} {r : ℝ}

noncomputable def finiteRatio (m H : ℕ) := sInf {r | ∃ a : ℕ → Fin m, horizon a H r}
noncomputable def ratio (m : ℕ) := sInf {r | ∃ a : ℕ → Fin m, competitive a r}

theorem restrict (H : ℕ) (h : competitive a r) : horizon a H r := by
  intro p hp dec b fit i
  simpa using h H p (fun j _ => hp j) (fun j k h _ => dec h) b 1 one_pos fit i

theorem horizon_zero (h : horizon a H r) : 0 ≤ r := by
  simpa [work] using h (fun _ => 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    a (by simp [work]) (a 0)

theorem horizon_max (a : ℕ → Fin m) (H : ℕ) : horizon a H m := by
  intro p hp dec b fit i
  apply le_trans _ (capacity fit)
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact hp j

theorem attained (hm : 0 < m) (H : ℕ) :
    ∃ a : ℕ → Fin m, horizon a H (finiteRatio m H) := by
  let worst := fun a : ℕ → Fin m => sInf {r | horizon a H r}
  have valid (u : ℕ → Fin m) : horizon u H (worst u) := by
    intro p hp dec b fit i
    exact le_csInf ⟨_, horizon_max u H⟩ (fun _ h => h p hp dec b fit i)
  let ext := fun (w : Fin H → Fin m) (j : ℕ) => if h : j < H then w ⟨j,h⟩ else ⟨0,hm⟩
  have : Nonempty (Fin H → Fin m) := ⟨fun _ => ⟨0,hm⟩⟩
  obtain ⟨w,_,hw⟩ := exists_min_image univ (fun w => worst (ext w)) univ_nonempty
  have lo : worst (ext w) ≤ finiteRatio m H := by
    unfold finiteRatio
    refine le_csInf ⟨_, ext w, horizon_max _ H⟩ ?_
    rintro r ⟨u,hu⟩
    let v : Fin H → Fin m := fun j => u j
    apply (hw v (mem_univ v)).trans
    unfold worst
    refine csInf_le ⟨0,fun _ h => horizon_zero h⟩ ?_
    intro p hp dec b fit i
    have eq : work (ext v) H p i = work u H p i := by
      apply sum_congr rfl
      intro j hj
      simp [ext, v, mem_range.mp hj]
    rw [eq]
    exact hu _ hp dec b fit i
  exact ⟨ext w,fun p hp dec b fit i => (valid _ p hp dec b fit i).trans lo⟩

theorem improve (h : horizon a (K+N) r) (hk : 0 < K) (hn : 0 < N) (i : Fin m) :
    freq a K N i * loss m K N ≤
      min (loss m K N) (r * (K + (m:ℝ) - 1) / N) := by
  obtain ⟨_,_,count,le⟩ := freq_rules a K hn
  have k : (1:ℝ) ≤ K := by exact_mod_cast hk
  have pos : (0:ℝ) < N := by positivity
  have q : 0 ≤ K + (m:ℝ) - 1 := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have D : (0:ℝ) < K + (N:ℝ) + m - 1 := by linarith
  apply le_min
  · exact mul_le_of_le_one_left (div_nonneg (mul_nonneg (Nat.cast_nonneg _) q) D.le) (le i)
  let d := (m:ℝ)/(K + (N:ℝ) + m - 1)
  have hd : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) D.le
  obtain ⟨b,hb⟩ := test_pack (p := fun _ => (0:ℝ)) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (H := K+N) (K := 0) (b := a) (by simp [work]) hd
    (by simp [d, mul_div_cancel₀ _ D.ne'])
  have uniform := h (fun _ => d) (fun _ => hd) (fun _ _ _ => le_rfl) b (by
    rw [show (fun _ => d) = test (fun _ => 0) 0 d by funext; simp [test]]
    exact hb) i
  rw [work_add,work_const,work_const,← count] at uniform
  have nonneg : 0 ≤ rc (profile a) i K * d := mul_nonneg (Nat.cast_nonneg _) hd
  have c : freq a K N i * N * d ≤ r := by linarith
  rw [le_div_iff₀ pos]
  apply le_trans _ (mul_le_mul_of_nonneg_right c q)
  unfold d loss
  exact le_of_eq (by ring)

theorem extend (h : horizon a (K+N) r) (hk : 0 < K) (hn : 0 < N) :
    ∃ u, (∀ j < K, u j = a j) ∧ repeats u K N ∧
      competitive u (r + min (loss m K N) (r * (K + (m:ℝ) - 1) / N) + m / ((K:ℝ)+1)) := by
  obtain ⟨pos,one,count,_⟩ := freq_rules a K hn
  exact install pos one (fun i => ⟨_, count i⟩) hn
    (fun i => add_le_add_right (improve h hk hn i) r) (residual h hk hn)

theorem strong_bound (hm : 0 < m) (hk : 0 < K) (hn : 0 < N) :
    0 ≤ ratio m - finiteRatio m (K+N) ∧
    ratio m - finiteRatio m (K+N) ≤ m / ((K:ℝ)+1) +
      min (loss m K N) (finiteRatio m (K+N) * (K + (m:ℝ) - 1) / N) := by
  obtain ⟨a,h⟩ := attained hm (K+N)
  obtain ⟨u,_,_,ok⟩ := extend h hk hn
  constructor
  · apply sub_nonneg.mpr
    unfold ratio
    refine le_csInf ⟨_, u, ok⟩ ?_
    rintro r ⟨v,hv⟩
    exact csInf_le ⟨0,by rintro _ ⟨_,h'⟩; exact horizon_zero h'⟩ ⟨v,restrict _ hv⟩
  · have le : ratio m ≤ _ := csInf_le
      ⟨0,by rintro _ ⟨_,h'⟩; exact horizon_zero (restrict 0 h')⟩ ⟨u,ok⟩
    linarith

theorem target (hm : 0 < m) (hk : 0 < K) (lt : K < H) :
    0 ≤ ratio m - finiteRatio m H ∧
    ratio m - finiteRatio m H ≤ m / ((K:ℝ)+1) +
      (m:ℝ) * (K + (m:ℝ)) / ((H:ℝ) - K + m) := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  obtain ⟨lo,hi⟩ := strong_bound hm hk (show 0 < N by omega)
  refine ⟨lo, hi.trans (add_le_add_right ((min_le_left _ _).trans ?_) _)⟩
  have k : (1:ℝ) ≤ K := by exact_mod_cast hk
  push_cast
  rw [add_sub_cancel_left]
  apply div_le_div₀ (by positivity) _ (by positivity)
  · linarith
  · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

#print axioms extend
#print axioms strong_bound
#print axioms target
end OrdinalSched
