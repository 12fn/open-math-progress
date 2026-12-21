import Ratio

open Finset
namespace OrdinalSched
variable {m K N H : ℕ}

theorem atMostTwo (hm : 0 < m) (H : ℕ) : finiteRatio m H ≤ 2 := by
  let f : Fin m → ℝ := fun _ => 1 / (m:ℝ)
  have pos (i) : 0 ≤ f i := by unfold f; positivity
  have sum : ∑ i, f i = 1 := by simp [f, hm.ne']
  have den (i) : ∃ u : ℕ, f i * m = u := ⟨1,by simp [f, hm.ne']⟩
  obtain ⟨w,_,hw⟩ := block pos sum den hm
  have ok : competitive w 2 := by
    apply normalized 1
    intro n hn p hp dec b fit i
    have first : p 0 ≤ 1 := by
      simpa [work] using ((work_mono b hp (b 0) hn).trans (fit (b 0)))
    have mass := mul_le_mul_of_nonneg_left (capacity fit) (pos i)
    have eq : f i * m = 1 := by simp [f, hm.ne']
    linarith [quota_work hw i n (fun j _ => hp j) dec (hp _)]
  exact csInf_le ⟨0,by rintro _ ⟨_,h⟩; exact horizon_zero h⟩ ⟨w,restrict H ok⟩

theorem competitive_mono {u : ℕ → Fin m} {r s : ℝ} (h : competitive u r) (le : r ≤ s) :
    competitive u s := by
  intro n p hp dec b M pos fit i
  exact (h n p hp dec b M pos fit i).trans (mul_le_mul_of_nonneg_right le pos.le)

-- Both an interval certificate and a single eventually periodic witness.
theorem effective {ε : ℝ} (hm : 0 < m) (ep : 0 < ε) (small : ε ≤ 1) :
    let K := ⌈2*(m:ℝ)/ε⌉₊
    let N := ⌈4*(K + (m:ℝ) - 1)/ε⌉₊
    ((K:ℝ)+N ≤ 16*(m:ℝ)/ε^2) ∧
    (0 ≤ ratio m - finiteRatio m (K+N) ∧ ratio m - finiteRatio m (K+N) ≤ ε) ∧
    ∃ a u : ℕ → Fin m, horizon a (K+N) (finiteRatio m (K+N)) ∧
      (∀ j < K, u j = a j) ∧ repeats u K N ∧
      competitive u (finiteRatio m (K+N) + ε) := by
  intro K N
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have k : 2*(m:ℝ)/ε ≤ K := Nat.le_ceil _
  have hk : 0 < K := by exact_mod_cast (lt_of_lt_of_le (show (0:ℝ) < _ by positivity) k)
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast hk
  have t : 0 < K + (m:ℝ) - 1 := by linarith
  have n : 4*(K + (m:ℝ) - 1)/ε ≤ N := Nat.le_ceil _
  have hn : 0 < N := by exact_mod_cast (lt_of_lt_of_le (show (0:ℝ) < _ by positivity) n)
  have k' := (div_le_iff₀ ep).mp k
  have n' := (div_le_iff₀ ep).mp n
  have e1 : (m:ℝ) / (K + (1:ℝ)) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  let r := finiteRatio m (K+N)
  have e2 : min (loss m K N) (r * (K + (m:ℝ) - 1) / N) ≤ ε/2 := by
    apply (min_le_right _ _).trans
    rw [div_le_iff₀ (by positivity)]
    have r2 : r ≤ 2 := atMostTwo hm _
    linarith [mul_le_mul_of_nonneg_right r2 t.le]
  refine ⟨?_, ?_, ?_⟩
  · have ku : (K:ℝ) < 2*m/ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have nu : (N:ℝ) < 4*(K + (m:ℝ) - 1)/ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have ku' := (lt_div_iff₀ ep).mp (sub_lt_iff_lt_add.mpr ku)
    have nu' := (lt_div_iff₀ ep).mp (sub_lt_iff_lt_add.mpr nu)
    have a : (K:ℝ)*ε ≤ 3*m := by linarith
    have b : (K + (m:ℝ) - 1)*ε ≤ 3*m := by
      linarith [mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ m by positivity)]
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left small (show 0 ≤ (K:ℝ)*ε by positivity),
      mul_le_mul_of_nonneg_right nu'.le ep.le, mul_le_mul_of_nonneg_right small ep.le]
  · obtain ⟨lo,hi⟩ := strong_bound hm hk hn
    exact ⟨lo, hi.trans ((add_le_add e1 e2).trans (by linarith))⟩
  · obtain ⟨a,h⟩ := attained hm (K+N)
    obtain ⟨u,p,q,ok⟩ := extend h hk hn
    refine ⟨a,u,h,p,q,competitive_mono ok ?_⟩
    unfold r at e2
    linarith

#print axioms effective
end OrdinalSched
