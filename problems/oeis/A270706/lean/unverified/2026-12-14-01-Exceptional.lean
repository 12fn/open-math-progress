import MainTerm
namespace A270706.Smooth
open Finset Real Curve
noncomputable section

def loss (X L : ℕ) : ℝ := 1+3*((X/L:ℕ)+1:ℝ)

lemma half_small {n X L : ℕ} (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L)
    (hf : ¬DoubleRep n) : half n X ≤ loss X L := by
  have hs : side 1 X ⊆ center X := subset_union_left
  have hh : ∑ x ∈ side 1 X, total (shift n x).toNat ≤ plainSum n X := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro x hx _
    have h := (mem_filter.mp (center_active hn hx)).2.2
    have := shift_mod n x
    rw [←half_card (show (shift n x).toNat % 8 = 1 by omega)]
    positivity
  have hb := hh.trans (plain_bound hn hl hL hf).2
  have hb' := Int.cast_le (R := ℝ) |>.mpr hb
  rw [side,pointsIn_sum] at hb'
  simp only [start,if_true,zero_add,Int.cast_sum] at hb'
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at hb'
  unfold half loss remN
  linarith

def debit (X L K : ℕ) : ℝ := loss X L + 3840*K*penalty K

lemma force {n D X L K : ℕ} {u : Finset ℕ}
    (h : window n X D) (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L)
    (hx : X ≤ D) (hv : u ⊆ Icc 1 K) (hk : 2 ≤ K) (hK : K ≤ D)
    (hf : ¬DoubleRep n) :
    ∃ d ∈ mid D, ∃ j ≤ X, X*lead D u n ≤ debit X L K + 480 * |longRows n d j u| := by
  obtain ⟨d,hd,j,hj,he⟩ := forced_box h (lead D u n)
  refine ⟨d,hd,j,hj,?_⟩
  have hsub := hv.trans (Icc_subset_Icc le_rfl (hK.trans (mem_Ico.mp hd).1))
  have hh : |rect n d j - j*lead D u n| ≤ |longRows n d j u| + 8*K*penalty K := by
    rw [rect,←sum_sdiff hsub,add_sub_assoc]
    exact (abs_add_le ..).trans (add_le_add le_rfl (rect_low hd hj hx hv hk hK n))
  unfold debit
  linarith [half_small hn hl hL hf,neg_le_abs (half n X - X*lead D u n)]

theorem exceptional {E : Finset ℕ} {D X L K B : ℕ} {u : Finset ℕ}
    (h : ∀ n ∈ E, window n X D) (hn : ∀ n ∈ E, 3*X^4 ≤ n)
    (hl : 10*L^6 ≤ X) (hL : 0 < L) (hx : X ≤ D) (hb : 0 < B)
    (hu : Icc 1 B ⊆ u) (hv : u ⊆ Icc 1 K) (hk : 2 ≤ K) (hK : K ≤ D)
    (hf : ∀ n ∈ E, ¬DoubleRep n)
    {g : ℝ} (hg : 0 < g) (hm : ∀ n ∈ E, g + debit X L K ≤ X*lead D u n) :
    E.card*g^2 ≤ 960^2 * cost D X B := by
  have hc := cost_pos (show 0 < D by omega) X B
  rcases E.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,zero_mul]; positivity
  have he' : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr he
  have hh := discrepancy h hx hb hu hv hk hK
  have hp := sum_le_sum (s := E) (f := fun _ => g + 3840*K*penalty K)
    (g := fun n => |half n X - X*lead D u n|) (by
      intro n hn'
      have h₁ := hm n hn'
      unfold debit at h₁
      linarith [half_small (hn n hn') hl hL (hf n hn'),neg_le_abs (half n X - X*lead D u n)])
  rw [sum_const,nsmul_eq_mul] at hp
  have hv' : E.card*g ≤ 960*Real.sqrt (cost D X B*E.card) := by linarith
  have hs := pow_le_pow_left₀ (by positivity) hv' 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hs
  apply le_of_mul_le_mul_right _ he'
  linarith

end
end A270706.Smooth
