import Local12
namespace A239428.Sift
open OMA.S_oeis_a239428
open Nat hiding log
open Finset Filter
open Real (log)

def Runs := ∀ H : ℕ, ∃ x : ℕ, ∀ i ≤ H, (intervalCount (x+i)).Prime

theorem many_adjacent (h : Runs) (B D M : ℕ) :
    ∃ b > B, ∀ n ∈ Ioc b (b+D), M < a n := by
  obtain ⟨x,hx⟩ := h (2*(B+M+1)+D)
  have hp := pos_of_good (hx 0 (by omega))
  refine ⟨2*(x+B+M+1),by omega,?_⟩
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have hs : Icc x (x+M) ⊆ reps n := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    have he := hx (k-x) (by omega)
    have hf := hx (n-k-x) (by omega)
    rw [Nat.add_sub_of_le h₁] at he
    rw [Nat.add_sub_of_le (by omega)] at hf
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he,hf⟩
  apply lt_of_lt_of_le _ (card_le_card hs)
  rw [Nat.card_Icc]
  omega

theorem gate_of_gap {H N x : ℕ} (hN : 1 ≤ N)
    (hh : ∀ x : ℕ, ∃ i ≤ H, ¬(intervalCount (x+i)).Prime) (hx : x ∈ enters N) :
    ∃ j ∈ Icc 1 H, ∃ b : Bool, gateAt j b x := by
  obtain ⟨hl,hu,hp,_⟩ := enter_info hN hx
  by_contra! h
  have he : ∀ j ≤ H, intervalCount (x+j) = intervalCount x := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have ha : ¬ (x+(j+1)).Prime := h _ (mem_Icc.mpr ⟨by omega,hj⟩) false
      have hb : ¬ (2*(x+(j+1))-1).Prime := h _ (mem_Icc.mpr ⟨by omega,hj⟩) true
      have hh := step_eq (x+j) (by omega)
      rw [show 2*(x+j)+1=2*(x+(j+1))-1 by omega,add_assoc,if_neg ha,if_neg hb] at hh
      exact hh.trans (ih (by omega))
  obtain ⟨i,hi,hh'⟩ := hh x
  exact hh' ((he _ hi).symm ▸ hp)

theorem gate_set {H Y N : ℕ} (hh : ∀ x : ℕ, ∃ i ≤ H, ¬(intervalCount (x+i)).Prime)
    (hH : 0 < H) (hy : 2*H+8 ≤ Y) (hn : N = Y^100)
    (hm : (N:ℝ)/2 ≤ (enters N).card * log N ^ 2) :
    ∃ A ⊆ good N (2*N),
      (∀ q ∈ primes (2*H+8) Y, (support A q).card + 2 ≤ q) ∧
      (1/(40000*(H:ℝ)))*N ≤ A.card * log Y ^ 2 := by
  let J := Icc 1 H ×ˢ (univ : Finset Bool)
  let C := fun z : ℕ × Bool => (enters N).filter (gateAt z.1 z.2)
  have hY : Y ≤ N := hn.symm ▸ Nat.le_self_pow (by decide) Y
  have hj : J.card = H*2 := by simp [J,Nat.card_Icc]
  have hs : enters N ⊆ J.biUnion C := by
    intro x hx
    obtain ⟨j,hj,b,hb⟩ := gate_of_gap (by omega) hh hx
    exact mem_biUnion.mpr ⟨(j,b),mem_product.mpr ⟨hj,mem_univ _⟩,mem_filter.mpr ⟨hx,hb⟩⟩
  have hc : (enters N).card ≤ ∑ z ∈ J, (C z).card :=
    (card_le_card hs).trans card_biUnion_le
  obtain ⟨z,hz,hmx⟩ := exists_max_image J (fun z => (C z).card)
    (card_pos.mp (by rw [hj];omega))
  have ht := hc.trans (sum_le_card_nsmul J _ _ hmx)
  rw [smul_eq_mul,hj] at ht
  refine ⟨C z,(filter_subset ..).trans (filter_subset ..),?_,?_⟩
  · intro p hp
    have hj' := mem_Icc.mp (mem_product.mp hz).1
    obtain ⟨ha,hb,hc⟩ := prime_info.mp hp
    apply two_roots (j := z.1) (b := z.2) ha (by omega) (by omega)
    intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    have he := enter_info (by omega) hx
    exact ⟨by omega,he.2.2.2,hg⟩
  · have he : ((enters N).card:ℝ) ≤ (H:ℝ)*2*(C z).card := by exact_mod_cast ht
    have hl : log N = 100*log Y := by rw [hn,Nat.cast_pow,Real.log_pow]; norm_num
    rw [hl] at hm
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hm,mul_le_mul_of_nonneg_right he (sq_nonneg (log Y))]

theorem dense_of_no_runs (hh : ¬Runs) :
    ∃ d : ℝ, 0 < d ∧ ∀ M : ℕ, ∀ᶠ Y : ℕ in atTop,
      d*(Y:ℝ)^100 ≤ ((high (Y^100) M).card:ℝ) := by
  unfold Runs at hh
  push Not at hh
  obtain ⟨H,hH⟩ := hh
  have hp : 0 < H := by
    obtain ⟨i,hi,hn⟩ := hH 4
    by_contra! h
    rw [show i=0 by omega] at hn
    exact hn (by decide)
  let K := 2*H+8
  let c : ℝ := 1/(40000*(H:ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hf := factor_pos K
  obtain ⟨L',hL'⟩ := exists_nat_gt (2048/(c*factor K))
  let L := max K L'
  have hl : K ≤ L := le_max_left .. 
  have hL : 2048 ≤ (L:ℝ)*(c*factor K) :=
    (div_le_iff₀ (by positivity)).mp (hL'.le.trans (by exact_mod_cast le_max_right K L'))
  have hf' := factor_pos L
  refine ⟨c^2*factor L^2/96,by positivity,?_⟩
  intro M
  have he := (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually enter_many
  obtain ⟨B,hB⟩ := exists_nat_gt (32*(M:ℝ)/c^2)
  filter_upwards [he,eventually_ge_atTop B,eventually_ge_atTop L] with Y hy hb hy'
  have hY : 0 < Y := by unfold K at *; omega
  have hh : 2*H+8 ≤ Y := hl.trans hy'
  obtain ⟨A,ha,hs,hc'⟩ := gate_set hH hp hh rfl hy
  have hm : 32*(M:ℝ)*log Y^4 ≤ c^2*↑(Y^100 : ℕ) := by
    have ht : 32*(M:ℝ) ≤ (Y:ℝ)*c^2 :=
      (div_le_iff₀ (by positivity)).mp (hB.le.trans (by exact_mod_cast hb))
    have hj : log Y ^ 4 ≤ (Y:ℝ)^4 :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg Y) (Real.log_le_self (by positivity)) _
    calc
      _ ≤ (Y:ℝ)*c^2 * (Y:ℝ)^4 := by gcongr
      _ = c^2 * (Y:ℝ)^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.pow_le_pow_right hY (by decide : 5 ≤ 100)) (sq_nonneg c)
  have hd := density (by unfold K;omega : 8 ≤ K) hl hy'
    (Nat.pow_le_pow_right hY (by decide : 80 ≤ 100)) ha hs hc' hc hL hm
  rwa [Nat.cast_pow] at hd
end A239428.Sift
