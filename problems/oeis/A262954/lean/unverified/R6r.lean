import R6q
open OMA.S_oeis_a262954
namespace A262954
namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}

theorem join_shell {K H N : ℕ} {F W V : Finset ℕ} (hk : (J+14) ≤ K)
    (ht : 4*H^4 ≤ N)
    (hf : ∀ n ∈ F, N ≤ 2*n) (hw : K^(J+1)*W.card ≤ N)
    (hv : K^(J+2)*V.card ≤ N)
    (hs : ∀ n ∈ F, n ∉ W → n ∉ V → n < 2*H^4) :
    K^J*F.card ≤ N := by
  have hp : 0 < K := by omega
  have hu : F ⊆ W ∪ V := by
    intro n h
    rw [mem_union]
    by_contra! he
    have := hs n h he.1 he.2
    have := hf n h
    omega
  have h₁ := (card_le_card hu).trans (card_union_le ..)
  have h₂ : 2*K^J ≤ K^(J+1) := by
    apply (Nat.mul_le_mul_right _ (show 2 ≤ K by omega)).trans
    rw [← pow_succ']
  have h₃ := h₂.trans (Nat.pow_le_pow_right hp (show (J+1) ≤ (J+2) by omega))
  have h₄ := (Nat.mul_le_mul_right _ h₂).trans hw
  have h₅ := (Nat.mul_le_mul_right _ h₃).trans hv
  linarith only [h₄,h₅,Nat.mul_le_mul_left (2*K^J) h₁]


theorem count_shell {K H N D b w : ℕ} {F : Finset ℕ}
    (hw : 4096 ≤ w) (hK : K=2^w) (hk : (J+14) ≤ K) (hx : ample J K)
    (hj : 1000000000 ≤ J) (hbw : 2000000*w ≤ b)
    (hh : K^(J+18) ≤ H) (hh' : H ≤ K^(J+19)) (h₁₄ : 4*H^4 ≤ N) (h₃₂ : N ≤ 32*H^4)
    (hn : K^(4*J+73) ≤ N) (hNe : N = 2^b)
    (hshort : N ≤ K^(4*J+74)) (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2)) (hd₀ : 8*N ≤ D^2)
    (hl : ∀ n ∈ F, N ≤ 2*n) (hf : ∀ n ∈ F, n < N ∧ smallCount n) : K^J*F.card ≤ N := by
  have hn' := hNe.le
  obtain ⟨T,E,he,ht,hT⟩ := starter hj hbw (hNe ▸ h₃₂) hw hK (by omega) hh
  have hp : 0 < K := by omega
  have hp' : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hn
  let R := K^(J+13)
  let P := Icc 1 D \ T
  let S := {q ∈ P | q ≤ R}
  let L := {q ∈ P | ¬q ≤ R}
  have hS (q) (h : q ∈ S) : K^2048 ≤ q ∧ q ≤ K^(J+13) := by
    obtain ⟨hq,h₁⟩ := mem_filter.mp h
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp hq
    exact ⟨le_of_not_ge (fun h => h₃ (ht (mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,h⟩))),h₁⟩
  have hL : L ⊆ Icc 1 D := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hL' : ∀ q ∈ L, K^(J+13) ≤ q := fun _ h => le_of_not_ge (mem_filter.mp h).2
  have hR : Mesh.har (K^(J+13)) ≤ (K:ℝ) := by
    have hu : K^(J+13) ≤ 2^b := (Nat.pow_le_pow_right hp
      (by omega : (J+13) ≤ (4*J+73))).trans (hn.trans hn')
    exact (Mesh.har_mono hu).trans ((Mesh.har_pow b).trans
      (by exact_mod_cast (show b+1 ≤ K by omega)))
  obtain ⟨W,hW,h₁⟩ := mediumbig hj hh' hk hx hn hshort hh hR hS
  let V := {n ∈ range N | (H:ℝ)/K^3 ≤ |Arc.part H n L|}
  have hv : K^(J+2)*V.card ≤ N := outer_big (by omega) hx hh hh' hn₀ hn' hb hd hd'
    hL hL' (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  apply join_shell hk h₁₄ hl hW hv
  intro n hf' hnW hnV
  obtain ⟨hn₁,hn₂⟩ := hf n hf'
  by_contra! h
  have h₂ := h₁ n (mem_range.mpr hn₁) hnW h
  have h₃ : |Arc.part H n L| ≤ (H:ℝ)/K^3 :=
    le_of_not_ge fun hg => hnV (mem_filter.mpr ⟨mem_range.mpr hn₁,hg⟩)
  have h₄ := tail_clear6 (by omega) hp' he h₂ h₃
  have h₅ : Arc.part H n S + Arc.part H n L = Arc.part H n P :=
    sum_filter_add_sum_filter_not P (fun q => q ≤ R) _
  rw [h₅] at h₄
  have hd₁ : (8*n).sqrt ≤ D := by
    have hh' := Nat.sqrt_le (8*n)
    by_contra! hlt
    have hlt' := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    rw [sq (8*n).sqrt] at hlt'
    omega
  exact h₄.not_ge (hT n D (by omega) hd₁ (by have := hl n hf'; omega) (by omega) hn₂)



end
end Loss


end A262954
