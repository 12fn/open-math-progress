import Open
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

open Mesh DivSum
open Loss (ample repeat_bound)
open LogBound (cut tails outer medium)
variable {J R : ℕ}
set_option maxRecDepth 6000
set_option exponentiation.threshold 6000
theorem count_shell {K H N D b w : ℕ} {F : Finset ℕ}
    (hw : 4096 ≤ w) (hK : K=2^w) (hk : (J+19) ≤ K) (hx : ample J K)
    (hj : 1000000000 ≤ J) (hbw : 2000000*w ≤ b)
    (hh : K^(J+18) ≤ H) (hh' : H ≤ K^(J+19)) (h₁₄ : 4*H^4 ≤ N) (h₃₂ : N ≤ 32*H^4)
    (hn : K^(4*J+73) ≤ N) (hNe : N = 2^b)
    (hshort : N ≤ K^(4*J+74)) (hb : (b+3)^128 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2)) (hd₀ : 8*N ≤ D^2)
    (hl : ∀ n ∈ F, N ≤ 2*n) (hf : ∀ n ∈ F, n < N ∧ rare n) : H*F.card ≤ N*(b+3)^423 := by
  have hn' := hNe.le
  obtain ⟨T,G,hG,ht,hT⟩ := initiate hj hbw (hNe ▸ h₃₂) hw hK (by omega) hh hb
    (by omega)
  have he : E (b+3) ≤ (b+3)^120 := E_bound (by omega)
  have hp : 0 < K := by omega
  have hp' : 0 < H := lt_of_lt_of_le (pow_pos hp _) hh
  have hn₀ : 0 < N := lt_of_lt_of_le (pow_pos hp _) hn
  let B := b+3
  have hB : 3 ≤ B := by unfold B; omega
  have hbk : B ≤ K := (Nat.le_self_pow (by decide : 128≠0) B).trans hb
  have hkh : K ≤ H := (Nat.le_self_pow (by omega : J+18 ≠ 0) K).trans hh
  let R := H/B^128
  obtain ⟨hr,hr',hr₁,hr₂⟩ := cut (by omega : 2 ≤ B) (hb.trans hkh)
  have hh₂ : 2*H^2 ≤ 2^b := by
    have hs : H^2 ≤ H^4 := Nat.pow_le_pow_right hp' (by decide)
    omega
  let P := Icc 1 D \ T
  let S := {q ∈ P | q ≤ R}
  let L := {q ∈ P | ¬q ≤ R}
  have hS (q) (h : q ∈ S) : K^2048 ≤ q ∧ q ≤ R := by
    obtain ⟨hq,h₁⟩ := mem_filter.mp h
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp hq
    exact ⟨le_of_not_ge (fun h => h₃ (ht (mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,h⟩))),h₁⟩
  have hL : L ⊆ Icc 1 D := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hL' : ∀ q ∈ L, R ≤ q := fun _ h => le_of_not_ge (mem_filter.mp h).2
  have hR : Mesh.har R ≤ (K:ℝ) := by
    have hu : R ≤ 2^b := by have := Nat.le_self_pow (by decide : 2≠0) H; omega
    exact (Mesh.har_mono hu).trans ((Mesh.har_pow b).trans
      (by exact_mod_cast (show b+1 ≤ K by unfold B at hbk; omega)))
  obtain ⟨W,hW,h₁⟩ := medium hj hh' hk hx hn hshort (by omega) hR hr'
    (Nat.one_le_pow 128 B (by omega)) hb hr₁ hS
  let V := {n ∈ range N | (H:ℝ)/(B:ℝ)^128 ≤ |Arc.part H n L|}
  have hv : H*V.card ≤ N*B^422 := outer hn₀ hp' hn' (le_refl B) hh₂ hd hd'
    hr hr₂ hL hL' (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have join : ∀ n ∈ F, n ∉ W → n ∉ V → n ∉ G → False := by
    intro n hf' hnW hnV hnG
    obtain ⟨hn₁,hn₂⟩ := hf n hf'
    have h : 2*H^4 ≤ n := by have := hl n hf';omega
    have h₂ := h₁ n (mem_range.mpr hn₁) hnW h
    push_cast at h₂
    have h₃ : |Arc.part H n L| ≤ (H:ℝ)/(B:ℝ)^128 :=
      le_of_not_ge fun hg => hnV (mem_filter.mpr ⟨mem_range.mpr hn₁,hg⟩)
    have h₄ := tails (by exact_mod_cast hB : (3:ℝ) ≤ B) (Nat.cast_pos.mpr hp')
      (by exact_mod_cast he : (E (b+3):ℝ) ≤ (B:ℝ)^120) (Nat.cast_nonneg _) h₂ h₃
    have h₅ : Arc.part H n S + Arc.part H n L = Arc.part H n P :=
      sum_filter_add_sum_filter_not P (fun q => q ≤ R) _
    rw [h₅] at h₄
    have hd₁ : (8*n).sqrt ≤ D := by
      have hh' := Nat.sqrt_le (8*n)
      by_contra! hlt
      have hlt' := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      rw [sq (8*n).sqrt] at hlt'
      omega
    exact h₄.not_ge (hT n D (by omega) hd₁ (by have := hl n hf'; omega) (by omega) hn₂ hnG)
  have hu : F ⊆ W ∪ V ∪ G := by
    intro n h
    simp only [mem_union]
    by_contra! he
    exact join n h he.1.1 he.1.2 he.2
  have hcard := (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) G.card))
  have htop : N ≤ N*B^422 := Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < B) _)
  have hG' : H*G.card ≤ N*B^422 := by
    rw [← hNe] at hG
    apply hG.trans
    rw [mul_comm 64, mul_assoc]
    apply Nat.mul_le_mul_left
    change 64*B ≤ _
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 64 ≤ B).trans (Nat.le_self_pow (by decide) _))
  apply (Nat.mul_le_mul_left H hcard).trans
  rw [mul_add,mul_add]
  apply (add_le_add (add_le_add (hW.trans htop) hv) hG').trans
  change N*B^422 + N*B^422 + N*B^422 ≤ N*B^423
  rw [← mul_two,← Nat.mul_succ,pow_succ B 422,← mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)
end
end A262954.Typical
