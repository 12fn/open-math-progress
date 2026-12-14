import R2x
open OMA.S_oeis_a262954
namespace A262954

namespace Moment
open Finset Sift
noncomputable section
open scoped Classical

theorem size_j {j : ℕ} (hj : 12 ≤ j) :
    120*(j+12)+1 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

theorem starter {w K H : ℕ} (hw : 4096 ≤ w) (hK : K=2^w) (hk : 400000001 ≤ K)
    (hh : H=K^1000000000) :
    ∃ T : Finset ℕ, ∃ E ≤ K, Icc 1 (K^2048) ⊆ T ∧
      ∀ n D : ℕ, H^4 ≤ n → (8*n).sqrt ≤ D → ¬GoalAt n →
        8*(E:ℝ)*Arc.part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  let j := Nat.log 2 w
  have hj : 12 ≤ j := Nat.le_log_of_pow_le (by decide) hw
  have hp : 0 < K := by omega
  have hl : 2^j ≤ w := Nat.pow_log_le_self _ (by omega)
  have hu : w < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have he : 2^(120*(j+12)+1) ≤ K := by rw [hK]; exact Nat.pow_le_pow_right (by decide) ((size_j hj).trans hl)
  have hc : K^2048 ≤ cutoff (j+12) := by
    rw [hK,← pow_mul,cutoff,pow_add]
    rw [pow_succ] at hu
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc' : cutoff (j+12) ≤ K^4096 := by
    rw [hK,← pow_mul,cutoff,pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hl)
  obtain ⟨T,ht,_,ht'⟩ := Arc.thin_tail (j+12)
  refine ⟨T,_,he,(Icc_subset_Icc_right hc).trans ht,?_⟩
  have hsize : 32*2^(120*(j+12)+1)*((cutoff (j+12))^65260)^2 ≤ H := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 32 ≤ K) he)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc' 65260) 2)).trans
    rw [hh,← pow_mul,← pow_mul,← sq K,← pow_add]
    exact Nat.pow_le_pow_right hp (by decide)
  intro n D hn hd hf
  push_cast
  exact ht' n H D hn hsize hd hf


theorem mass_count {K H N D b w : ℕ} {F : Finset ℕ}
    (hw : 4096 ≤ w) (hK : K=2^w) (hk : 400000001 ≤ K) (hx : taxOK K)
    (hh : H=K^1000000000) (hn : K^4400000000 ≤ N) (hn' : N ≤ 2^b)
    (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2)) (hd₀ : 8*N ≤ D^2)
    (hf : ∀ n ∈ F, n < N ∧ ¬GoalAt n) : K^370000000*F.card ≤ N := by
  obtain ⟨T,E,he,ht,hT⟩ := starter hw hK hk hh
  have hp : 0 < K := by omega
  have hp' : 0 < H := by rw [hh]; positivity
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hn
  let R := K^400000000
  let P := Icc 1 D \ T
  let S := {q ∈ P | q ≤ R}
  let L := {q ∈ P | ¬q ≤ R}
  have hS (q) (h : q ∈ S) : K^2048 ≤ q ∧ q ≤ K^400000000 := by
    obtain ⟨hq,h₁⟩ := mem_filter.mp h
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp hq
    exact ⟨le_of_not_ge (fun h => h₃ (ht (mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,h⟩))),h₁⟩
  have hS' : S ⊆ Icc 1 (K^400000000) := by
    intro q h
    exact mem_Icc.mpr ⟨(Nat.one_le_pow 2048 _ hp).trans (hS q h).1,(hS q h).2⟩
  have hL : L ⊆ Icc 1 D := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hL' : ∀ q ∈ L, K^400000000 ≤ q := fun _ h => le_of_not_ge (mem_filter.mp h).2
  obtain ⟨W,hW,h₁⟩ := multi_rare hk hx hn
    (show K^400000000 ≤ H by rw [hh]; exact Nat.pow_le_pow_right hp (by decide)) hS
  let V := {n ∈ range N | (H:ℝ)/K^3 ≤ |Arc.part H n L|}
  have hv : K^380000000*V.card ≤ N := outer_rare (by omega) hx hh hn₀ hn' hb hd hd'
    hL hL' (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  apply collect hk hh hn hW hv
  intro n hf' hnW hnV
  obtain ⟨hn₁,hn₂⟩ := hf n hf'
  by_contra! h
  have h₂ := unweight_small (by omega : 2 ≤ K) hh h hS' (h₁ n (mem_range.mpr hn₁) hnW)
  have h₃ : |Arc.part H n L| ≤ (H:ℝ)/K^3 :=
    le_of_not_ge fun hg => hnV (mem_filter.mpr ⟨mem_range.mpr hn₁,hg⟩)
  have h₄ := tail_clear hk hp' he h₂ h₃
  have h₅ : Arc.part H n S + Arc.part H n L = Arc.part H n P :=
    sum_filter_add_sum_filter_not P (fun q => q ≤ R) _
  rw [h₅] at h₄
  have hd₁ : (8*n).sqrt ≤ D := by
    have hh' := Nat.sqrt_le (8*n)
    by_contra! hlt
    have hlt' := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    rw [sq (8*n).sqrt] at hlt'
    omega
  exact h₄.not_ge (hT n D (by omega) hd₁ hn₂)

end
end Moment
end A262954
