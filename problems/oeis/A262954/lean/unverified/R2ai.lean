import R2ah
open OMA.S_oeis_a262954
namespace A262954

namespace Shield
open Finset Moment Repeat Wave
noncomputable section
open scoped Classical

theorem join_shell {K H N : ℕ} {F W V : Finset ℕ} (hk : 970000001 ≤ K)
    (hh : H=K^1000000000) (hn : K^4010000000 ≤ N)
    (hf : ∀ n ∈ F, N ≤ 2*n) (hw : K^959999999*W.card ≤ N)
    (hv : K^960000000*V.card ≤ N)
    (hs : ∀ n ∈ F, n ∉ W → n ∉ V → n < 2*H^4) :
    K^950000000*F.card ≤ N := by
  have hp : 0 < K := by omega
  have ht : 4*H^4 ≤ N := by
    rw [hh,← pow_mul]
    apply le_trans _ hn
    apply (Nat.mul_le_mul_right _ (show 4 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have hu : F ⊆ W ∪ V := by
    intro n h
    rw [mem_union]
    by_contra! he
    have := hs n h he.1 he.2
    have := hf n h
    omega
  have h₁ := (card_le_card hu).trans (card_union_le ..)
  have h₂ : 2*K^950000000 ≤ K^959999999 := by
    apply (Nat.mul_le_mul_right _ (show 2 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h₃ := h₂.trans (Nat.pow_le_pow_right hp (show 959999999 ≤ 960000000 by decide))
  have h₄ := (Nat.mul_le_mul_right _ h₂).trans hw
  have h₅ := (Nat.mul_le_mul_right _ h₃).trans hv
  linarith only [h₄,h₅,Nat.mul_le_mul_left (2*K^950000000) h₁]


theorem count_shell {K H N D b w : ℕ} {F : Finset ℕ}
    (hw : 4096 ≤ w) (hK : K=2^w) (hk : 970000001 ≤ K) (hx : ample K)
    (hh : H=K^1000000000) (hn : K^4010000000 ≤ N) (hn' : N ≤ 2^b)
    (hn₂ : N ≤ K^4860000000) (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2)) (hd₀ : 8*N ≤ D^2)
    (hl : ∀ n ∈ F, N ≤ 2*n) (hf : ∀ n ∈ F, n < N ∧ ¬GoalAt n) : K^950000000*F.card ≤ N := by
  obtain ⟨T,E,he,ht,hT⟩ := starter hw hK (by omega) hh
  have hp : 0 < K := by omega
  have hp' : 0 < H := by rw [hh]; positivity
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hn
  let R := K^970000000
  let P := Icc 1 D \ T
  let S := {q ∈ P | q ≤ R}
  let L := {q ∈ P | ¬q ≤ R}
  have hS (q) (h : q ∈ S) : K^2048 ≤ q ∧ q ≤ K^970000000 := by
    obtain ⟨hq,h₁⟩ := mem_filter.mp h
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp hq
    exact ⟨le_of_not_ge (fun h => h₃ (ht (mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,h⟩))),h₁⟩
  have hL : L ⊆ Icc 1 D := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hL' : ∀ q ∈ L, K^970000000 ≤ q := fun _ h => le_of_not_ge (mem_filter.mp h).2
  have hR : Mesh.har (K^970000000) ≤ (K:ℝ) := by
    have hu : K^970000000 ≤ 2^b := (Nat.pow_le_pow_right hp
      (by decide : 970000000 ≤ 4010000000)).trans (hn.trans hn')
    exact (Mesh.har_mono hu).trans ((Mesh.har_pow b).trans
      (by exact_mod_cast (show b+1 ≤ K by omega)))
  obtain ⟨W,hW,h₁⟩ := mediumbig hk hx hn hn₂ hh hR hS
  let V := {n ∈ range N | (H:ℝ)/K^3 ≤ |Arc.part H n L|}
  have hv : K^960000000*V.card ≤ N := outer_big (by omega) hx hh hn₀ hn' hb hd hd'
    hL hL' (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  apply join_shell hk hh hn hl hW hv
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
  exact h₄.not_ge (hT n D (by omega) hd₁ hn₂)


theorem dyadic {F : Finset ℕ} {w b T : ℕ} (ht : Mesh.tax 10000000000000000001 ≤ T)
    (hw : 4096 ≤ w) (ht' : T ≤ w)
    (hb : 4010000000*w ≤ b) (hb' : b < 4010000000*(w+1)) 
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ ¬GoalAt n) :
    (2^w)^950000000*F.card ≤ 2^b := by
  classical
  let K := 2^w
  let D := 2^(b/2+2)
  let N := 2^b
  have h₀ := param6 hw
  have hk : 970000001 ≤ K := by unfold K; omega
  have ht'' : ample K := ample_late (ht.trans (ht'.trans Nat.lt_two_pow_self.le))
  have h₁ : K^4010000000 ≤ N := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hb
  have hN : N ≤ K^4860000000 := by
    unfold K N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : D^2 ≤ 16*N := by
    change (2^(b/2+2))^2 ≤ 2^4*2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 8*N ≤ D^2 := by
    change 2^3*2^b ≤ (2^(b/2+2))^2
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact count_shell hw (show K=2^w from rfl) hk ht'' rfl h₁ (show N ≤ 2^b from le_rfl)
    hN (by omega) h₂ (Nat.pow_le_pow_right (by decide) (by omega)) h₃ hl hf
end
end Shield
end A262954
