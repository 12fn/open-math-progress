import R2ad
open OMA.S_oeis_a262954
namespace A262954

namespace Repeat
open Finset Moment
noncomputable section
open scoped Classical

theorem count6 {K H N D b w : ℕ} {F : Finset ℕ}
    (hw : 4096 ≤ w) (hK : K=2^w) (hk : 850000001 ≤ K) (hx : ample K)
    (hh : H=K^1000000000) (hn : K^4850000000 ≤ N) (hn' : N ≤ 2^b)
    (hn₂ : N ≤ K^4860000000) (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2)) (hd₀ : 8*N ≤ D^2)
    (hf : ∀ n ∈ F, n < N ∧ ¬GoalAt n) : K^820000000*F.card ≤ N := by
  obtain ⟨T,E,he,ht,hT⟩ := starter hw hK (by omega) hh
  have hp : 0 < K := by omega
  have hp' : 0 < H := by rw [hh]; positivity
  have hn₀ : 0 < N := lt_of_lt_of_le (by positivity) hn
  let R := K^850000000
  let P := Icc 1 D \ T
  let S := {q ∈ P | q ≤ R}
  let L := {q ∈ P | ¬q ≤ R}
  have hS (q) (h : q ∈ S) : K^2048 ≤ q ∧ q ≤ K^850000000 := by
    obtain ⟨hq,h₁⟩ := mem_filter.mp h
    obtain ⟨h₂,h₃⟩ := mem_sdiff.mp hq
    exact ⟨le_of_not_ge (fun h => h₃ (ht (mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,h⟩))),h₁⟩
  have hL : L ⊆ Icc 1 D := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have hL' : ∀ q ∈ L, K^850000000 ≤ q := fun _ h => le_of_not_ge (mem_filter.mp h).2
  have hR : Mesh.har (K^850000000) ≤ (K:ℝ) := by
    have hu : K^850000000 ≤ 2^b := (Nat.pow_le_pow_right hp
      (by decide : 850000000 ≤ 4850000000)).trans (hn.trans hn')
    exact (Mesh.har_mono hu).trans ((Mesh.har_pow b).trans
      (by exact_mod_cast (show b+1 ≤ K by omega)))
  obtain ⟨W,hW,h₁⟩ := medium hk hx hn hn₂ hh hR hS
  let V := {n ∈ range N | (H:ℝ)/K^3 ≤ |Arc.part H n L|}
  have hv : K^830000000*V.card ≤ N := outer_rare6 (by omega) hx hh hn₀ hn' hb hd hd'
    hL hL' (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  apply collect6 (by omega) hh hn hW hv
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

open Wave


theorem param6 {w : ℕ} (hw : 4096 ≤ w) :
    4850000000*(w+1)+3 ≤ 2^w := by
  induction w, hw using Nat.le_induction with
  | base => decide +kernel
  | succ w _ ih =>
    rw [pow_succ]
    omega

theorem dyadic6 {X w b T : ℕ} (ht : Mesh.tax 10000000000000000001 ≤ T)
    (hw : 4096 ≤ w) (ht' : T ≤ w)
    (hb : 4850000000*w ≤ b) (hb' : b < 4850000000*(w+1)) (hx : X < 2^b) :
    (2^w)^820000000*(bad X).card ≤ 2^b := by
  classical
  let K := 2^w
  let D := 2^(b/2+2)
  let N := 2^b
  have h₀ := param6 hw
  have hk : 850000001 ≤ K := by unfold K; omega
  have ht'' : ample K := ample_late (ht.trans (ht'.trans Nat.lt_two_pow_self.le))
  have h₁ : K^4850000000 ≤ N := by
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
  let F := (bad X).image Nat.succ
  have hf : ∀ n ∈ F, n < N ∧ ¬GoalAt n := by
    intro n h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hm,h⟩ := mem_filter.mp hm
    exact ⟨lt_of_le_of_lt (mem_range.mp hm) hx,h⟩
  have he := count6 hw (show K=2^w from rfl) hk ht'' rfl h₁
    (show N ≤ 2^b from le_rfl) hN (by unfold K; omega) h₂
    (Nat.pow_le_pow_right (by decide) (by omega)) h₃ hf
  unfold F at he
  rwa [card_image_of_injective _ Nat.succ_injective] at he

theorem finish_sixth {B X w b : ℕ} (hw : 4096 ≤ w)
    (hb : b < 4850000000*(w+1)) (hx : 2^b ≤ 2*X)
    (hX : X < 2^b) (h : (2^w)^820000000*B ≤ 2^b) :
    B^6 ≤ X^5 := by
  have hx' : X ≤ 2^((w*820000000-1)*6) :=
    hX.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₀ : 2^(w*820000000-1)*B ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega),pow_mul]
    exact h.trans hx
  have h₁ := Nat.pow_le_pow_left h₀ 6
  rw [mul_pow,← pow_mul] at h₁
  have hp : 0 < X := by
    have : 0 < 2^b := by positivity
    omega
  apply Nat.le_of_mul_le_mul_left _ hp
  exact ((Nat.mul_le_mul_right _ hx').trans h₁).trans_eq (pow_succ' X 5)

theorem exceptional_sixth :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (bad X).card^6 ≤ X^5 := by
  obtain ⟨T,hT,hT'⟩ : ∃ T : ℕ, Mesh.tax 10000000000000000001 ≤ T ∧ 4096 ≤ T :=
    ⟨_,le_max_left _ _,le_max_right _ _⟩
  refine ⟨2^(4850000000*T),?_⟩
  intro X hx
  let b := Nat.log 2 X+1
  let w := b/4850000000
  have hl : 4850000000*T ≤ b := (Nat.le_log_of_pow_le (by decide) hx).trans
    (Nat.le_succ _)
  have ht : T ≤ w := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  have hb : 4850000000*w ≤ b := Nat.mul_div_le _ _
  have hb' : b < 4850000000*(w+1) := Nat.lt_mul_div_succ _ (by decide)
  have h₁ : X < 2^b := Nat.lt_pow_succ_log_self (by decide) _
  have h₂ : 2^b ≤ 2*X := by
    rw [show b = _+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by
      exact (lt_of_lt_of_le (by positivity) hx).ne'))
  exact finish_sixth (hT'.trans ht) hb' h₂ h₁
    (dyadic6 hT (hT'.trans ht) ht hb hb' h₁)
end
end Repeat
end A262954
