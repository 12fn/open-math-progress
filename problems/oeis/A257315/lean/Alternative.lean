import Count
import Block
namespace Shift32
open OMA.S_oeis_a257315

def LargeGaps (B e : ℕ) : Prop :=
  ∀ D, ∃ d : ℕ, D < d ∧ d.Prime ∧ Odd d ∧
    ∀ p : ℕ, p.Prime → d ∣ p+32 → Small B (p+32) → d^(2*e+1) < (p+32)^e

lemma test_from_power {B k : ℕ} (hB : 3 ≤ B) (h : ¬LargeGaps B (3*k+1)) :
    ∃ C, ∀ W ≥ C, Test B (W^(2*k+1)) W k := by
  unfold LargeGaps at h
  push Not at h
  obtain ⟨D,hd⟩ := h
  obtain ⟨C,hC⟩ := uniform_dirichlet 0 D
  refine ⟨C,?_⟩
  intro W hw d hdp ho hle hc
  rcases le_or_gt d D with hs | hs
  · obtain ⟨p,hp,_,hdiv,h3,hpc⟩ := hC d hs ho
    have hge := hdp.pos
    exact hc p hp hdiv ((hpc.trans hw).trans (Nat.le_mul_of_pos_left W (by positivity)))
      ⟨3,Nat.prime_three,hB,h3⟩
  obtain ⟨p,hp,hdiv,hsm,hbound⟩ := hd d hs hdp ho
  apply hc p hp hdiv _ hsm
  have hdw : d ≤ W^(3*k+1) := by
    rw [show 3*k+1 = (2*k+1)+k by omega,pow_add]
    exact hle
  by_contra! hgt
  have hpow := Nat.pow_lt_pow_left hgt (by omega : 3*k+1 ≠ 0)
  apply hpow.not_ge
  calc
    (p+32)^(3*k+1) ≤ d^(2*(3*k+1)+1) := hbound
    _ = (d^2)^(3*k+1)*d := by rw [← pow_mul,pow_succ d (2*(3*k+1))]
    _ ≤ (d^2)^(3*k+1)*W^(3*k+1) := Nat.mul_le_mul_left _ hdw
    _ = (d^2*W)^(3*k+1) := by rw [mul_pow]

def FrequentChains (B k : ℕ) : Prop :=
  ∃ C, ∀ W ≥ C, Chain B (W^(2*k+1)) W k

def Blocks (k : ℕ) : Prop :=
  ∃ C, ∀ W ≥ C, ∃ n ≥ 2, ∀ i < k, Thin (W^(2*k+1)) W (a (n+i+1))

def ManyNeighbors (B k : ℕ) : Prop :=
  ∃ C, ∀ W ≥ C, ∃ q : ℕ, q.Prime ∧ Odd q ∧ W^(2*k) < q ∧ q ≤ W^(2*k+1) ∧
     Blocked B (W^(2*k+1)) q ∧ Excess B (W^(2*k+1)) q W

theorem alternatives (h : ¬Perm) {B k : ℕ} (hB : 3 ≤ B) (hk : 3 ≤ k) :
    LargeGaps B (3*k+1) ∨ (FrequentChains B k ∧ Blocks k ∧ ManyNeighbors B k) := by
  by_cases hg : LargeGaps B (3*k+1)
  · exact Or.inl hg
  right
  obtain ⟨C,ht⟩ := test_from_power hB hg
  obtain ⟨D,hD⟩ := scale_alternative h B
  obtain ⟨E,hE⟩ := consecutive h B
  obtain ⟨F,hF⟩ := count_obstruction h hB 0
  refine ⟨⟨max 1 (max C D),?_⟩,⟨max 1 (max C E),?_⟩,⟨max 1 (max C F),?_⟩⟩
  · intro W hW
    have hw := Nat.le_self_pow (by omega : 2*k+1 ≠ 0) W
    exact hD _ (by omega) W (by omega) k le_rfl (ht W (by omega))
  · intro W hW
    have hw := Nat.le_self_pow (by omega : 2*k+1 ≠ 0) W
    exact hE _ (by omega) W (by omega) k le_rfl (ht W (by omega))
  · intro W hW
    have hw := Nat.le_self_pow (by omega : 2*k+1 ≠ 0) W
    have ht' : Test B (W^(2*k+1)) W 0 := by
      intro d hp ho hle
      apply ht W (by omega) d hp ho
      exact hle.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    obtain ⟨q,hp,ho,_,hqX,hq,hd,he⟩ :=
      hF (W^(2*k+1)) (by omega) W (by omega)
        (Nat.pow_le_pow_right (by omega) (by omega)) ht'
    rw [pow_succ W (2*k)] at hq
    exact ⟨q,hp,ho,Nat.lt_of_mul_lt_mul_right hq,hqX,hd,he⟩

theorem perm_of_alternatives {B k : ℕ} (hB : 3 ≤ B) (hk : 3 ≤ k)
    (hg : ¬ LargeGaps B (3*k+1))
    (hc : ¬ (FrequentChains B k ∧ ManyNeighbors B k)) : Perm := by
  by_contra h
  obtain ⟨h1,_,h2⟩ := (alternatives h hB hk).resolve_left hg
  exact hc ⟨h1,h2⟩

#print axioms perm_of_alternatives
