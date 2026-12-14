import NineRoot
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {M : ℕ}

def nineModuli (E : Finset ℕ) (M : ℕ) : Prop :=
    ∀ S ⊆ E, S.card = 9 → ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∀ i ∈ S, g i ∣ m

def nineCost (E : Finset ℕ) (M : ℕ) :=
    (12*(3*2^21*(E.card+1)^2)^2)^9 * M^5

def cheapNines (b n : ℕ) : Prop :=
  ∃ (E : Finset ℕ) (M : ℕ), CutCover b n E (B b) ∧ 0 < M ∧ nineModuli E M ∧
    nineCost E M ≤ (X b)^9

namespace Cycle
variable (h : Cycle b n)
include h

theorem nine_limit (hc : ¬(X n).Prime) (he : CutCover b n E (B b))
    (hm : 0 < M) (hM : nineModuli E M) : (X b)^9 < nineCost E M := by
  have hr := h.covered_kept he
  have hy : B b^2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X;omega
  unfold nineCost
  apply nine_root hy
  by_cases hh : 2^21*kept E b n < X b
  · have hz : 0 < spare b n E := by unfold spare;omega
    obtain ⟨S,hS,hK⟩ := exists_subset_card_eq (h.nine_cuts hc hz)
    have hu : S ⊆ E := fun _ hi => (mem_inter.mp (mem_filter.mp (hS hi)).1).2
    obtain ⟨m,hp,hL,hf⟩ := hM S hu hK
    have ht : T b n ≤ 3*(E.card+1)*B b := by
      linarith only [h.drop_time hc E,hr]
    apply nine_scale _ (h.cut_nine_time hz hS hK hp hf) hL ht
    unfold spare;omega
  have hv : X b < 3*2^21*(E.card+1)^2*B b := by
    have hB := h.root112 hc
    have hl : E.card+1 ≤ (E.card+1)^2 := by nlinarith
    linarith only [not_lt.mp hh,hr,Nat.mul_le_mul_right (B b) hl,
      hB,Nat.zero_le (E.card*B b)]
  exact (Nat.pow_lt_pow_left hv (by decide : (72:ℕ) ≠ 0)).trans_le
    (Nat.le_mul_of_pos_right _ (pow_pos hm _))

theorem prime_nines (ht : cheapNines b n) : (X n).Prime := by
  obtain ⟨E,M,he,hm,hM,hv⟩ := ht
  exact of_not_not fun hc => (h.nine_limit hc he hm hM).not_ge hv

theorem modulus_limit (hc : ¬(X n).Prime) (he : CutCover b n E (B b))
    (hm : 0 < M) (hd : ∀ i ∈ E, g i ∣ M) : (X b)^9 < nineCost E M :=
  h.nine_limit hc he hm fun _ hs _ => ⟨M,hm,le_rfl,fun i hi => hd i (hs hi)⟩

end Cycle
end ZeroSpacing

