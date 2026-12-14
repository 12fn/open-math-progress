import salvage
open OMA.S_oeis_a262954
namespace A262954
namespace Remaining
open Finset
open scoped Classical
noncomputable section
variable {n X k : ℕ}
set_option exponentiation.threshold 1000

theorem of_many (hn : 0 < n) (hb : Spectrum.wide (Spectrum.bits n))
    (ht : Spectrum.bits n ^ 246000 ≤ 8*n+1) (ha : ¬Loss.smallCount n) : GoalAt n := by
  have hs := hb.1
  have he : Nat.log 2 n+1 ≤ Spectrum.bits n :=
    Nat.succ_le_succ (Nat.log_mono_right (by omega : n ≤ 8*n+1))
  have hv : (Nat.log 2 n+1)^480 ≤ n := by
    have hh : 9*(Nat.log 2 n+1)^480 ≤ 8*n+1 := by
      apply le_trans _ ht
      apply le_trans (Nat.mul_le_mul (by omega : 9 ≤ Spectrum.bits n) (Nat.pow_le_pow_left he 480))
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hc : 1 < a n := by
    by_contra! hh
    apply ha
    unfold Loss.smallCount
    apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) 4)
    rw [mul_one,← pow_mul]
    exact hv
  exact ⟨fun _ => by omega,fun _ => by omega⟩

theorem failures (hk : 0 < k) :
    ∃ N, ∀ X ≥ N, (Wave.bad X).card^(4*k) ≤ X^(3*k+1) := by
  obtain ⟨N,hN⟩ := Spectrum.eventual
  obtain ⟨Y,hY⟩ := Loss.exceptional (2*k) (by omega)
  let C := N+1
  refine ⟨Y+C^(8*k)+1,?_⟩
  intro X hx
  have hp : 0 < X := by omega
  have ht : Wave.bad X ⊆ range N ∪ Loss.exceptions X := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    by_cases hm : i < N
    · exact mem_union_left _ (mem_range.mpr hm)
    obtain ⟨hb,ht⟩ := hN (i+1) (by omega)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,Classical.byContradiction (fun ha => h (of_many (by omega) hb ht ha))⟩)
  let E := max 1 (Loss.exceptions X).card
  have hu : (Wave.bad X).card ≤ C*E := by
    apply ((card_le_card ht).trans (card_union_le ..)).trans
    rw [card_range,show C=N+1 from rfl,Nat.succ_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (show 1 ≤ E from le_max_left ..)) (le_max_right ..)
  have hv : E^(4*(2*k)) ≤ X^(3*(2*k)+1) := by
    unfold E
    rcases le_total 1 (Loss.exceptions X).card with h|h
    · rw [max_eq_right h]; exact hY X (by omega)
    rw [max_eq_left h,one_pow]; exact Nat.one_le_pow _ _ hp
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [← pow_mul,← pow_mul,show 4*k*2=8*k by omega]
  apply (Nat.pow_le_pow_left hu _).trans
  rw [mul_pow]
  rw [show 4*(2*k)=8*k by omega] at hv
  exact (Nat.mul_le_mul (by omega : C^(8*k) ≤ X) hv).trans_eq
    (by rw [← pow_succ',show 3*(2*k)+1+1=(3*k+1)*2 by omega])

end
end Remaining
namespace Remaining
open Finset
open scoped Classical
noncomputable section
variable {n X k M : ℕ} {T : Finset ℕ}

def missed (X : ℕ) (T : Finset ℕ) :=
  (range X).filter fun i => ∃ t ∈ T, Loss.smallCount (X+i+t+1)

theorem union_bound (h : T ⊆ range X) :
    (missed X T).card ≤ T.card*(Loss.exceptions (3*X)).card := by
  let S := fun t => (range X).filter fun i => Loss.smallCount (X+i+t+1)
  have he : missed X T = T.biUnion S := by
    ext i
    simp only [missed,S,mem_filter,mem_biUnion]
    grind
  have hv (t) (ht : t ∈ T) : (S t).card ≤ (Loss.exceptions (3*X)).card := by
    refine card_le_card_of_injOn (fun i => X+i+t) ?_ ?_
    · intro i hi
      obtain ⟨hi,hf⟩ := mem_filter.mp hi
      have := mem_range.mp (h ht)
      have := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),hf⟩
    intro i _ j _ hh
    dsimp at hh
    omega
  rw [he]
  exact card_biUnion_le.trans ((sum_le_sum hv).trans_eq (by simp))

theorem translates (hk : 2 ≤ k) (M : ℕ) :
    ∃ N, ∀ X ≥ N, ∀ T ⊆ range X, T.card^(4*k) ≤ X^(k-2) →
      M*(missed X T).card ≤ X := by
  obtain ⟨Y,hY⟩ := Loss.exceptional k (by omega)
  refine ⟨Y+M^(4*k)*3^(3*k+1)+1,?_⟩
  intro X hx T ht hs
  have hu := hY (3*X) (by omega)
  rw [mul_pow] at hu
  apply (Nat.pow_le_pow_iff_left (by omega : 4*k≠0)).mp
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left M (union_bound ht)) _).trans
  rw [mul_pow,mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul hs hu)).trans
  calc
    _ = (M^(4*k)*3^(3*k+1))*X^(k-2+(3*k+1)) := by rw [pow_add];ring
    _ ≤ X*X^(k-2+(3*k+1)) := Nat.mul_le_mul_right _ (by omega)
    _ = X^(4*k) := by rw [← pow_succ',show k-2+(3*k+1)+1=4*k by omega]

end
end Remaining
namespace Remaining
open Finset
open scoped Classical
noncomputable section

theorem simultaneous {k : ℕ} (hk : 2 ≤ k) :
    ∃ N, ∀ X ≥ N, ∀ T ⊆ range X, T.card^(4*k) ≤ X^(k-2) →
      ∃ i < X, ∀ t ∈ T, GoalAt (X+i+t+1) ∧ ¬Loss.smallCount (X+i+t+1) := by
  obtain ⟨Y,hY⟩ := translates hk 2
  obtain ⟨B,hB⟩ := Spectrum.eventual
  refine ⟨Y+B+1,?_⟩
  intro X hx T ht hs
  have hh := hY X (by omega) T ht hs
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (range X \ missed X T).card by
    rw [card_sdiff_of_subset (show missed X T ⊆ range X from filter_subset ..),card_range]
    omega)
  obtain ⟨hi,hv⟩ := mem_sdiff.mp hi
  refine ⟨i,mem_range.mp hi,?_⟩
  intro t htt
  have hf : ¬Loss.smallCount (X+i+t+1) :=
    fun h => hv (mem_filter.mpr ⟨hi,t,htt,h⟩)
  obtain ⟨hb,hl⟩ := hB (X+i+t+1) (by omega)
  exact ⟨of_many (by omega) hb hl hf,hf⟩

end
end Remaining

end A262954
