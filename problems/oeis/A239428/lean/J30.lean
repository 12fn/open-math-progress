import J29
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

def Separate {ι : Type*} (A : Finset (ZMod P)) (M : ι → Move P) :=
  ∀ z w, High A z → High A w → z ≠ w →
    ∃ i, (1:ℝ)/16 ≤ dist ((M i).tone z) ((M i).tone w)

theorem separators (hp : 7 ≤ P) (ha : A.Nonempty) (hd : P ≤ 2^d*A.card) :
    ∃ L : Finset ℕ, L.card ≤ 32*d ∧ ∃ M : L → Move P, Separate A M := by
  obtain ⟨L,hL,hp',hc⟩ := bands hd
  have he (a : L) : ∃ M : Move P, Covers M a := make_move hp (hp' _ a.property).1
  choose M hM using he
  refine ⟨L,hL,M,?_⟩
  have hs (z w : ZMod P) (h : (z-w).val ∈ important A) :
      ∃ i, (1:ℝ)/16 ≤ dist ((M i).tone z) ((M i).tone w) := by
    obtain ⟨a,ha,h₁,h₂⟩ := hc _ h
    let i : L := ⟨a,ha⟩
    have h₃ := (mem_Icc.mp (mem_filter.mp h).1).2
    have hh := hM i _ h₁ h₂ (by omega)
    exact ⟨i,by rw [Move.dist];exact chord_step _ hh.1 hh.2⟩
  intro z w hz hw hne
  rcases High.orient ha hz hw hne with h|h
  · exact hs _ _ h
  obtain ⟨i,hi⟩ := hs _ _ h
  exact ⟨i,by rwa [dist_comm]⟩

def Move.factor (M : Move P) (z : ZMod P) :=
  (stdAddChar (z*(M.start:ZMod P)) + stdAddChar (z*((M.start+M.width:ℕ):ZMod P)))/2

theorem Move.factor_norm (M : Move P) (z : ZMod P) :
    ‖M.factor z‖ = ‖(M.tone z + 1)/2‖ := by
  have he : M.factor z = (M.tone z + 1)/2 * stdAddChar (z*(M.start:ZMod P)) := by
    unfold factor tone
    rw [Nat.cast_add,mul_add,map_add_eq_mul]
    ring
  rw [he,norm_mul,norm_apply,mul_one]

theorem Move.factor_le (M : Move P) (z : ZMod P) : ‖M.factor z‖ ≤ 1 := by
  rw [M.factor_norm]
  exact mean_bound (norm_apply ..).le norm_one.le

end
end A239428.Cyclic
