import J42
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

open Triple (order)

theorem allowance_pos (n : ℕ) : 0 < allowance n := by
  unfold allowance lengthBound expense
  omega

theorem short_pack (ht : 2^25*allowance n ≤ m) (hm : m ≤ n) :
    Pack (5*allowance n) m := by
  let K := allowance n
  have hk : 0 < K := allowance_pos n
  have hu : 2^25 ≤ m/K := (Nat.le_div_iff_mul_le hk).mpr ht
  obtain ⟨p,hp,hp',hg⟩ := Explicit.summand ((by decide : 2^23 ≤ 2^25).trans hu)
  have hl : K*p ≤ m := by rw [mul_comm];exact (Nat.le_div_iff_mul_le hk).mp hp'
  have hh : m < 4*K*p := by
    have := (Nat.div_lt_iff_lt_mul hk).mp hp
    rwa [show 4*K*p=4*p*K by ring]
  have h : 2^23 ≤ p := by omega
  have : NeZero p := ⟨by omega⟩
  rw [show 5*allowance n=K+4*K by unfold K;omega]
  exact lift hg (cover h (hp'.trans ((Nat.div_le_self ..).trans hm)) _) hl hh

end
end A239428.Cyclic
