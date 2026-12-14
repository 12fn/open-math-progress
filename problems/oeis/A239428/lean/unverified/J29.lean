import J28
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

structure Move (P : ℕ) where
  start : ℕ
  width : ℕ
  bound : start+width ≤ P
  left : Pack 2 start
  right : Pack 2 (start+width)

def Covers (M : Move P) (a : ℕ) :=
  ∀ b, a ≤ b → b < 2*a → 2*b ≤ P →
    P ≤ 64*(b*M.width) ∧ 2*(b*M.width) ≤ P

omit [NeZero P] in
theorem make_move (hp : 7 ≤ P) (ha : 0 < a) : ∃ M : Move P, Covers M a := by
  let t := P/(4*a)
  have hu : P < (t+1)*(4*a) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self t)
  rcases lt_or_ge t 10 with h|h
  · refine ⟨⟨6,1,hp,(single_pack (n:=6) (by decide)).grow (by decide),
      (single_pack (n:=7) (by decide)).grow (by decide)⟩,?_⟩
    intro b hb hb' hb''
    change P ≤ 64*(b*1) ∧ 2*(b*1) ≤ P
    have hh := Nat.mul_le_mul_right (4*a) (show t+1 ≤ 10 by omega)
    omega
  obtain ⟨x,hx,ht,hx'⟩ := can_shift h
  have h₁ : x ≤ P := hx.trans (Nat.div_le_self ..)
  refine ⟨⟨0,x,by omega,empty_pack _,by simpa using hx'⟩,?_⟩
  intro b hb hb' hb''
  change P ≤ 64*(b*x) ∧ 2*(b*x) ≤ P
  have hl : t*(4*a) ≤ P := Nat.div_mul_le_self .. 
  constructor
  · linarith only [hu,Nat.mul_le_mul_right (4*a) (show t+1 ≤ 4*x by omega),
      Nat.mul_le_mul_right x hb,Nat.zero_le (a*x)]
  · linarith only [hl,Nat.mul_le_mul_right (4*a) hx,Nat.mul_le_mul_right x hb'.le]

def Move.tone (M : Move P) (z : ZMod P) := stdAddChar (z*(M.width:ZMod P))

theorem Move.dist (M : Move P) (z w : ZMod P) :
    dist (M.tone z) (M.tone w) = ‖M.tone (z-w)-1‖ := by
  unfold tone
  rw [mul_comm z,mul_comm w,mul_comm (z-w),Spectrum.phase_difference]

end
end A239428.Cyclic
