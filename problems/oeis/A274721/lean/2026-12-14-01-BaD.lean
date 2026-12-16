import BaC
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

abbrev Cell := Col 36
abbrev Rows (Q : ℕ) := Cell × Fin Q

def index : Cell → ℕ := Sum.elim (fun h => band h.val) (fun h => 91-band h.val)
def group : Cell → ℕ := Sum.elim (fun h => jump h.val) (fun h => 11-jump h.val)
def place : Cell → ℕ := Sum.elim (fun h => off h.val) (fun h => 7-off h.val)

theorem bounds (x : Cell) :
    group x < 12 ∧ place x < 8 ∧ index x < 92 ∧ index x + 2 = 8*group x+place x := by
  cases x <;> simp only [group,index,place,Sum.elim_inl,Sum.elim_inr,off,band,jump] <;>
    split_ifs <;> omega

theorem inj_index : Function.Injective index := by
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      intro h
      exact congrArg Sum.inl (Fin.ext (band_strict.injective h))
    | inr b =>
      simp only [index,Sum.elim_inl,Sum.elim_inr]
      have := band_hi a.isLt
      have := band_hi b.isLt
      omega
  | inr a =>
    cases b with
    | inl b =>
      simp only [index,Sum.elim_inl,Sum.elim_inr]
      have := band_hi a.isLt
      have := band_hi b.isLt
      omega
    | inr b =>
      simp only [index,Sum.elim_inr]
      intro h
      have := band_hi a.isLt
      have := band_hi b.isLt
      exact congrArg Sum.inr (Fin.ext (band_strict.injective (by omega)))

def E (r : Rows Q) := index r.1 * Q + r.2.val

theorem e_bound (hn : N+1 = 92*Q) (r : Rows Q) : E r ≤ N := by
  have a := Nat.mul_le_mul_right Q (show index r.1+1 ≤ 92 from (bounds r.1).2.2.1)
  unfold E
  rw [Nat.add_mul] at a
  omega

theorem e_inj : Function.Injective (E (Q:=Q)) := by
  intro r s he
  have m (r s : Rows Q) (lt : index r.1 < index s.1) : E r < E s := by
    have a := Nat.mul_le_mul_right Q (show index r.1+1 ≤ index s.1 from lt)
    rw [Nat.add_mul] at a
    unfold E
    omega
  have h : r.1=s.1 := by
    apply inj_index
    rcases lt_trichotomy (index r.1) (index s.1) with q|q|q
    · exact False.elim ((m r s q).ne he)
    · exact q
    · exact False.elim ((m s r q).ne he.symm)
  unfold E at he
  rw [h] at he
  exact Prod.ext h (Fin.ext (Nat.add_left_cancel he))

theorem rows_card (Q : ℕ) : Fintype.card (Rows Q) = 72*Q := by
  simp [Rows,Cell,Col]

theorem mirror (hn : N+1 = 92*Q) {a : ℕ} (ha : a < 46) :
    line N Q (91-a) = line N Q a := by
  rw [line,line,← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin Q))
    (fun v => W N (a*Q+v.val))]
  apply Finset.prod_congr rfl
  intro v _
  change W _ _ = W _ (a*Q+v.rev.val)
  rw [Fin.val_rev]
  have h := Nat.mul_le_mul_right Q (show a+1 ≤ 92 by omega)
  rw [Nat.add_mul] at h
  rw [Nat.sub_mul, show 91*Q-a*Q+v.val=N-(a*Q+(Q-(v.val+1))) by omega]
  exact wsym (by omega)

theorem prod_rows (hn : N+1 = 92*Q) :
    (∏ r : Rows Q, W N (E r)) = (∏ i : Fin 36, line N Q (band i.val))^2 := by
  rw [Fintype.prod_prod_type,Fintype.prod_sum_type,sq]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact mirror hn (band_hi i.isLt)

end
end OMA.A274721.Bands
