import TiltB
namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
def mix (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ)
    (r : Col K) (h : Fin K) : Option (Index N) → ℂ
  | none => err r * left N E r h
  | some j => (∑ i : Index N, (Rotation.P N (E r)).coeff i.val * g.U i j) * g.V j h.val

def first (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) :=
  two (left N E) (fun r h => mix g E err r h (s h))

theorem step1 (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (hE : ∀ r, E r ≤ N) :
    (m1 N E (fun r => A₀^E r + err r)).det =
      ∑ s : Pick K N, (first g E err s).det := by
  exact expand (left N E) (fun r h => (A₀^E r + err r)*left N E r h) (mix g E err) (by
    intro r h
    rw [Fintype.sum_option,add_mul,add_comm]
    simp only [mix,left,action g (hE r)])

theorem unique_j {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ} {s : Pick K N}
    (ne : (first g E err s).det ≠ 0) : Set.InjOn (pickVal s) (good s) := by
  let base (r : Col K) (h : Fin K) : ℂ := match s h with
    | none => err r * left N E r h
    | some j => ∑ i : Index N, (Rotation.P N (E r)).coeff i.val * g.U i j
  let v : Col K → ℂ := Sum.elim (fun _ => 1) (fun h => (s h).elim 1 (fun j => g.V j h.val))
  have eq : first g E err s = Matrix.of fun r h => v h * two (left N E) base r h := by
    ext r h : 1
    cases h with
    | inl h => simp [first,two,v]
    | inr h =>
      simp only [first,two,v,Matrix.of_apply,Sum.elim_inr,base]
      cases s h <;> simp [mix,mul_comm]
  rw [eq,Matrix.det_mul_row] at ne
  intro h hh k hk u
  obtain ⟨i,hi⟩ := take_some hh
  obtain ⟨j,hj⟩ := take_some hk
  simp only [pickVal,hi,hj,Option.elim_some] at u
  have ij : i = j := Fin.ext u
  by_contra hn
  apply (mul_ne_zero_iff.mp ne).2
  apply Matrix.det_zero_of_column_eq (i:=Sum.inr h) (j:=Sum.inr k) (by simpa)
  intro r
  simp [two,base,hi,hj,ij]

def atoms (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ)
    (s : Pick K N) (r : Col K) (h : Fin K) (i : Index N) : ℂ :=
  match s h with
  | none => if i = 0 then err r * left N E r h else 0
  | some j => (Rotation.P N (E r)).coeff i.val * g.U i j * g.V j h.val

def second (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) (t : Take K N) :=
  two (left N E) (fun r h => atoms g E err s r h (t h))

theorem step2 (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) :
    (first g E err s).det = ∑ t : Take K N, (second g E err s t).det := by
  exact expand (left N E) _ (atoms g E err s) (by
    intro r h
    unfold atoms
    cases s h <;> simp [mix,Finset.sum_mul])

theorem unique_i {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (ne : (second g E err s t).det ≠ 0) :
    (∀ h ∈ good s, K ≤ (t h).val) ∧ Set.InjOn (fun h => (t h).val) (good s) := by
  let base (r : Col K) (h : Fin K) : ℂ := match s h with
    | none => if t h = 0 then err r * left N E r h else 0
    | some _ => (Rotation.P N (E r)).coeff (t h).val
  let v : Col K → ℂ := Sum.elim (fun _ => 1)
    (fun h => (s h).elim 1 (fun j => g.U (t h) j * g.V j h.val))
  have eq : second g E err s t = Matrix.of fun r h => v h * two (left N E) base r h := by
    ext r h : 1
    cases h with
    | inl h => simp [second,two,v]
    | inr h =>
      simp only [second,two,v,Matrix.of_apply,Sum.elim_inr,base,atoms]
      cases s h <;> simp; ring
  rw [eq,Matrix.det_mul_row] at ne
  have b := (mul_ne_zero_iff.mp ne).2
  constructor
  · intro h hh
    obtain ⟨i,hi⟩ := take_some hh
    by_contra! lt
    apply b
    apply Matrix.det_zero_of_column_eq (i:=Sum.inl (⟨(t h).val,lt⟩:Fin K))
      (j:=Sum.inr h) (by simp)
    intro r
    simp [two,base,hi,left]
  · intro h hh k hk u
    obtain ⟨i,hi⟩ := take_some hh
    obtain ⟨j,hj⟩ := take_some hk
    dsimp at u
    by_contra hn
    apply b
    apply Matrix.det_zero_of_column_eq (i:=Sum.inr h) (j:=Sum.inr k) (by simpa)
    intro r
    simp [two,base,hi,hj,u]

theorem i_total {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (ne : (second g E err s t).det ≠ 0) :
    ∑ h ∈ good s, (2*d+h.val) ≤ (∑ h ∈ good s, (t h).val) + d*d := by
  obtain ⟨hi,hj⟩ := unique_i ne
  have b := deficit_le (s:=good s) (fun h => (t h).val - K) (by
    intro a ha h hh he
    apply hj ha hh
    have := hi a ha
    have := hi h hh
    dsimp at he ⊢
    omega) d
  have c := deficit_le (s:=good s) (fun h => K-1-h.val) (by
    intro a _ h _ e
    apply Fin.ext
    dsimp at e
    omega) (d-1)
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => 2*d+h.val)
    (g:=fun h => (t h).val + (d-((t h).val - K)) + (d-1-(K-1-h.val))) (by
      intro h hh
      have := hi h hh
      omega)
  simp only [Finset.sum_add_distrib] at a ⊢
  have t : d*(d+1)+(d-1)*(d-1+1) = 2*(d*d) := by
    cases d with
    | zero => rfl
    | succ d => simp only [Nat.succ_sub_one]; ring
  omega

theorem j_total {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} (ne : (first g E err s).det ≠ 0) (hd : 2*d ≤ N) :
    ∑ h ∈ good s, (N-2*min (pickVal s h) d) ≤
      (good s).card*(N-2*d) + d*(d+1) := by
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => N-2*min (pickVal s h) d)
    (g:=fun h => (N-2*d) + 2*(d-pickVal s h)) (fun h _ => by omega)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at a
  exact a.trans (Nat.add_le_add_left (deficit_le _ (unique_j ne) d) _)


theorem h_total (s : Pick K N) (d : ℕ) :
    (∑ h ∈ good s, (2*d+2*h.val)) ≤ (good s).card*(2*K)+d*d := by
  have c := deficit_le (s:=good s) (fun h => K-1-h.val) (by
    intro a _ h _ e
    apply Fin.ext
    dsimp at e
    omega) (d-1)
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => 2*d+2*h.val)
    (g:=fun h => 2*K + 2*(d-1-(K-1-h.val))) (by intro h _; omega)
  conv_rhs at a => rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum]
  refine a.trans (Nat.add_le_add_left (c.trans ?_) _)
  cases d with
  | zero => decide
  | succ d => exact Nat.mul_le_mul (by omega) (by omega)

end
end OMA.A274721.Tilt
