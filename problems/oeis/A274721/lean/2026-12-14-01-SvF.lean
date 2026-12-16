import SvE
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

def two (F G : Col K → Fin K → ℂ) : Matrix (Col K) (Col K) ℂ :=
  Matrix.of fun r => Sum.elim (F r) (G r)

theorem expand {I : Type} [Fintype I] (F G : Col K → Fin K → ℂ)
    (B : Col K → Fin K → I → ℂ) (eq : ∀ r h, G r h = ∑ i, B r h i) :
    (two F G).det = ∑ s : Fin K → I, (two F (fun r h => B r h (s h))).det := by
  classical
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (s : Fin K → I)
    (σ : Equiv.Perm (Col K)) => ((Equiv.Perm.sign σ:ℤ):ℂ) *
      ∏ j, two F (fun r h => B r h (s h)) (σ j) j)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum]
  congr 1
  simp only [Fintype.prod_sum_type,two,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,eq]
  rw [Fintype.prod_sum,Finset.mul_sum]

abbrev Index (N : ℕ) := Fin (N+1)
abbrev Take (K N : ℕ) := Fin K → Index N

def left (N : ℕ) (E : Col K → ℕ) (r : Col K) (h : Fin K) := (Rotation.P N (E r)).coeff h.val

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

end
end OMA.A274721.Split
