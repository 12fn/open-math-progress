import OrC
import OrD
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

abbrev Pick (K N : ℕ) := Fin K → Option (Fin (N+1))

def scale (A : ℂ) (s : Pick K N) : Col K → ℂ :=
  Sum.elim (fun _ => 1) fun h =>
    match s h with
    | none => 1
    | some i => (T N i.val ((1+A)/2) ((1-A)/2)).coeff h.val

def part (s : Pick K N) (E : Col K → ℕ) (err : Col K → ℂ) :
    Matrix (Col K) (Col K) ℂ :=
  Matrix.of fun r => Sum.elim (fun h => (P N (E r)).coeff h.val) fun h =>
    match s h with
    | none => err r * (P N (E r)).coeff h.val
    | some i => (P N (E r)).coeff i.val

def pieces (s : Pick K N) (E : Col K → ℕ) (err : Col K → ℂ) (A : ℂ) :=
  Matrix.of fun r j => scale A s j * part s E err r j

def elem (N : ℕ) (A u : ℂ) (e h : ℕ) : Option (Fin (N+1)) → ℂ
  | none => u * (P N e).coeff h
  | some i => (T N i.val ((1+A)/2) ((1-A)/2)).coeff h * (P N e).coeff i.val

theorem expand_det (E : Col K → ℕ) (err : Col K → ℂ) (A : ℂ)
    (ha : (1+A)/2 ≠ 0) (hE : ∀ i, E i ≤ N) :
    (m1 N E (fun i => A^E i + err i)).det = ∑ s : Pick K N, (pieces s E err A).det := by
  have he (r : Col K) (h : Fin K) :
      (A^E r + err r)*(P N (E r)).coeff h.val =
      ∑ i, elem N A (err r) (E r) h.val i := by
    rw [add_mul,transfer (hE r) _ A ha,Fintype.sum_option,add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => (P N (E r)).coeff i * (T N i ((1+A)/2) ((1-A)/2)).coeff h.val)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (s : Pick K N)
    (σ : Equiv.Perm (Col K)) => ((Equiv.Perm.sign σ:ℤ):ℂ) * ∏ j, pieces s E err A (σ j) j)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.prod_sum_type]
  simp only [m1,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,he]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [pieces,scale,part]
  · apply Finset.prod_congr rfl
    intro i _
    simp only [pieces,Matrix.of_apply,scale,part,Sum.elim_inr]
    cases s i <;> simp [elem]

def good (s : Pick K N) : Finset (Fin K) :=
  Finset.univ.filter (fun h => (s h).isSome)

def pickVal (s : Pick K N) (h : Fin K) : ℕ := (s h).elim 0 Fin.val

theorem take_some {s : Pick K N} {h : Fin K} (hs : h ∈ good s) :
    ∃ i, s h = some i := by
  simpa [good,Option.isSome_iff_exists] using hs

theorem distinct {s : Pick K N} {E : Col K → ℕ} {err : Col K → ℂ} {A : ℂ}
    (hne : (pieces s E err A).det ≠ 0) :
    (∀ h ∈ good s, K ≤ pickVal s h) ∧ Set.InjOn (pickVal s) (good s) := by
  have ne : (part s E err).det ≠ 0 := by
    intro h
    apply hne
    rw [pieces,Matrix.det_mul_row,h,mul_zero]
  constructor
  · intro h hh
    obtain ⟨i,eq⟩ := take_some hh
    simp only [pickVal,eq,Option.elim_some]
    by_contra! lt
    apply ne
    apply Matrix.det_zero_of_column_eq (i:=Sum.inl (⟨i.val,lt⟩:Fin K))
      (j:=Sum.inr h) (by simp)
    intro r
    simp [part,eq]
  · intro g hg h hh eg
    obtain ⟨i,ei⟩ := take_some hg
    obtain ⟨j,ej⟩ := take_some hh
    simp only [pickVal,ei,ej,Option.elim_some] at eg
    have ij : i = j := Fin.ext eg
    by_contra hne
    apply ne
    apply Matrix.det_zero_of_column_eq (i:=Sum.inr g) (j:=Sum.inr h) (by simpa)
    intro r
    simp [part,ei,ej,ij]

end
end OMA.A274721.Rotation
