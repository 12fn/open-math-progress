import PureIV5
namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

lemma twice (hP : P≠0) (hx : P.IsRoot x) (hd : (derivative P).IsRoot x) :
    1<rootMultiplicity x P := by
  apply (one_lt_rootMultiplicity_iff_isRoot_iterate_derivative hP).mpr
  intro i hi
  interval_cases i
  · exact hx
  exact hd

lemma drop [CharP F p] (hP : P≠0) (hf : f.eval x≠0) (hx : P.IsRoot x)
    (hr : rootMultiplicity x P<p) :
    f*derivative P≠0 ∧
    rootMultiplicity x (f*derivative P)=rootMultiplicity x P-1 := by
  have hp := (rootMultiplicity_pos hP).mpr hx
  have hz : (rootMultiplicity x P : F) ∈ nonZeroDivisors F := by
    rw [mem_nonZeroDivisors_iff_ne_zero,Ne,CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt hp hr
  have ht := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hx hz
  have h₁ : derivative P≠0 := by
    intro he
    have hh := twice hP hx (by rw [he];simp)
    rw [he,rootMultiplicity_zero] at ht
    omega
  have h₂ : f≠0 := by intro he; simp [he] at hf
  have hu := mul_ne_zero h₂ h₁
  refine ⟨hu,?_⟩
  have hh : rootMultiplicity x f=0 := Nat.eq_zero_of_not_pos (mt (rootMultiplicity_pos h₂).mp hf)
  rw [rootMultiplicity_mul hu,hh,zero_add,ht]

noncomputable def iter (f : F[X]) (l : ℕ) (P : F[X]) := (fun A => f*derivative A)^[l] P

lemma multiplicity [CharP F p] (hD : D≤p) (hP : P≠0) (hf : f.eval x≠0)
    (hv : ∀ l<D, (iter f l P).eval x=0) : D≤rootMultiplicity x P := by
  induction D generalizing P with
  | zero => omega
  | succ D ih =>
    have hx : P.IsRoot x := hv 0 (by omega)
    by_contra! h
    obtain ⟨hne,he⟩ := drop (p:=p) hP hf hx (by omega)
    have ht := ih (by omega) hne (fun l hl => by
      simpa only [iter,Function.iterate_succ_apply] using hv (l+1) (by omega))
    have := (rootMultiplicity_pos hP).mpr hx
    omega

lemma count (S : Finset F) (hD : 0<D) (hP : P≠0)
    (h : ∀ x∈S, D≤rootMultiplicity x P) : S.card*D≤P.natDegree := by
  classical
  have hs : S⊆P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hP,← rootMultiplicity_pos hP]
    exact lt_of_lt_of_le hD (h x hx)
  calc S.card*D
    _ = ∑ _x∈S, D := by simp
    _ ≤ ∑ x∈S, P.roots.count x := sum_le_sum (fun x hx => by rw [count_roots]; exact h x hx)
    _ ≤ ∑ x∈P.roots.toFinset, P.roots.count x := sum_le_sum_of_subset hs
    _ ≤ P.natDegree := by rw [Multiset.toFinset_sum_count_eq];exact card_roots' _

end FourSquareRefinement.Stepanov
