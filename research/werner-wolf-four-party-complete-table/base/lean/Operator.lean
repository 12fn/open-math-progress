import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Walsh

namespace Bell
noncomputable section
open WeakDual
variable {A : Type*}

-- Four parties. Controls with index > 1 are unused.
def op [Ring A] (L : List ℤ) (X : Fin 4 → ℕ → A) :=
  ∑ s ∈ Finset.range 16, (L[s]!.cast : A) *
    (X 0 (bit s 0) * X 1 (bit s 1) * X 2 (bit s 2) * X 3 (bit s 3))

def phaseOp [Ring A] (L : List ℤ) (Y : Fin 4 → A) :=
  op L (fun i j => if j=0 then 1 else Y i)

set_option maxHeartbeats 1000000 in
lemma scalar (L : List ℤ) (hlen : L.length = 16) (Y : Fin 4 → ℂ) :
    phaseOp L Y = 2 * evaluate L (Y 0) (Y 1) (Y 2) (Y 3) := by
  have e : L = [L[0]!,L[1]!,L[2]!,L[3]!,L[4]!,L[5]!,L[6]!,L[7]!,
      L[8]!,L[9]!,L[10]!,L[11]!,L[12]!,L[13]!,L[14]!,L[15]!] := by
    apply List.ext_getElem
    · simpa
    · intro i hi hi'
      rw [hlen] at hi
      interval_cases i <;> simp [getElem!_pos,hlen]
  rw [e]
  norm_num [phaseOp,op,bit,Finset.sum_range_succ,evaluate]
  ring

private lemma mapped {B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (L : List ℤ) (Y : Fin 4 → A) :
    f (phaseOp L Y) = phaseOp L (fun i => f (Y i)) := by
  simp [phaseOp,op,map_sum,apply_ite f]

private lemma inComm [CommCStarAlgebra A] (Y : Fin 4 → A)
    (un : ∀ i, Y i ∈ unitary A) (L : List ℤ) (hlen : L.length = 16)
    {s : ℝ} (h : Optimum (evaluate L) s) : ‖phaseOp L Y‖ ≤ 16*s := by
  have hs := (div_nonneg (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 8)).trans
    (h.1 1 1 1 1 norm_one norm_one norm_one norm_one)
  rw [← (gelfandTransform_isometry A).norm_map_of_map_zero (map_zero _) (phaseOp L Y)]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro φ
  change ‖φ (phaseOp L Y)‖ ≤ _
  rw [mapped φ,scalar _ hlen, norm_mul]
  have hu (i : Fin 4) : ‖φ (Y i)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Unitary.map_mem φ (un i))
  have eb := h.1 _ _ _ _ (hu 0) (hu 1) (hu 2) (hu 3)
  norm_num
  linarith

variable [CStarAlgebra A]
open StarAlgebra
theorem spectral (Y : Fin 4 → A) (un : ∀ i, Y i ∈ unitary A)
    (com : ∀ i j, Commute (Y i) (Y j))
    (L : List ℤ) (hlen : L.length = 16) {s : ℝ} (h : Optimum (evaluate L) s) :
    ‖phaseOp L Y‖ ≤ 16*s := by
  let D := adjoin ℂ (Set.range Y)
  let S := D.topologicalClosure
  have hc : IsClosed (S : Set A) := D.isClosed_topologicalClosure
  have hd : IsMulCommutative D := by
    apply isMulCommutative_adjoin
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact (com i j).eq
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      have hn : IsStarNormal (Y j) := ⟨commute_unitary_star_self (un j)⟩
      exact (hn.commute_star_right (com i j)).eq
  let _ : CommRing S := D.commRingTopologicalClosure (isMulCommutative_iff.mp hd)
  let _ : CommCStarAlgebra S := {}
  let Z : Fin 4 → S := fun i => ⟨Y i,D.le_topologicalClosure <|
    subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  have hz (i : Fin 4) : Z i ∈ unitary S :=
    Unitary.mem_iff.mpr ⟨Subtype.ext (un i).1,Subtype.ext (un i).2⟩
  have E : phaseOp L Y = S.subtype (phaseOp L Z) := (mapped S.subtype L Z).symm
  rw [E]
  exact inComm Z hz L hlen h

private lemma shuffle (a b c d u v w t : A)
    (ub : Commute u b) (uc : Commute u c) (ud : Commute u d)
    (vc : Commute v c) (vd : Commute v d) (wd : Commute w d) :
    a*b*c*d*(u*v*w*t) = a*u*(b*v)*(c*w)*(d*t) := by
  simp only [mul_assoc]
  rw [←mul_assoc d u,←ud.eq,mul_assoc,←mul_assoc c u,←uc.eq,mul_assoc,
    ←mul_assoc b u,←ub.eq,mul_assoc,←mul_assoc d v,←vd.eq,mul_assoc,
    ←mul_assoc c v,←vc.eq,mul_assoc,←mul_assoc d w,←wd.eq,mul_assoc]

theorem upper {n : ℕ} {s : ℝ} (h : Optimum (poly n) s)
    (X : Fin 4 → ℕ → A)
    (un : ∀ i j, j < 2 → X i j ∈ unitary A)
    (com : ∀ i k, i ≠ k → ∀ j l, j < 2 → l < 2 → Commute (X i j) (X k l)) :
    ‖op (table n) X‖ / 16 ≤ s := by
  have hn (i : Fin 4) : IsStarNormal (X i 0) :=
    ⟨commute_unitary_star_self (un i 0 (by decide))⟩
  have su (i : Fin 4) : star (X i 0) ∈ unitary A :=
    Unitary.mem_iff.mpr (by rw [star_star]; exact ⟨(un i 0 (by decide)).2,(un i 0 (by decide)).1⟩)
  have cs (i k : Fin 4) (he : i ≠ k) (l : ℕ) (hl : l < 2) :
      Commute (star (X i 0)) (X k l) :=
    (hn i).commute_star_left (com i k he _ _ (by decide) hl)
  let Y := fun i => X i 1 * star (X i 0)
  have Yu (i : Fin 4) : Y i ∈ unitary A := (unitary A).mul_mem (un i 1 (by decide)) (su i)
  have Yc (i k : Fin 4) : Commute (Y i) (Y k) := by
    by_cases he : i = k
    · rw [he]
    · unfold Y
      apply Commute.mul_left <;> apply Commute.mul_right
      · exact com i k he _ _ (by decide) (by decide)
      · exact (cs k i (Ne.symm he) 1 (by decide)).symm
      · exact cs i k he 1 (by decide)
      · exact (hn k).commute_star_right (cs i k he 0 (by decide))
  let R := star (X 0 0) * star (X 1 0) * star (X 2 0) * star (X 3 0)
  have Ru : R ∈ unitary A := by
    unfold R
    repeat' first | apply (unitary A).mul_mem | exact su _
  have hb (i j : ℕ) : bit i j < 2 := Nat.mod_lt _ (by decide)
  have aux (k : Fin 4) (j : ℕ) (hj : j < 2) :
      X k j * star (X k 0) = if j = 0 then 1 else Y k := by
    interval_cases j
    · exact (un k 0 (by decide)).2
    · rfl
  have eq : op (table n) X * R = phaseOp (table n) Y := by
    unfold R phaseOp op
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc,shuffle _ _ _ _ _ _ _ _
      (cs 0 1 (by decide) _ (hb j 1))
      (cs 0 2 (by decide) _ (hb j 2))
      (cs 0 3 (by decide) _ (hb j 3))
      (cs 1 2 (by decide) _ (hb j 2))
      (cs 1 3 (by decide) _ (hb j 3))
      (cs 2 3 (by decide) _ (hb j 3))]
    simp only [aux _ _ (hb j _)]
  rw [← CStarRing.norm_mul_mem_unitary _ Ru,eq,div_le_iff₀ (by norm_num : (0:ℝ) < 16),mul_comm s]
  exact spectral Y Yu Yc (table n) (by simp [table]) h

#print axioms upper
end
end Bell
