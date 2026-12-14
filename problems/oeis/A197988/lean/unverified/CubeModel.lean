import Arithmetic

namespace OMA.S_oeis_a197988

def residueLine (n t : ℕ) : ℕ := ∑ c ∈ Finset.range n, if (t+c)%3=1 then 1 else 0
def residuePlane (n t : ℕ) : ℕ := ∑ b ∈ Finset.range n, residueLine n (t+b)
def excludedCube (n : ℕ) : ℕ := ∑ a ∈ Finset.range n, residuePlane n a

lemma residue_three (t : ℕ) : residueLine 3 t=1 := by
  have ht : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases ht with ht | ht | ht <;>
    norm_num [residueLine,Finset.sum_range_succ,Nat.add_mod,ht] <;> decide

lemma residueLine_add_three (n t : ℕ) : residueLine (n+3) t=residueLine n t+1 := by
  unfold residueLine
  rw [Finset.sum_range_add]
  congr 1
  simpa only [residueLine,Nat.add_assoc] using residue_three (t+n)

lemma three_residueLines (n t : ℕ) : (∑ b ∈ Finset.range 3, residueLine n (t+b))=n := by
  unfold residueLine
  rw [Finset.sum_comm]
  have hh (c) : (∑ b ∈ Finset.range 3, if (t+b+c)%3=1 then 1 else 0)=1 := by
    simpa only [residueLine,Nat.add_right_comm] using residue_three (t+c)
  simp_rw [hh]
  simp

lemma residuePlane_add_three (n t : ℕ) : residuePlane (n+3) t=residuePlane n t+2*n+3 := by
  unfold residuePlane
  rw [Finset.sum_range_add]
  simp_rw [residueLine_add_three]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have hh : (∑ b ∈ Finset.range 3, residueLine n (t+(n+b)))=n := by
    simpa only [Nat.add_assoc] using three_residueLines n (t+n)
  rw [hh]
  simp
  omega

lemma three_residuePlanes (n t : ℕ) : (∑ a ∈ Finset.range 3, residuePlane n (t+a))=n^2 := by
  unfold residuePlane
  rw [Finset.sum_comm]
  have hh (b) : (∑ a ∈ Finset.range 3, residueLine n (t+a+b))=n := by
    simpa only [Nat.add_right_comm] using three_residueLines n (t+b)
  simp_rw [hh]
  simp [pow_two]

lemma excludedCube_add_three (n : ℕ) :
    excludedCube (n+3)=excludedCube n+3*n^2+9*n+9 := by
  unfold excludedCube
  rw [Finset.sum_range_add]
  simp_rw [residuePlane_add_three]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,three_residuePlanes]
  simp
  ring

lemma markedCount_add_three (n : ℕ) :
    markedCount (n+3)=markedCount n+6*n^2+18*n+18 := by
  unfold markedCount
  have he : 2*(n+3)^3+1=(2*n^3+1)+3*(6*n^2+18*n+18) := by ring
  rw [he,Nat.add_mul_div_left]
  · omega
  · omega

lemma excludedCube_add_markedCount (n : ℕ) : excludedCube n+markedCount n=n^3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<3
    · interval_cases n <;> norm_num [excludedCube,residuePlane,residueLine,markedCount,Finset.sum_range_succ] <;> decide
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
      have hh := ih k (by omega)
      rw [excludedCube_add_three,markedCount_add_three]
      nlinarith [hh]

def cubeBox (n : ℕ) : Finset (ℕ×ℕ×ℕ) :=
  (Finset.range n) ×ˢ ((Finset.range n) ×ˢ (Finset.range n))

def cubeModel (n : ℕ) : Finset (ℕ×ℕ×ℕ) :=
  (cubeBox n).filter (fun t => (t.1+t.2.1+t.2.2)%3≠1)

lemma card_excludedCube (n : ℕ) :
    ((cubeBox n).filter (fun t => (t.1+t.2.1+t.2.2)%3=1)).card=excludedCube n := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  unfold cubeBox excludedCube residuePlane residueLine
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_product]

lemma card_cubeModel (n : ℕ) : (cubeModel n).card=markedCount n := by
  have hh := Finset.card_filter_add_card_filter_not (s:=cubeBox n)
    (p:=fun t => (t.1+t.2.1+t.2.2)%3=1)
  rw [card_excludedCube] at hh
  change excludedCube n+(cubeModel n).card=(cubeBox n).card at hh
  have hc : (cubeBox n).card=n^3 := by simp [cubeBox,pow_succ,Nat.mul_assoc]
  have hm := excludedCube_add_markedCount n
  omega

def cubeRotation (t : ℕ×ℕ×ℕ) : ℕ×ℕ×ℕ := (t.2.1,t.2.2,t.1)

lemma cubeRotation_mem {n : ℕ} {t : ℕ×ℕ×ℕ} (ht : t ∈ cubeModel n) :
    cubeRotation t ∈ cubeModel n := by
  rcases t with ⟨a,b,c⟩
  simp only [cubeModel,cubeBox,Finset.mem_filter,Finset.mem_product,Finset.mem_range,cubeRotation] at ht ⊢
  obtain ⟨⟨ha,hb,hc⟩,hs⟩ := ht
  refine ⟨⟨hb,hc,ha⟩,?_⟩
  simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hs

lemma cubeRotation_cube (t : ℕ×ℕ×ℕ) : cubeRotation (cubeRotation (cubeRotation t))=t := by
  rcases t with ⟨a,b,c⟩
  rfl

lemma card_cubeRotation_fixed (n : ℕ) :
    ((cubeModel n).filter (fun t => cubeRotation t=t)).card=n := by
  symm
  calc
    n = (Finset.range n).card := by simp
    _ = ((cubeModel n).filter (fun t => cubeRotation t=t)).card := by
      apply Finset.card_nbij (fun a => (a,a,a))
      · intro a ha
        apply Finset.mem_filter.mpr
        refine ⟨?_,rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨ha,ha⟩⟩,?_⟩
        change (a+a+a)%3≠1
        omega
      · intro a _ b _ hab
        exact congrArg Prod.fst hab
      · rintro ⟨a,b,c⟩ ht
        obtain ⟨ht,hfix⟩ := Finset.mem_filter.mp ht
        obtain ⟨hbounds,_⟩ := Finset.mem_filter.mp ht
        have ha := (Finset.mem_product.mp hbounds).1
        simp only [cubeRotation,Prod.mk.injEq] at hfix
        obtain ⟨hba,hcb,hac⟩ := hfix
        exact ⟨a,ha,by subst b; subst c; rfl⟩

lemma cube_naive_reflection_three :
    ((cubeModel 3).filter (fun t => (t.1,t.2.2,t.2.1)=t)).card=6 := by decide

lemma true_reflection_formula_three : reflectionCount 3=2 := by decide

end OMA.S_oeis_a197988
