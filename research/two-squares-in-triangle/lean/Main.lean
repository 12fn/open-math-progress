import Upper

namespace Packing
noncomputable section

/-- A horizontal square of side s, bottom height z above the base. -/
def stack (z s : ℝ) (hs : 0 < s) : Square :=
  ⟨(0,-r/6+z+s/2),(1,0),s,by norm_num [N],hs⟩

lemma limits {z s : ℝ} {hs : 0 < s} {p : Pt} (h : p ∈ (stack z s hs).body) :
    |p.1| ≤ s/2 ∧ -r/6+z ≤ p.2 ∧ p.2 ≤ -r/6+z+s := by
  simp only [Square.body,Set.mem_ofPred_eq,stack,dot,det,Prod.fst_sub,Prod.snd_sub,
    one_mul,zero_mul,sub_zero,add_zero] at h
  have := abs_le.mp h.2
  exact ⟨h.1,by linarith,by linarith⟩

lemma fits {z s : ℝ} {hs : 0 < s} (hz : 0 ≤ z) (hw : 2*z+(2+r)*s ≤ r) :
    (stack z s hs).body ⊆ triangle := by
  intro p hp
  obtain ⟨hx,hl,ht⟩ := limits hp
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 rpos.le
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 rpos.le
  simp only [triangle,Set.mem_ofPred_eq,dot,U,V,W]
  exact ⟨by linarith,by linarith,by linarith⟩

def bigSquare := stack 0 q qpos
def smallSquare := stack q (q^2) (pow_pos qpos _)

theorem witness : Packed bigSquare smallSquare := by
  refine ⟨fits (by norm_num) (by linarith [qr]),fits qpos.le ?_,?_⟩
  · apply le_of_eq
    linear_combination (q+1)*qr
  · have h : bigSquare.body ⊆ (Set.univ : Set ℝ) ×ˢ Set.Iic (-r/6+q) := by
      intro p hp
      exact ⟨Set.mem_univ _,by simpa using (limits hp).2.2⟩
    have hi := interior_mono h
    rw [interior_prod_eq,interior_Iic] at hi
    apply Set.disjoint_left.mpr
    intro p hp hz
    have hp' : p.2 < -r/6+q := (hi hp).2
    exact hp'.not_ge (limits (interior_subset hz)).2.1

def sums : Set ℝ := {t | ∃ A B : Square, Packed A B ∧ t = A.s+B.s}

theorem optimum : IsGreatest sums (18-10*Real.sqrt 3) := by
  refine ⟨⟨bigSquare,smallSquare,witness,qval.symm⟩,?_⟩
  rintro _ ⟨A,B,h,rfl⟩
  exact upper h

#print axioms Packing.optimum
#print axioms Packing.equality_sides
#print axioms Packing.equality_layout
