import Examples

namespace Jeffs
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

-- Ground is the list of singleton masks on the actual neuron set.
def Reduced (ground c : Code) : Prop :=
  ∀ i ∈ ground, (∃ w ∈ c, sub i w = true) ∧
    ∀ b : Nat, (∀ w ∈ c, sub i w = sub b w) → sub i b = true

def testReduced (ground c d : Code) : Bool :=
  ground.all fun i => has c i && d.all fun b =>
    sub i b || c.any (fun w => sub i w != sub b w)

theorem reduced_of_test {n : Nat} {ground c d : Code} (hg : onGround n c = true)
    (hd : delta n c = d) (h : testReduced ground c d = true) : Reduced ground c := by
  simp only [testReduced, List.all_eq_true, Bool.and_eq_true, has, List.any_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h
  intro i hi
  refine ⟨(h i hi).1, fun b hb => ?_⟩
  obtain ⟨w,hw,he⟩ := (h i hi).1
  have hm : b ∈ d := by
    rw [← hd, mem_delta hg]
    rw [hb w hw] at he
    exact ⟨w,hw,beq_iff_eq.mp he⟩
  rcases (h i hi).2 b hm with e|⟨u,hu,hu'⟩
  · exact e
  · exact False.elim (hu' (hb u hu))

def eight : Code := [1,2,4,8,16,32,64,128]
def nine := 256 :: eight

theorem reduced : Reduced nine source ∧ Reduced eight target :=
  ⟨reduced_of_test deletion.1 source_delta (by decide +kernel),
   reduced_of_test deletion.2.1 target_delta (by decide +kernel)⟩

theorem marked_reduced :
    Reduced (512 :: nine) (mark source) ∧ Reduced (512 :: eight) (mark target) :=
  ⟨reduced_of_test marked_deletion.1.1 mark_source_delta (by decide +kernel),
   reduced_of_test marked_deletion.1.2.1 mark_target_delta (by decide +kernel)⟩

theorem commute (w : Nat) : drop9 (w ||| 512) = drop9 w ||| 512 := by
  unfold drop9
  rw [Nat.and_or_distrib_right]
  rfl

#print axioms reduced
#print axioms marked_reduced
#print axioms commute
end Jeffs
