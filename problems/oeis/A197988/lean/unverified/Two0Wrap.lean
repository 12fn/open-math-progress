import Two0Data
namespace OMA.S_oeis_a197988.Two0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
lemma wrap1 : ∀ d, sample.flip (sample.flip d)=d ∧ sample.flip d≠d := sample_flip
#check wrap1
lemma wrap2 : ∀ d, ¬sample.turn.SameCycle d (sample.flip d) := sample_no_loop
#check wrap2
lemma wrap3 : ∀ d e, sample.turn.SameCycle d e → sample.turn.SameCycle (sample.flip d) (sample.flip e) → d=e := sample_no_multiple
#check wrap3
lemma wrap4 : ∀ d e, Relation.ReflTransGen (adjacent sample) d e := sample_connected
#check wrap4
lemma wrap5 : 3≤(orbits sample.turn).card := sample_vertices
#check wrap5
lemma wrap6 : ∀ v d e, ¬sample.turn.SameCycle v d → ¬sample.turn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e := sample_two_connected
#check wrap6
lemma wrap7 : (orbits sample.turn).card+(orbits(face sample)).card=sample.size/2+2 := sample_euler
#check wrap7
lemma wrap8 : ∀ d e, (face sample).SameCycle d e → sample.turn.SameCycle d e → d=e := sample_faces_simple
#check wrap8
lemma wrap9 : ∀ d, degree sample d=3 ∨ (degree sample d=2 ∧ ∃e∈outside sample,sample.turn.SameCycle d e) := sample_degrees
#check wrap9
lemma wrap10 : ∀ F∈inside sample,F.card=5∨F.card=6 := sample_face_sizes
#check wrap10
lemma wrap11 : ((inside sample).filter(fun F=>F.card=5)).card=3 := sample_pentagons
#check wrap11
lemma wrap12 : ∃d∈outside sample,∃F∈inside sample,F.card=5∧sample.flip d∈F := sample_rim
#check wrap12
lemma wrap13 : ∃d∈outside sample,boundaryWord sample d=boundary 2∨boundaryWord sample d=(boundary 2).reverse := sample_word
#check wrap13
lemma wrap_final : IsPatch (boundary 2) sample := ⟨wrap1,wrap2,wrap3,wrap4,wrap5,wrap6,wrap7,wrap8,wrap9,wrap10,wrap11,wrap12,wrap13⟩
#check wrap_final
end OMA.S_oeis_a197988.Two0
