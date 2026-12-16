import Reach

namespace OMA.S_oeis_a197988
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def sampleFlip : Equiv.Perm (Fin 24) where
  toFun := ![3, 18, 6, 0, 8, 21, 2, 10, 4, 13, 7, 15, 22, 9, 17, 11, 20, 14, 1, 23, 16, 5, 12, 19]
  invFun := ![3, 18, 6, 0, 8, 21, 2, 10, 4, 13, 7, 15, 22, 9, 17, 11, 20, 14, 1, 23, 16, 5, 12, 19]
  left_inv := by decide
  right_inv := by decide

def sampleTurn : Equiv.Perm (Fin 24) where
  toFun := ![1, 0, 3, 2, 5, 6, 4, 8, 7, 10, 9, 12, 13, 11, 15, 14, 17, 16, 19, 20, 18, 22, 23, 21]
  invFun := ![1, 0, 3, 2, 6, 4, 5, 8, 7, 10, 9, 13, 11, 12, 15, 14, 17, 16, 20, 18, 19, 23, 21, 22]
  left_inv := by decide
  right_inv := by decide

abbrev sample : MapData := ⟨24, sampleFlip, sampleTurn, 0⟩

lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d := by decide
lemma sample_no_loop : ∀ d, ¬ sample.turn.SameCycle d (sample.flip d) := by decide
lemma sample_no_multiple : ∀ d e, sample.turn.SameCycle d e →
    sample.turn.SameCycle (sample.flip d) (sample.flip e) → d = e := by decide
lemma sample_vertices : (orbits sample.turn).card = 10 := by decide
lemma sample_euler : (orbits sample.turn).card + (orbits (face sample)).card = sample.size / 2 + 2 := by decide
lemma sample_faces_simple : ∀ d e, (face sample).SameCycle d e → sample.turn.SameCycle d e → d = e := by decide
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sample.turn.SameCycle d e) := by decide
lemma sample_inside : inside sample =
    {({1,19,21,6,3} : Finset (Fin 24)), {5,22,13,10,8}, {12,23,20,17,15}} := by decide
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6 := by
  rw [sample_inside]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  intro F h
  rcases h with rfl | rfl | rfl <;> decide
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3 := by decide
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F := by
  refine ⟨0, ?_, {1,19,21,6,3}, ?_, ?_, ?_⟩ <;> decide
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 1 ∨
    boundaryWord sample d = (boundary 1).reverse := by decide

def sampleRoots : Fin 24 → Fin 24 := ![2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def sampleRanks : Fin 24 → Fin 24 → ℕ := ![![0, 0, 0, 1, 2, 2, 1, 4, 3, 6, 5, 6, 5, 6, 8, 7, 7, 8, 6, 5, 6, 3, 4, 4], ![0, 0, 0, 1, 2, 2, 1, 4, 3, 6, 5, 6, 5, 6, 8, 7, 7, 8, 6, 5, 6, 3, 4, 4], ![0, 1, 0, 0, 7, 6, 7, 9, 8, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 0, 0, 7, 6, 7, 9, 8, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 0, 0, 0, 10, 11, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 0, 0, 0, 10, 11, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 0, 0, 0, 10, 11, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 0, 0, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 0, 0, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 0, 0, 0, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 0, 0, 0, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 0, 0, 0, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 7, 6, 7, 0, 0, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 7, 6, 7, 0, 0, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 7, 6, 7, 9, 8, 0, 0, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 7, 6, 7, 9, 8, 0, 0, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 7, 8, 10, 9, 12, 11, 0, 0, 0, 5, 6, 6], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 7, 8, 10, 9, 12, 11, 0, 0, 0, 5, 6, 6], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 7, 8, 10, 9, 12, 11, 0, 0, 0, 5, 6, 6], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 9, 9, 6, 7, 4, 5, 2, 3, 3, 0, 0, 0], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 9, 9, 6, 7, 4, 5, 2, 3, 3, 0, 0, 0], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 9, 9, 6, 7, 4, 5, 2, 3, 3, 0, 0, 0]]

def sampleParents : Fin 24 → Fin 24 → Fin 24 := ![![0, 1, 2, 2, 6, 6, 2, 8, 4, 10, 7, 12, 22, 12, 15, 11, 20, 16, 19, 23, 19, 5, 21, 21], ![0, 1, 2, 2, 6, 6, 2, 8, 4, 10, 7, 12, 22, 12, 15, 11, 20, 16, 19, 23, 19, 5, 21, 21], ![0, 0, 2, 3, 5, 21, 5, 8, 4, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 2, 3, 5, 21, 5, 8, 4, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 4, 5, 6, 10, 7, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 4, 5, 6, 10, 7, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 4, 5, 6, 10, 7, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 7, 8, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 7, 8, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 11, 12, 13, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 11, 12, 13, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 11, 12, 13, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 13, 7, 12, 22, 12, 14, 15, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 13, 7, 12, 22, 12, 14, 15, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 13, 7, 12, 22, 12, 15, 11, 16, 17, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 13, 7, 12, 22, 12, 15, 11, 16, 17, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 12, 22, 12, 15, 11, 17, 14, 18, 19, 20, 5, 21, 21], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 12, 22, 12, 15, 11, 17, 14, 18, 19, 20, 5, 21, 21], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 12, 22, 12, 15, 11, 17, 14, 18, 19, 20, 5, 21, 21], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 15, 11, 11, 17, 14, 20, 16, 1, 18, 18, 21, 22, 23], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 15, 11, 11, 17, 14, 20, 16, 1, 18, 18, 21, 22, 23], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 15, 11, 11, 17, 14, 20, 16, 1, 18, 18, 21, 22, 23]]

lemma sample_rank_zero : ∀ v d, ¬ sample.turn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v := by decide

lemma sample_rank_step : ∀ v d, ¬ sample.turn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sample.turn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d := by
  unfold avoiding adjacent
  decide

lemma sample_two_connected : ∀ v d e, ¬ sample.turn.SameCycle v d →
    ¬ sample.turn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e := by
  intro v d e hd he
  have h := reach_of_rank (avoiding sample v) (fun x => ¬ sample.turn.SameCycle v x)
    (sampleRoots v) (sampleRanks v) (sampleParents v)
    (sample_rank_zero v) (sample_rank_step v)
  exact (h d hd).1.trans (h e he).2

lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sample.turn.SameCycle v d ∧ ¬ sample.turn.SameCycle v e := by decide

lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e := by
  intro d e
  obtain ⟨v,hd,he⟩ := sample_spare_vertex d e
  have h := sample_two_connected v d e hd he
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (ih hs.1).tail hs.2.2

lemma sample_isPatch : IsPatch (boundary 1) sample := by
  exact ⟨sample_flip, sample_no_loop, sample_no_multiple, sample_connected,
    by rw [sample_vertices]; omega, sample_two_connected, sample_euler,
    sample_faces_simple, sample_degrees, sample_face_sizes, sample_pentagons,
    sample_rim, sample_word⟩

lemma classes_one_nonempty : Nonempty (Classes (boundary 1)) :=
  ⟨Quot.mk _ ⟨sample, sample_isPatch⟩⟩

end OMA.S_oeis_a197988
