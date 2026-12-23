import Mathlib

/-!
Strong core of a Shapley–Scarf market when some trading cycles are banned.
Agents are `Fin n`; agent `a` owns object `a`. Finite checks are done by the kernel (`decide +kernel`).
-/

namespace BannedExchange

/-- `L a` lists the objects that `a` strictly prefers to its own, best first. -/
abbrev Profile (n : ℕ) := Fin n → List (Fin n)

/-- Position of object `o` for agent `a`: place in the list, then its own object, then everything unacceptable. -/
def rank {n : ℕ} (L : Profile n) (a o : Fin n) : ℕ :=
  if o ∈ L a then (L a).idxOf o else if o = a then (L a).length else n + 1

/-- The trade `w` contains the cycle `c = [c₀, c₁, …]`: `c₀` gets object `c₁`, and so on, the last gets `c₀`. -/
def Uses {n : ℕ} (w : Fin n → Fin n) (c : List (Fin n)) : Prop := c.map w = c.rotate 1

/-- The trade `w` contains no banned cycle. -/
def Legal {n : ℕ} (F : List (List (Fin n))) (w : Fin n → Fin n) : Prop := ∀ c ∈ F, ¬ Uses w c

/-- Allocations: a permutation of the objects, nobody gets an unacceptable object, no banned cycle. -/
def Alloc {n : ℕ} (F : List (List (Fin n))) (L : Profile n) (z : Fin n → Fin n) : Prop :=
  (∀ a, z a = a ∨ z a ∈ L a) ∧ (∀ a b, z a = z b → a = b) ∧ Legal F z

/-- The coalition `S` redistributes its own objects by the trade `w` (which leaves everybody else alone) without
a banned cycle; nobody in `S` is worse off than in `z` and somebody in `S` is better off. -/
def Blocks {n : ℕ} (F : List (List (Fin n))) (L : Profile n) (z : Fin n → Fin n) (S : Finset (Fin n))
    (w : Fin n → Fin n) : Prop :=
  (∀ a, a ∉ S → w a = a) ∧ (∀ a ∈ S, rank L a (w a) ≤ rank L a (z a)) ∧
    (∃ a ∈ S, rank L a (w a) < rank L a (z a)) ∧ (∀ a b, w a = w b → a = b) ∧ Legal F w

/-- Strong core. -/
def InCore {n : ℕ} (F : List (List (Fin n))) (L : Profile n) (z : Fin n → Fin n) : Prop :=
  Alloc F L z ∧ ¬ ∃ S w, Blocks F L z S w

/-- A profile is well formed if no list repeats an object or contains the agent's own object. -/
def WF {n : ℕ} (L : Profile n) : Prop := ∀ a, (L a).Nodup ∧ a ∉ L a

/-- `L'` arises from `L` by moving object `i` up (or in) in other agents' lists and changing nothing else. -/
def Improves {n : ℕ} (L L' : Profile n) (i : Fin n) : Prop :=
  L' i = L i ∧ ∀ a, a ≠ i → (L a).erase i = (L' a).erase i ∧ rank L' a i ≤ rank L a i

/-- Both cores are single allocations, and the owner of the improved object ends strictly worse. -/
def SharpFailure {n : ℕ} (F : List (List (Fin n))) (L L' : Profile n) (i : Fin n) : Prop :=
  WF L ∧ WF L' ∧ Improves L L' i ∧ ∃ x y, (InCore F L x ∧ ∀ z, InCore F L z → z = x) ∧
    (InCore F L' y ∧ ∀ z, InCore F L' z → z = y) ∧ rank L i (x i) < rank L i (y i)

instance {n : ℕ} (w : Fin n → Fin n) (c) : Decidable (Uses w c) := by unfold Uses; infer_instance
instance {n : ℕ} (F) (w : Fin n → Fin n) : Decidable (Legal F w) := by unfold Legal; infer_instance
instance {n : ℕ} (F) (L : Profile n) (z) : Decidable (Alloc F L z) := by unfold Alloc; infer_instance
instance {n : ℕ} (F) (L : Profile n) (z S w) : Decidable (Blocks F L z S w) := by
  unfold Blocks; infer_instance
instance {n : ℕ} (F) (L : Profile n) (z) : Decidable (InCore F L z) := by unfold InCore; infer_instance
instance {n : ℕ} (L : Profile n) : Decidable (WF L) := by unfold WF; infer_instance
instance {n : ℕ} (L L' : Profile n) (i) : Decidable (Improves L L' i) := by unfold Improves; infer_instance

/-- Blocking by a trade, tested only on the agents who move. -/
def Beats {n : ℕ} (L : Profile n) (z w : Fin n → Fin n) : Prop :=
  (∀ a, w a = a ∨ rank L a (w a) ≤ rank L a (z a)) ∧ ∃ a, w a ≠ a ∧ rank L a (w a) < rank L a (z a)

instance {n : ℕ} (L : Profile n) (z w) : Decidable (Beats L z w) := by unfold Beats; infer_instance

/-- An individually rational allocation is never blocked through an agent who keeps its own object. -/
theorem not_blocks {n : ℕ} {F : List (List (Fin n))} {L : Profile n} {z : Fin n → Fin n}
    (hr : ∀ a, rank L a (z a) ≤ rank L a a)
    (h : ∀ w, Beats L z w → (∀ a b, w a = w b → a = b) → ¬ Legal F w) :
    ¬ ∃ S w, Blocks F L z S w := by
  rintro ⟨S, w, h1, h2, ⟨a, ha, hlt⟩, hinj, hleg⟩
  refine h w ⟨fun b => ?_, a, fun hw => ?_, hlt⟩ hinj hleg
  · by_cases hb : b ∈ S
    · exact Or.inr (h2 b hb)
    · exact Or.inl (h1 b hb)
  · rw [hw] at hlt
    exact absurd (hr a) (not_le.mpr hlt)

/-- To show that `x` is the only core allocation it is enough to block every other allocation by a trade from a short list. -/
theorem core_unique {n : ℕ} {F : List (List (Fin n))} {L : Profile n} {x : Fin n → Fin n}
    (W : List (Fin n → Fin n)) (hW : ∀ w ∈ W, (∀ a b, w a = w b → a = b) ∧ Legal F w)
    (h : ∀ z, Alloc F L z → z = x ∨ ∃ w ∈ W, Beats L z w) :
    ∀ z, InCore F L z → z = x := by
  intro z hz
  rcases h z hz.1 with h | ⟨w, hw, hb, a, hne, hlt⟩
  · exact h
  · refine absurd ⟨Finset.univ.filter fun a => w a ≠ a, w, ?_, ?_, ⟨a, by simpa using hne, hlt⟩, hW w hw⟩ hz.2
    · intro b hb'; simpa using hb'
    · intro b hb'; exact (hb b).resolve_left (by simpa using hb')

/-- **Four agents, one banned three-cycle, complete lists.** Only 0→1→2→0 is banned. Object 1 moves up in agent 3's list.
Agent 1 falls from its first choice, object 2, to object 3. -/
theorem four_agents_one_ban :
    SharpFailure [[0, 1, 2]] (![[1, 2, 3], [2, 3, 0], [0, 3, 1], [0, 1, 2]] : Profile 4)
      ![[1, 2, 3], [2, 3, 0], [0, 3, 1], [1, 0, 2]] 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, ![1, 2, 3, 0], ![2, 3, 0, 1],
    ⟨⟨by decide +kernel, not_blocks (by decide +kernel) (by decide +kernel)⟩,
      core_unique [![1, 2, 3, 0], ![1, 3, 2, 0], ![2, 1, 0, 3]] (by decide +kernel) (by decide +kernel)⟩,
    ⟨⟨by decide +kernel, not_blocks (by decide +kernel) (by decide +kernel)⟩,
      core_unique [![1, 3, 2, 0], ![2, 1, 0, 3], ![0, 2, 3, 1]] (by decide +kernel) (by decide +kernel)⟩, by decide +kernel⟩

/-- The two cycles on which the statuses do not matter in P1 (they are the only other long cycles of its digraph). -/
def free1 : List (List (List (Fin 4))) := [[], [[1, 2, 3]], [[0, 1, 2, 3]], [[1, 2, 3], [0, 1, 2, 3]]]

/-- **P1.** 0→3→2→1→0 is banned, its shortcut 0→3→1→0 and the swaps are not. Agent 0 falls from object 3 to object 1. -/
theorem P1 : ∀ G ∈ free1, SharpFailure ([0, 3, 2, 1] :: G)
    (![[3, 1], [2], [1, 3], [2, 1, 0]] : Profile 4) ![[3, 1], [0, 2], [1, 3], [2, 1, 0]] 0 := by
  intro G hG
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ![3, 2, 1, 0], ![1, 0, 3, 2],
    ⟨⟨?_, not_blocks (by decide +kernel) ?_⟩,
      core_unique [![3, 1, 2, 0], ![0, 2, 1, 3]] ?_ ?_⟩, ⟨⟨?_, not_blocks (by decide +kernel) ?_⟩,
      core_unique [![1, 0, 2, 3], ![3, 0, 2, 1], ![0, 1, 3, 2]] ?_ ?_⟩,
    by decide +kernel⟩ <;> (revert G; decide +kernel)

/-- The other long cycles of the digraph of P2. -/
def free2 : List (List (List (Fin 4))) := [[], [[0, 2, 1]], [[0, 2, 3, 1]], [[0, 3, 1]], [[0, 3, 1, 2]], [[0, 3, 2]], [[1, 2, 3]], [[0, 2, 1], [0, 2, 3, 1]], [[0, 2, 1], [0, 3, 1]], [[0, 2, 1], [0, 3, 1, 2]], [[0, 2, 1], [0, 3, 2]], [[0, 2, 1], [1, 2, 3]], [[0, 2, 3, 1], [0, 3, 1]], [[0, 2, 3, 1], [0, 3, 1, 2]], [[0, 2, 3, 1], [0, 3, 2]], [[0, 2, 3, 1], [1, 2, 3]], [[0, 3, 1], [0, 3, 1, 2]], [[0, 3, 1], [0, 3, 2]], [[0, 3, 1], [1, 2, 3]], [[0, 3, 1, 2], [0, 3, 2]], [[0, 3, 1, 2], [1, 2, 3]], [[0, 3, 2], [1, 2, 3]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1, 2]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 2]], [[0, 2, 1], [0, 2, 3, 1], [1, 2, 3]], [[0, 2, 1], [0, 3, 1], [0, 3, 1, 2]], [[0, 2, 1], [0, 3, 1], [0, 3, 2]], [[0, 2, 1], [0, 3, 1], [1, 2, 3]], [[0, 2, 1], [0, 3, 1, 2], [0, 3, 2]], [[0, 2, 1], [0, 3, 1, 2], [1, 2, 3]], [[0, 2, 1], [0, 3, 2], [1, 2, 3]], [[0, 2, 3, 1], [0, 3, 1], [0, 3, 1, 2]], [[0, 2, 3, 1], [0, 3, 1], [0, 3, 2]], [[0, 2, 3, 1], [0, 3, 1], [1, 2, 3]], [[0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2]], [[0, 2, 3, 1], [0, 3, 1, 2], [1, 2, 3]], [[0, 2, 3, 1], [0, 3, 2], [1, 2, 3]], [[0, 3, 1], [0, 3, 1, 2], [0, 3, 2]], [[0, 3, 1], [0, 3, 1, 2], [1, 2, 3]], [[0, 3, 1], [0, 3, 2], [1, 2, 3]], [[0, 3, 1, 2], [0, 3, 2], [1, 2, 3]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1], [0, 3, 1, 2]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1], [0, 3, 2]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1], [1, 2, 3]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1, 2], [1, 2, 3]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 2], [1, 2, 3]], [[0, 2, 1], [0, 3, 1], [0, 3, 1, 2], [0, 3, 2]], [[0, 2, 1], [0, 3, 1], [0, 3, 1, 2], [1, 2, 3]], [[0, 2, 1], [0, 3, 1], [0, 3, 2], [1, 2, 3]], [[0, 2, 1], [0, 3, 1, 2], [0, 3, 2], [1, 2, 3]], [[0, 2, 3, 1], [0, 3, 1], [0, 3, 1, 2], [0, 3, 2]], [[0, 2, 3, 1], [0, 3, 1], [0, 3, 1, 2], [1, 2, 3]], [[0, 2, 3, 1], [0, 3, 1], [0, 3, 2], [1, 2, 3]], [[0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2], [1, 2, 3]], [[0, 3, 1], [0, 3, 1, 2], [0, 3, 2], [1, 2, 3]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1], [0, 3, 1, 2], [0, 3, 2]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1], [0, 3, 1, 2], [1, 2, 3]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1], [0, 3, 2], [1, 2, 3]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2], [1, 2, 3]], [[0, 2, 1], [0, 3, 1], [0, 3, 1, 2], [0, 3, 2], [1, 2, 3]], [[0, 2, 3, 1], [0, 3, 1], [0, 3, 1, 2], [0, 3, 2], [1, 2, 3]], [[0, 2, 1], [0, 2, 3, 1], [0, 3, 1], [0, 3, 1, 2], [0, 3, 2], [1, 2, 3]]]

/-- **P2.** 1→3→2→1 is banned, while 0→3→2→1→0 and the swaps are not. Agent 2 falls from object 1 to object 0. -/
theorem P2 : ∀ G ∈ free2, SharpFailure ([1, 3, 2] :: G)
    (![[3], [3, 0], [1, 0, 3], [2, 1]] : Profile 4) ![[2, 3], [3, 2, 0], [1, 0, 3], [2, 1]] 2 := by
  intro G hG
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ![3, 0, 1, 2], ![2, 3, 0, 1],
    ⟨⟨?_, not_blocks (by decide +kernel) ?_⟩,
      core_unique [![3, 0, 1, 2], ![0, 1, 3, 2]] ?_ ?_⟩, ⟨⟨?_, not_blocks (by decide +kernel) ?_⟩,
      core_unique [![2, 1, 0, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] ?_ ?_⟩,
    by decide +kernel⟩ <;> (revert G; decide +kernel)

/-! ### Three agents are not enough -/

/-- Respecting improvement in its strongest form (it implies the best-allotment and the worst-allotment versions): whenever both allocations are in the cores, the owner of the improved object is
not worse off in any core allocation of the second profile than in any core allocation of the first one. -/
def NeverWorse {n : ℕ} (F : List (List (Fin n))) : Prop :=
  ∀ L L' : Profile n, ∀ i, WF L → WF L' → Improves L L' i → ∀ z z', InCore F L z → InCore F L' z' →
    rank L i (z' i) ≤ rank L i (z i)

/-- The well-formed lists of one agent among three. -/
def lists3 (a : Fin 3) : List (List (Fin 3)) :=
  [[], [a + 1], [a + 2], [a + 1, a + 2], [a + 2, a + 1]]

theorem mem_lists3 (a : Fin 3) (l : List (Fin 3)) (h : l.Nodup ∧ a ∉ l) : l ∈ lists3 a := by
  match l with
  | [] => simp [lists3]
  | [x] => revert a x; decide
  | [x, y] => revert a x y; decide
  | x :: y :: z :: t =>
    exfalso
    have key : ∀ a x y z : Fin 3, a ≠ x → a ≠ y → a ≠ z → x ≠ y → x ≠ z → y ≠ z → False := by
      intro a x y z; omega
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    exact key a x y z h.2.1 h.2.2.1 h.2.2.2.1 h.1.1.1 h.1.1.2.1 h.1.2.1.1

/-- The nontrivial trades of three agents. -/
def trades3 : List (Fin 3 → Fin 3) := [![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![1, 2, 0], ![2, 0, 1]]

/-- The four sets of banned three-cycles. -/
def bans3 : List (List (List (Fin 3))) := [[], [[0, 1, 2]], [[0, 2, 1]], [[0, 1, 2], [0, 2, 1]]]

/-- `Improves`, one agent at a time. -/
def Imp1 {n : ℕ} (i a : Fin n) (l m : List (Fin n)) : Prop :=
  if a = i then m = l else l.erase i = m.erase i ∧ rank (fun _ => m) a i ≤ rank (fun _ => l) a i

instance {n : ℕ} (i a : Fin n) (l m) : Decidable (Imp1 i a l m) := by unfold Imp1; infer_instance

theorem Improves.imp1 {n : ℕ} {L L' : Profile n} {i : Fin n} (h : Improves L L' i) (a : Fin n) :
    Imp1 i a (L a) (L' a) := by
  unfold Imp1
  split_ifs with e
  · subst e; exact h.1
  · exact h.2 a e

/-- The finite check behind `three_agents`, for one ban and one owner. -/
def Check3 (F : List (List (Fin 3))) (i : Fin 3) (l0 : List (Fin 3)) : Prop :=
  ∀ m0 ∈ lists3 0, Imp1 i 0 l0 m0 → ∀ l1 ∈ lists3 1, ∀ m1 ∈ lists3 1, Imp1 i 1 l1 m1 →
    ∀ l2 ∈ lists3 2, ∀ m2 ∈ lists3 2, Imp1 i 2 l2 m2 →
    ∀ z, Alloc F ![l0, l1, l2] z → ∀ z', Alloc F ![m0, m1, m2] z' →
      rank ![l0, l1, l2] i (z' i) ≤ rank ![l0, l1, l2] i (z i) ∨
      ∃ w ∈ trades3, (Beats ![l0, l1, l2] z w ∨ Beats ![m0, m1, m2] z' w) ∧
        (∀ a b, w a = w b → a = b) ∧ Legal F w

instance (F i l0) : Decidable (Check3 F i l0) := by unfold Check3; infer_instance

set_option maxHeartbeats 0 in
theorem finite3 : ∀ F ∈ bans3, ∀ i, ∀ l0 ∈ lists3 0, Check3 F i l0 := by
  simp only [bans3, lists3, List.forall_mem_cons, Fin.forall_fin_succ]
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem not_inCore_of_beats {n : ℕ} {F : List (List (Fin n))} {L : Profile n} {z w : Fin n → Fin n}
    (hw : (∀ a b, w a = w b → a = b) ∧ Legal F w) (h : Beats L z w) : ¬ InCore F L z := by
  intro hz
  obtain ⟨hb, a, hne, hlt⟩ := h
  refine hz.2 ⟨Finset.univ.filter fun a => w a ≠ a, w, ?_, ?_, ⟨a, by simpa using hne, hlt⟩, hw⟩
  · intro b hb'; simpa using hb'
  · intro b hb'; exact (hb b).resolve_left (by simpa using hb')

/-- **Minimality.** With three agents, respecting improvement holds whichever three-cycles are banned. -/
theorem three_agents : ∀ F ∈ bans3, NeverWorse F := by
  intro F hF L L' i h h' hi z z' hz hz'
  have e : ∀ M : Profile 3, M = ![M 0, M 1, M 2] := fun M => by
    funext a; fin_cases a <;> rfl
  have := finite3 F hF i (L 0) (mem_lists3 0 _ (h 0)) (L' 0) (mem_lists3 0 _ (h' 0)) (hi.imp1 0)
    (L 1) (mem_lists3 1 _ (h 1)) (L' 1) (mem_lists3 1 _ (h' 1)) (hi.imp1 1)
    (L 2) (mem_lists3 2 _ (h 2)) (L' 2) (mem_lists3 2 _ (h' 2)) (hi.imp1 2)
  rw [← e L, ← e L'] at this
  rcases this z hz.1 z' hz'.1 with h1 | ⟨w, -, hb | hb, hw⟩
  · exact h1
  · exact absurd hz (not_inCore_of_beats hw hb)
  · exact absurd hz' (not_inCore_of_beats hw hb)

/-- The four-agent failure in the same terms: this fails when only 0→1→2→0 is banned. -/
theorem four_agents_not_neverWorse : ¬ NeverWorse ([[0, 1, 2]] : List (List (Fin 4))) := by
  intro h
  obtain ⟨h1, h2, h3, x, y, hx, hy, hlt⟩ := four_agents_one_ban
  exact absurd (h _ _ _ h1 h2 h3 x y hx.1 hy.1) (not_le.mpr hlt)

end BannedExchange

#print axioms BannedExchange.four_agents_one_ban
#print axioms BannedExchange.P1
#print axioms BannedExchange.P2
#print axioms BannedExchange.three_agents
#print axioms BannedExchange.four_agents_not_neverWorse
