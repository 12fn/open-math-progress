import Code
namespace DCW

def left (u : W) : Finset ℕ := {u.a,u.b}
def right (u : W) : Finset ℕ := {u.i,u.j}

def hamming (u v : W) :=
  (left u \ left v).card + (left v \ left u).card +
  (right u \ right v).card + (right v \ right u).card

def BinaryCode (v s : ℕ) (l : List W) :=
  (∀ u ∈ l, W.valid v s u) ∧ l.Pairwise (fun u z => 6 ≤ hamming u z)

def BinaryOptimal (v s : ℕ) :=
  (∃ l, BinaryCode v s l ∧ l.length = s*(v-1)/4) ∧
  (∀ l, BinaryCode v s l → l.length ≤ s*(v-1)/4)

variable {v s : ℕ} {u z : W}

theorem member (h : W.valid v s u) (k a b : ℕ) :
    E.mk k a b ∈ edges u ↔
    (k=0 ∧ a ∈ left u ∧ b ∈ left u ∧ a ≠ b) ∨
    (k=1 ∧ a ∈ right u ∧ b ∈ right u ∧ a ≠ b) ∨
    (k=2 ∧ a ∈ left u ∧ b ∈ right u) := by
  simp [edges,left,right]
  unfold W.valid at h
  grind

theorem overlap (A B : Finset ℕ) :
    A.card + B.card ≤ 1 ↔
    (∀ a ∈ A, ∀ b ∈ A, a=b) ∧ (∀ a ∈ B, ∀ b ∈ B, a=b) ∧
    (∀ a ∈ A, ∀ b ∈ B, False) := by
  rw [← Finset.card_le_one,← Finset.card_le_one]
  constructor
  · intro h
    refine ⟨by omega,by omega,?_⟩
    intro a ha b hb
    have := Finset.card_pos.mpr ⟨a,ha⟩
    have := Finset.card_pos.mpr ⟨b,hb⟩
    omega
  · rintro ⟨ha,hb,h⟩
    by_contra! hc
    obtain ⟨a,ha'⟩ := Finset.card_pos.mp (show A.card>0 by omega)
    obtain ⟨b,hb'⟩ := Finset.card_pos.mp (show B.card>0 by omega)
    exact h a ha' b hb'

theorem criterion (hu : W.valid v s u) (hz : W.valid v s z) :
    (edges u).Disjoint (edges z) ↔ 6 ≤ hamming u z := by
  have sizes : ∀ y, W.valid v s y → (left y).card=2 ∧ (right y).card=2 := by
    rintro y ⟨_,_,_,_,hab,hij⟩
    simp [left,right,hab,hij]
  have hd : 6 ≤ hamming u z ↔
      (left u ∩ left z).card + (right u ∩ right z).card ≤ 1 := by
    obtain ⟨a,b⟩ := sizes u hu
    obtain ⟨c,d⟩ := sizes z hz
    have e := Finset.card_sdiff_add_card_inter (left u) (left z)
    have f := Finset.card_sdiff_add_card_inter (left z) (left u)
    have g := Finset.card_sdiff_add_card_inter (right u) (right z)
    have h := Finset.card_sdiff_add_card_inter (right z) (right u)
    rw [Finset.inter_comm] at f h
    unfold hamming
    omega
  rw [hd,overlap,List.disjoint_left]
  simp only [Finset.mem_inter]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro a ⟨i,j⟩ b ⟨k,l⟩
      by_contra ne
      exact h ((member hu 0 a b).mpr (.inl ⟨rfl,i,k,ne⟩))
        ((member hz 0 a b).mpr (.inl ⟨rfl,j,l,ne⟩))
    · rintro a ⟨i,j⟩ b ⟨k,l⟩
      by_contra ne
      exact h ((member hu 1 a b).mpr (.inr (.inl ⟨rfl,i,k,ne⟩)))
        ((member hz 1 a b).mpr (.inr (.inl ⟨rfl,j,l,ne⟩)))
    · rintro a ⟨i,j⟩ b ⟨k,l⟩
      exact h ((member hu 2 a b).mpr (.inr (.inr ⟨rfl,i,k⟩)))
        ((member hz 2 a b).mpr (.inr (.inr ⟨rfl,j,l⟩)))
  · rintro ⟨ha,hb,hc⟩ ⟨k,x,y⟩ h1 h2
    rw [member hu] at h1
    rw [member hz] at h2
    grind

theorem code_iff {l : List W} : Code v s l ↔ BinaryCode v s l := by
  unfold Code BinaryCode
  rw [List.nodup_flatMap]
  refine and_congr_right fun h => ?_
  have he : ∀ a ∈ l, (edges a).Nodup := by
    intro a ha
    obtain ⟨_,_,_,_,hab,hij⟩ := h a ha
    simp [edges,hab,hij,Ne.symm hab,Ne.symm hij]
  rw [and_iff_right he]
  exact ⟨List.Pairwise.imp_of_mem fun ha hb => (criterion (h _ ha) (h _ hb)).mp,
    List.Pairwise.imp_of_mem fun ha hb => (criterion (h _ ha) (h _ hb)).mpr⟩

theorem toBinary (ho : Optimal v s) : BinaryOptimal v s := by
  simpa only [Optimal,BinaryOptimal,← code_iff] using ho
end DCW
