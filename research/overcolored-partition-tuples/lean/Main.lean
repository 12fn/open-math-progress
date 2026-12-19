import Series
namespace OC
open PowerSeries

def first : Set (ℕ × ℕ × ℕ) :=
  {(5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5)}
def second : Set (ℕ × ℕ × ℕ) :=
  {(5,3,2),(4,5,5),(1,3,2),(4,1,9)}

lemma group1 (r s k : ℕ) (h : (r,s,k) ∈ first) : Pass (red (B r s k)) 1 := by
  simp only [first,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact test 1 1 (m:=15) (b:=19) rfl rfl (row1 apair.law)
  · apply test 1 0 (m:=5) (b:=0) rfl rfl
    rw [pow_zero,mul_one]
    exact row2 apair.law
  · exact test 1 0 (m:=23) (b:=2) rfl rfl (row3 apair.law)
  · exact test 1 1 (m:=7) (b:=13) rfl rfl (row4 apair.law)
  · exact test 1 1 (m:=5) (b:=10) rfl rfl (row5 apair.law)

lemma group2 (r s k : ℕ) (h : (r,s,k) ∈ second) : Pass (red (B r s k)) (-1) := by
  simp only [second,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact test 1 1 (m:=15) (b:=21) rfl rfl (row6 apair.law)
  · exact test 1 0 (m:=5) (b:=5) rfl rfl (row7 apair.law)
  · exact test 1 0 (m:=23) (b:=4) rfl rfl (row8 apair.law)
  · exact test 2 2 (m:=14) (b:=23) rfl rfl (row9 apair.law)

/-- Thejitha and Fathima, Conjecture 7.1, both clauses. -/
theorem conjecture71 (n : ℕ) :
    (∀ r s k : ℕ, (r,s,k) ∈ first → bbar r s k (25*n+10) ≡ 0 [ZMOD 5]) ∧
    (∀ r s k : ℕ, (r,s,k) ∈ second → bbar r s k (25*n+20) ≡ 0 [ZMOD 5]) := by
  constructor <;> intro r s k h
  · exact conclusion (group1 r s k h) n 2 (by rw [map_one]; decide +kernel) (by simp)
  · exact conclusion (group2 r s k h) n 4 (by rw [map_neg,map_one]; decide +kernel) (by simp)

/-- The other member of each pair of nonzero residues with equal squares. -/
theorem reflected (n : ℕ) :
    (∀ r s k : ℕ, (r,s,k) ∈ first → bbar r s k (25*n+15) ≡ 0 [ZMOD 5]) ∧
    (∀ r s k : ℕ, (r,s,k) ∈ second → bbar r s k (25*n+5) ≡ 0 [ZMOD 5]) := by
  constructor <;> intro r s k h
  · exact conclusion (group1 r s k h) n 3 (by rw [map_one]; decide +kernel) (by simp)
  · exact conclusion (group2 r s k h) n 1 (by rw [map_neg,map_one]; decide +kernel) (by simp)

#print axioms conjecture71
#print axioms reflected
end OC
