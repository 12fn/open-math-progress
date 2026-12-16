import J93
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def neighbors (A B : Finset ℕ) (x : ℕ) :=
  A.filter fun z => z=x ∨ z-x ∈ B ∨ x-z ∈ B

def sparse (A B : Finset ℕ) (D : ℕ) := ∀ x ∈ A, (neighbors A B x).card ≤ D

theorem avoid (hh : sparse A B D) (hu : U ⊆ A) (hc : U.card < s) (hd : 0 < D) :
    ∃ V : Finset ℕ, V.card < s*D ∧
      ∀ x ∈ A, x ∉ V → x ∉ U ∧ ∀ y ∈ U, x-y ∉ B ∧ y-x ∉ B := by
  refine ⟨U.biUnion (neighbors A B),?_,?_⟩
  · refine card_biUnion_le.trans_lt ((sum_le_card_nsmul U _ _ (fun i hi => hh i (hu hi))).trans_lt ?_)
    rw [smul_eq_mul]
    exact Nat.mul_lt_mul_of_pos_right hc hd
  intro x hx ht
  have ha (y) (hy : y ∈ U) : ¬(x=y ∨ x-y ∈ B ∨ y-x ∈ B) :=
    fun he => ht (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,he⟩⟩)
  exact ⟨fun h => ha x h (Or.inl rfl),fun y hy =>
    ⟨fun h => ha y hy (.inr (.inl h)),fun h => ha y hy (.inr (.inr h))⟩⟩

theorem proceed {F : ℕ} {W : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, W t ⊆ E ∧ E.card*b ≤ 4*F*(W t).card ∧ 2*(s*D) ≤ (W t).card)
    (hs : s*D ≤ E.card) (he : 0 < E.card) (hB : 0 ∉ B) (hd : 0 < D) (hs' : sparse E B D)
    (j : ℕ) (hj : j ≤ s) :
    ∃ U ⊆ E, U.card = j ∧ clean B U ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ W t) ∧
      b^j*T.card ≤ (8*F)^j * V.card := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [Collision.clean],T,Subset.rfl,fun _ _ => empty_subset _,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hc,hh',V,hv,ha,hb⟩ := ih (by omega)
    obtain ⟨Z,ht,hz⟩ := avoid hs' hu (by omega : U.card < s) hd
    obtain ⟨x,hx,ht⟩ := select_rect (T:=V) (R:=W) (fun t h => hh t (hv h)) ht hs he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hne,hnew⟩ := hz x hx hx'
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hne,hc],?_,
      retain V W x,(filter_subset ..).trans hv,?_,?_⟩
    · intro u h₁ v h₂
      rcases mem_insert.mp h₁ with rfl|huu <;> rcases mem_insert.mp h₂ with rfl|hvv
      · simpa using hB
      · exact (hnew v hvv).1
      · exact (hnew u huu).2
      exact hh' u huu v hvv
    · intro t h
      obtain ⟨ht,h'⟩ := mem_filter.mp h
      exact insert_subset h' (ha t ht)
    · rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left b hb,Nat.mul_le_mul_left ((8*F)^j) ht]

end
end A239428.Thin
