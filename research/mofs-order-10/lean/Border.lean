import Vectors

namespace Lift

theorem ok_add (m n : ℕ) (hm : OK m) (hn : OK n) : OK (m+n) := by
  obtain ⟨f,hf⟩ := hm
  obtain ⟨g,hg⟩ := hn
  let e : Fin (m+n) ≃ Fin m ⊕ Fin n := Fintype.equivOfCardEq (by simp)
  refine ⟨fun a i => Sum.elim (f a) (g a) (e i), ?_⟩
  intro a c h
  rw [e.sum_comp (fun x => s (Sum.elim (f a) (g a) x) * s (Sum.elim (f c) (g c) x))]
  simp [Fintype.sum_sum_type, hf a c h, hg a c h]

theorem ok_all (n : ℕ) (h : 16 ≤ n) (d : 4 ∣ n) : OK n := by
  by_cases hn : n < 32
  · have hc : n = 16 ∨ n = 20 ∨ n = 24 ∨ n = 28 := by omega
    rcases hc with rfl|rfl|rfl|rfl
    · exact ok16
    · exact ok20
    · exact ok24
    · exact ok28
  · have hi := ok_all (n-16) (by omega) (by omega)
    simpa [Nat.sub_add_cancel h] using ok_add _ _ hi ok16
termination_by n

abbrev New (b : ℕ) := Fin b × J
abbrev T (b : ℕ) := I ⊕ New b

structure Border (b : ℕ) where
  top : K → Fin b → I → Bool
  bot : K → Fin b → T b → Bool
  topBal : ∀ a u, ∑ i, s (top a u i) = 0
  botBal : ∀ a u, ∑ i, s (bot a u i) = 0
  join : ∀ a c, a ≠ c → (∑ u, ((∑ i, s (top a u i) * s (top c u i)) +
                                    (∑ j, s (bot a u j) * s (bot c u j)))) = 0

theorem borderOne : Nonempty (Border 1) := by
  let e : T 1 ≃ Fin 14 := Fintype.equivOfCardEq (by simp [T,New,I,J])
  refine ⟨⟨fun a _ i => l a i, fun a _ j => r a (e j), fun a _ => lb a, ?_, ?_⟩⟩
  · intro a u
    exact (e.sum_comp (fun j => s (r a j))).trans (rb a)
  · intro a c h
    simp only [e.sum_comp (fun j => s (r a j) * s (r c j)), split a c h, Finset.sum_const_zero]

variable {A B : Type} [Fintype A] [Fintype B]
def paired (e : A ≃ B × Bool) (f : B → Bool) (i : A) := f (e i).1 ^^ (e i).2

theorem pairedBal (e : A ≃ B × Bool) (f : B → Bool) : ∑ i, s (paired e f i) = 0 := by
  unfold paired
  rw [e.sum_comp (fun t => s (f t.1 ^^ t.2))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro x _
  cases hh : f x <;> simp [s,hh]

theorem pairedDot (e : A ≃ B × Bool) (f g : B → Bool) :
    ∑ i, s (paired e f i)*s (paired e g i) = 2 * ∑ t, s (f t)*s (g t) := by
  unfold paired
  rw [e.sum_comp (fun t => s (f t.1 ^^ t.2)*s (g t.1 ^^ t.2))]
  have aux (x y z : Bool) : s (x ^^ z)*s (y ^^ z) = s x*s y := by
    cases x <;> cases y <;> cases z <;> decide
  simp [Fintype.sum_prod_type, aux, Finset.mul_sum, two_mul]

theorem borderLarge (b : ℕ) (h : 2 ≤ b) : Nonempty (Border b) := by
  have hb : 16 ≤ b * (10+2*b) :=
    le_trans (by decide : 16 ≤ 2*10) (Nat.mul_le_mul h (by omega))
  have hd : 4 ∣ b * (10+2*b) := by
    have : 2 ∣ b ∨ 2 ∣ 5+b := by omega
    have hh : 2 ∣ b * (5+b) := this.elim (fun p => dvd_mul_of_dvd_left p _)
      (fun p => dvd_mul_of_dvd_right p _)
    obtain ⟨q,eq⟩ := hh
    exact ⟨q, by linear_combination 2 * eq⟩
  obtain ⟨f,hf⟩ := ok_all _ hb hd
  let L := Fin 5
  let R := Fin (5+2*b)
  let e : I ≃ L × Bool := Fintype.equivOfCardEq (by simp [I,L])
  let e' : T b ≃ R × Bool := Fintype.equivOfCardEq (by simp [R,T,I,New,J]; ring)
  let p : (Fin b × (L ⊕ R)) ≃ Fin (b*(10+2*b)) :=
    Fintype.equivOfCardEq (by simp [L,R,← add_assoc])
  let g := fun a u (j : L ⊕ R) => f a (p (u,j))
  refine ⟨⟨fun a u => paired e (fun i => g a u (.inl i)),
            fun a u => paired e' (fun i => g a u (.inr i)),
            fun _ _ => pairedBal _ _, fun _ _ => pairedBal _ _, ?_⟩⟩
  intro a c ne
  have hz := p.sum_comp (fun t => s (f a t)*s (f c t))
  rw [hf a c ne, Fintype.sum_prod_type] at hz
  simp only [Fintype.sum_sum_type] at hz
  simp only [pairedDot, ← mul_add, ← Finset.mul_sum, g, hz, mul_zero]

theorem borderExists (b : ℕ) : Nonempty (Border b) := by
  match b with
  | 0 => exact ⟨⟨fun _ _ _ => true, fun _ _ _ => true, fun _ u => Fin.elim0 u,
                 fun _ u => Fin.elim0 u, fun _ _ _ => by simp⟩⟩
  | 1 => exact borderOne
  | n+2 => exact borderLarge _ (by omega)

end Lift
