import Equivalence

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem fixed_injective {n m : ℕ} (hn : a n = n) (hm : a m = m)
    (he : signature n = signature m) : n = m := by
  have h := congrArg candidate he
  rw [candidate_of_signature, candidate_of_signature, hn, hm] at h
  have e := congrArg a h
  rwa [stripped_a, stripped_a, hn, hm] at e

theorem sum_le_length (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) : ds.sum ≤ 9*ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have h' := hd d List.mem_cons_self
    simp only [List.sum_cons,List.length_cons]
    omega

theorem signature_digit_bound (n L : ℕ) (hn : n < 10^L) :
    let z := signature n
    z.sum < 9*L+1 ∧ z.excess < 9*L+1 ∧ z.three < 9*L+1 ∧ z.seven < 9*L+1 := by
  let ds := Nat.digits 10 n
  have hl : ds.length ≤ L := (Nat.digits_length_le_iff (by decide) _).mpr hn
  have hd : ∀ d ∈ ds, d < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  have h := sum_le_length ds hd
  have hh := signature_bounds ds hd
  change ds.sum < _ ∧ total delta ds < _ ∧ total threes ds < _ ∧ total sevens ds < _
  omega

abbrev FixedBelow (L : ℕ) := {n : Fin (10^L) // a n.val = n.val}

theorem fixed_count_bound (L : ℕ) : Fintype.card (FixedBelow L) ≤ (9*L+1)^4 := by
  let encode (n : FixedBelow L) : Fin (9*L+1) × Fin (9*L+1) × Fin (9*L+1) × Fin (9*L+1) :=
    let z := signature n.val.val
    let h := signature_digit_bound n.val.val L n.val.isLt
    (⟨z.sum,h.1⟩,⟨z.excess,h.2.1⟩,⟨z.three,h.2.2.1⟩,⟨z.seven,h.2.2.2⟩)
  have hi : Function.Injective encode := by
    intro m n h
    have h₁ := congrArg (fun q => (q.1 : ℕ)) h
    have h₂ := congrArg (fun q => (q.2.1 : ℕ)) h
    have h₃ := congrArg (fun q => (q.2.2.1 : ℕ)) h
    have h₄ := congrArg (fun q => (q.2.2.2 : ℕ)) h
    apply Subtype.ext
    apply Fin.ext
    apply fixed_injective m.property n.property
    cases he : signature m.val.val
    cases hf : signature n.val.val
    simp [encode,he,hf] at h₁ h₂ h₃ h₄
    simp [*]
  calc
    _ ≤ _ := Fintype.card_le_of_injective encode hi
    _ = _ := by simp [Fintype.card_prod]; ring

end OMA.DecimalMultinomial
