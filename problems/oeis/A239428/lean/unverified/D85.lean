import D84
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


open Finset

def tally (m s : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => tally m s r + strip m s r

theorem tally_bound (m s r : ℕ) :
    tally m s r ≤ ∑ u ∈ range r, ((range m).filter (fun j => s.testBit (32*j+u))).card := by
  induction r with
  | zero => simp [tally]
  | succ r ih => rw [tally,sum_range_succ];exact Nat.add_le_add ih (strip_le m s r)

theorem tally_spec {s : ℕ} (hs : Valid i s) (m : ℕ) :
    tally m s 32 ≤ (good i (i+32*m)).card := by
  apply (tally_bound m s 32).trans
  let g := fun u => (range m).filter (fun j => s.testBit (32*j+u))
  rw [← card_sigma (range 32) g]
  apply card_le_card_of_injOn (fun z => i+(32*z.2+z.1)+1)
  · intro z hz
    obtain ⟨hu,hj⟩ := mem_sigma.mp hz
    obtain ⟨hl,hh⟩ := mem_filter.mp hj
    have hu' := mem_range.mp hu
    have hl' := mem_range.mp hl
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,hs _ hh⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    have hx := mem_range.mp (mem_sigma.mp h).1
    have hx' := mem_range.mp (mem_sigma.mp h').1
    dsimp at he hx hx'
    have : x=x' := by omega
    have : y=y' := by omega
    subst x' y'
    rfl

theorem good_split {b u : ℕ} (hb : b ≤ u) :
    (good 0 u).card = (good 0 b).card + (good b u).card := by
  have he : good 0 u = good 0 b ∪ good b u := by
    unfold good
    rw [← filter_union,Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hb]
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hy
  have h := mem_Ioc.mp (mem_filter.mp hx).1
  have h' := mem_Ioc.mp (mem_filter.mp hy).1
  omega

end A239428.Batch
