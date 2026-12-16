import D40
namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

theorem slots (g : Gate A N Y v) (hp : p.Prime) (hl : 2 < p) (hu : p ≤ Y)
    (hv : v < p) (hd : v < d)
    (h₁ : ¬p ∣ 2*d) (h₂ : ¬p ∣ 2*d+v) (h₃ : ¬p ∣ 2*d-v) :
    (support (rows A d) p).card+4 ≤ p := by
  let z := Residues.back p 0 ((2*d)%p)
  let w := Residues.back p v ((2*d)%p)
  have hz : z < p := Nat.mod_lt _ hp.pos
  have hw : w < p := Nat.mod_lt _ hp.pos
  have he : (2*d+z)%p=0 := by
    rw [← Nat.mod_add_mod]
    exact Residues.back_add hp.pos (Nat.mod_lt _ hp.pos)
  have hf : (2*d+w)%p=v := by
    rw [← Nat.mod_add_mod]
    exact Residues.back_add hv (Nat.mod_lt _ hp.pos)
  have h₀ := g.hv
  have hza : z ≠ 0 := by
    intro h
    rw [h,add_zero] at he
    exact h₁ (Nat.dvd_iff_mod_eq_zero.mpr he)
  have hzb : z ≠ v := fun h => h₂ (Nat.dvd_iff_mod_eq_zero.mpr (by rwa [← h]))
  have hwa : w ≠ 0 := by
    intro h
    rw [h,add_zero] at hf
    have hh : 2*d-v+v ≡ 0+v [MOD p] := by
      rw [Nat.sub_add_cancel (by omega),zero_add]
      exact hf.trans (Nat.mod_eq_of_lt hv).symm
    apply h₃
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' v hh
  have hwb : w ≠ v := by
    intro h
    rw [h] at hf
    have hh : 2*d+v ≡ 0+v [MOD p] := by
      rw [zero_add]
      exact hf.trans (Nat.mod_eq_of_lt hv).symm
    apply h₁
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' v hh
  have hzw : z ≠ w := by intro h;rw [h,hf] at he;omega
  let B : Finset ℕ := {z,w,v,0}
  have hb : (B : Finset ℕ).card=4 := by
    simp [B,hza,hzb,hwa,hwb,hzw,h₀.ne']
  let F := (rows A d).image (line p v)
  have hdis : Disjoint F B := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have h := avoid g hp hl hu hx
    have h' := avoid g hp hl hu hx'
    have hs : line p v (x+d) = (2*d + line p v x)%p := by
      rw [line,line,Nat.add_mod_mod,show 2*(x+d)+(v-1)=2*d+(2*x+(v-1)) by ring]
    simp only [B,mem_insert,mem_singleton] at hy'
    rcases hy' with ha|ha|ha|ha
    · exact h'.1 (by rw [hs,ha,he])
    · exact h'.2 (by rw [hs,ha,hf])
    · exact h.2 ha
    · exact h.1 ha
  have sub : F ∪ B ⊆ range p := by
    intro t ht
    apply mem_range.mpr
    rcases mem_union.mp ht with hh|hh
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hh
      exact Nat.mod_lt _ hp.pos
    simp only [B,mem_insert,mem_singleton] at hh
    omega
  have hcard := card_le_card sub
  rw [card_union_of_disjoint hdis,hb,card_range] at hcard
  exact (Nat.add_le_add_right (line_count _ _ hp hl) _).trans hcard

end A239428.Moment
