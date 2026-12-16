import J45
namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

def offsets (b L Y : ℕ) := (range L).filter fun x => (b+1+x).Prime ∧ Y < b+1+x

theorem missed {p : ℕ} (hp : p.Prime) (hu : p ≤ Y) :
    (Sift.support (offsets b L Y) p).card+1 ≤ p := by
  let a := (p-(b+1)%p)%p
  have ha : a < p := Nat.mod_lt _ hp.pos
  have he : a ∉ Sift.support (offsets b L Y) p := by
    intro h
    obtain ⟨x,hx,hx'⟩ := mem_image.mp h
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    apply not_prime_of_dvd_of_lt _ hp.two_le (hu.trans_lt h₂) h₁
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hx']
    unfold a
    rw [Nat.add_mod_mod,Nat.add_sub_of_le (Nat.mod_lt _ hp.pos).le,Nat.mod_self]
  have hs : insert a (Sift.support (offsets b L Y) p) ⊆ range p := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact mem_range.mpr ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  simpa [card_insert_of_notMem he] using card_le_card hs

theorem shift_sieve (hy : 8 ≤ Y) (hl : Y^40 ≤ L) (b : ℕ) :
    (offsets b L Y).card * (Triple.base 8 * log Y) ≤ 4*L*(8*(1+10*log 8)) := by
  have h := Translates.general_bound (K:=8) (s:=1) (P:=Sift.primes 8 Y) (by decide)
    hy (by decide) (by decide) Subset.rfl (by norm_num) (by simpa using hl : (Y^1)^40 ≤ L)
    (show offsets b L Y ⊆ range L from filter_subset ..)
    (fun _ hp => missed (Sift.prime_info.mp hp).1 (Sift.prime_info.mp hp).2.2)
  simpa using h

end
end A239428.Coarse
