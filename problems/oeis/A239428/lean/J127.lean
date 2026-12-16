import J126
namespace A239428.Local
open OMA.S_oeis_a239428 Finset Frequency Filter
open Triple (order)
open A239428.Basis (defect)
open Sift hiding cost
open Cyclic (Pack)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def offsets (n x H : ℕ) :=
  (Icc 0 H).filter fun i => (intervalCount (n-(x+i))).Prime

def weight (n x H : ℕ) := (offsets n x H).card

theorem zero_iff : weight n x H = 0 ↔ gap n x H := by
  simp [weight,offsets,Finset.card_eq_zero,Finset.ext_iff,gap]

theorem reflected_mass (hn : 0 < N) (hx : 4*N+2*H ≤ n) :
    ∑ x ∈ long N H, weight n x H ≤ a n := by
  let P := (long N H).sigma fun x => offsets n x H
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => z.1+z.2
  have hu : Set.MapsTo f ↑P ↑(reps n) := by
    rintro ⟨x,i⟩ hz
    obtain ⟨he,hi⟩ := mem_sigma.mp hz
    change x ∈ long N H at he
    obtain ⟨hb,hg⟩ := mem_filter.mp hi
    have ht : i ≤ H := (mem_Icc.mp hb).2
    obtain ⟨hl,hr,hp,_⟩ := enter_info hn (mem_sdiff.mp he).1
    change x+i ∈ reps n
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [stays hn he i ht],hg⟩
  have hi : Set.InjOn f ↑P := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨ha,hb⟩ := mem_sigma.mp hx
    obtain ⟨hc,hd⟩ := mem_sigma.mp hy
    change x ∈ long N H at ha
    change y ∈ long N H at hc
    have ht : i ≤ H := (mem_Icc.mp (mem_filter.mp hb).1).2
    have hs : j ≤ H := (mem_Icc.mp (mem_filter.mp hd).1).2
    change x+i=y+j at he
    rcases lt_trichotomy x y with h|h|h
    · have := apart hn ha hc h
      omega
    · subst y; rw [show i=j by omega]
    · have := apart hn hc ha h
      omega
  have h := card_le_card_of_injOn f hu hi
  rw [show P = (long N H).sigma (fun x => offsets n x H) by rfl,card_sigma] at h
  exact h

end
end A239428.Local
