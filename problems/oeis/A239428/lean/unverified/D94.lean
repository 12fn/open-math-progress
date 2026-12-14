import D93
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

theorem region_bound {b k j : ℕ} {r : ℕ → ℕ} (h : Region b k r)
    (hb : 8*b ≤ n) (hn : n < 2^j) : area r k ≤ F n j := by
  obtain ⟨H,hH,_,D,hl,hd⟩ := h
  have hu : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑D ↑(Icc (n+1-2^j) n) :=
    fun z hz => mem_Icc.mpr ⟨by omega, (hd z hz).2.2.trans hb⟩
  apply hl.trans
  rw [F,card_eq_sum_card_fiberwise hu]
  apply sum_le_sum
  intro t _
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy,_⟩ := hd z hz
    have ht : t-z.1=z.2 := by change z.1+z.2=t at he;omega
    exact mem_ordered.mpr ⟨(mem_filter.mp (hH hx)).2,ht.symm ▸ hy⟩
  · rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ he
    have ha : x+y=t := (mem_filter.mp h₁).2
    have hb : z+w=t := (mem_filter.mp h₂).2
    change x=z at he
    exact Prod.ext he (show y=w by omega)

def table (m j : ℕ) := if j = 0 then 0 else mass m (j*2^(m-3))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem check_table : ∀ i : Fin 25,
    let m := i.val+27
    (∀ j : Fin 7, table m j.val ≤ table m (j.val+1)) ∧
    9*5^(m-1) < area (table m) 7*2^(m-1) := by
  decide +kernel

end

end A239428.Explicit
