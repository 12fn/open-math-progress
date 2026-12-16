import J86
namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def witnesses (A : Finset ℕ) (Y t : ℕ) := A.filter fun x => t-x ∈ enters Y

def hits (Y d M : ℕ) := (Ioc Y (3*Y)).filter fun t => M ≤ a (d+t)

def Chosen (A : Finset ℕ) (Y d : ℕ) :=
  ∀ x ∈ A, x ≤ Y ∧ 2*Y ≤ d+x ∧ (intervalCount (d+x)).Prime

theorem total (hy : 0 < Y) (hc : Chosen A Y d) :
    A.card*(enters Y).card ≤ ∑ t ∈ Ioc Y (3*Y), (witnesses A Y t).card := by
  have ht : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(A ×ˢ enters Y) ↑(Ioc Y (3*Y)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,he⟩ := mem_product.mp h
    have hu : x ≤ Y := (hc x hx).1
    obtain ⟨hl,hr,_⟩ := enter_info hy he
    change x+y ∈ Ioc Y (3*Y)
    exact mem_Ioc.mpr (by dsimp at hl hr;omega)
  rw [← card_product,card_eq_sum_card_fiberwise ht]
  apply sum_le_sum
  intro t _
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hx,he'⟩ := mem_product.mp h
    change x+y=t at he
    exact mem_filter.mpr ⟨hx,by change t-x ∈ enters Y; rwa [show t-x=y by omega]⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
    have h₁ : x+y=t := (mem_filter.mp h).2
    have h₂ : u+v=t := (mem_filter.mp h').2
    change x=u at he
    exact Prod.ext he (by dsimp;omega)

theorem point (hy : 0 < Y) (hc : Chosen A Y d) (t : ℕ) :
    (witnesses A Y t).card ≤ a (d+t) := by
  apply card_le_card_of_injOn (fun x => t-x)
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hu,hl,hp⟩ := hc x hx
    obtain ⟨h₁,h₂,h₃,_⟩ := enter_info hy hx'
    refine mem_filter.mpr ⟨mem_Icc.mpr (by dsimp;omega),h₃,?_⟩
    dsimp
    rwa [show d+t-(t-x)=d+x by omega]
  · intro x hx y hy' he
    have ha := (enter_info hy (mem_filter.mp hx).2).1
    have hb := (enter_info hy (mem_filter.mp hy').2).1
    dsimp at he
    omega

theorem retained (hy : 0 < Y) (hc : Chosen A Y d) (M : ℕ) :
    A.card*(enters Y).card ≤ (∑ t ∈ hits Y d M, (witnesses A Y t).card) + 2*Y*M := by
  apply (total hy hc).trans
  have he : 2*Y=(Ioc Y (3*Y)).card := by rw [Nat.card_Ioc];omega
  rw [he,← smul_eq_mul (Ioc Y (3*Y)).card,← sum_const,hits,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  split
  · omega
  · have := point hy hc t
    omega

end
end A239428.Asymmetric
