import J105
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

variable {f : ℕ → ℕ}

def covered (f : ℕ → ℕ) (N H R t : ℕ) :=
  (cells N H 0).filter fun j => f j ≤ t ∧ t < f j+R

def scores (f : ℕ → ℕ) (N H R X M : ℕ) :=
  (Ioc 0 (3*X)).filter fun t => M ≤ (covered f N H R t).card

theorem count_windows (hf : Select f H N) (hn : 0 < N) (hx : N ≤ X) (hr : R ≤ X) :
    (cells N H 0).card*R ≤ ∑ t ∈ Ioc 0 (3*X), (covered f N H R t).card := by
  have hm : Set.MapsTo (fun p : ℕ × ℕ => f p.1 + p.2) ↑(cells N H 0 ×ˢ range R)
      ↑(Ioc 0 (3*X)) := by
    rintro ⟨j,i⟩ h
    obtain ⟨hj,hi⟩ := mem_product.mp h
    obtain ⟨ha,hb,_⟩ := enter_info hn (hf _ hj).1
    have hc := mem_range.mp hi
    apply mem_Ioc.mpr
    dsimp only at ha hb hc ⊢
    omega
  conv => lhs;rhs;rw [← card_range R]
  rw [← card_product,card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro t _
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨j,i⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hj,hi⟩ := mem_product.mp h
    have ht := mem_range.mp hi
    exact mem_filter.mpr ⟨hj,by dsimp only at he ht ⊢;omega⟩
  · rintro ⟨j,i⟩ h ⟨a,b⟩ h' he
    have ha : f j+i=t := (mem_filter.mp h).2
    have hb : f a+b=t := (mem_filter.mp h').2
    change j=a at he
    subst a
    exact Prod.ext rfl (by dsimp;omega)

theorem covered_cap (hf : Select f H N) (hr : H ≤ R) (t : ℕ) :
    (covered f N H R t).card*H ≤ 3*R := by
  conv => lhs;rhs;rw [← card_range H]
  rw [← card_product]
  apply le_trans (b:=(Ioc (t-R) (t+2*H)).card)
  · apply card_le_card_of_injOn (fun p => p.1*H+p.2)
    · rintro ⟨j,i⟩ hp
      obtain ⟨hj,hi⟩ := mem_product.mp hp
      obtain ⟨hj,hj',ht⟩ := mem_filter.mp hj
      have he := (hf _ hj).2
      have hu : 0 < j := (cells_info hj).1
      have hh : j*H=(j-1)*H+H := by rw [← Nat.succ_mul (j-1),show (j-1).succ=j by omega]
      have hc := mem_range.mp hi
      apply mem_Ioc.mpr
      dsimp only at he hj' ht hc ⊢
      omega
    · rintro ⟨j,i⟩ h₁ ⟨a,b⟩ h₂ he
      obtain ⟨ha,hb⟩ := separate (mem_range.mp (mem_product.mp h₁).2)
        (mem_range.mp (mem_product.mp h₂).2) he
      exact Prod.ext ha hb
  rw [Nat.card_Ioc]
  omega

end
end A239428.Thin
