import J79
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

variable {f : ℕ → ℕ}

theorem separate {a b : ℕ} (ha : a < H) (hb : b < H) (he : j*H+a=t*H+b) :
    j=t ∧ a=b := by
  have hx : j=t := by
    rcases lt_trichotomy j t with h|h|h
    · have := Nat.mul_le_mul_right H h
      rw [Nat.succ_mul] at this
      omega
    · exact h
    have := Nat.mul_le_mul_right H h
    rw [Nat.succ_mul] at this
    omega
  subst t
  omega

theorem Select.bound (hf : Select f H N) (hp : 0 < H) (hy : H ≤ Y) (t : ℕ) :
    (bin f N H Y t).card*H ≤ 3*Y := by
  conv => lhs; rhs; rw [← card_range H]
  rw [← card_product]
  apply le_trans (b:=(Icc (t-Y) (t+2*H-1)).card)
  · apply card_le_card_of_injOn (fun p => p.1.1*H+p.2)
    · rintro ⟨⟨j,y⟩,i⟩ h
      obtain ⟨h,hi⟩ := mem_product.mp h
      have ht := mem_range.mp hi
      obtain ⟨h,he⟩ := mem_filter.mp h
      obtain ⟨hj,hy⟩ := mem_product.mp h
      have ha := (hf _ hj).2
      have hb := (mem_Ioc.mp (mem_filter.mp hy).1).2
      have hc : 0 < j := (cells_info hj).1
      have hd : j*H = (j-1)*H+H := by
        rw [← Nat.succ_mul (j-1),show (j-1).succ=j by omega]
      apply mem_Icc.mpr
      dsimp only at he ha hb ht ⊢
      omega
    · rintro ⟨⟨j,y⟩,i⟩ hj ⟨⟨j',y'⟩,i'⟩ hj' he
      obtain ⟨hj,hi⟩ := mem_product.mp hj
      obtain ⟨hj',hi'⟩ := mem_product.mp hj'
      have ha := (mem_filter.mp hj).2
      have hb := (mem_filter.mp hj').2
      simp only at he ha hb
      obtain ⟨h₁,h₂⟩ := separate (mem_range.mp hi) (mem_range.mp hi') he
      change j=j' at h₁
      subst j'
      exact Prod.ext (Prod.ext rfl (by dsimp;omega)) h₂
  · rw [Nat.card_Icc]
    omega

theorem Select.total (hf : Select f H N) (hn : 0 < N) (hx : N ≤ X)
    (hx' : X ≤ N+Y/4) (hy : Y ≤ N) :
    (cells N H 0).card*(good (Y/4) Y).card =
      ∑ t ∈ Ioc X (3*X), (bin f N H Y t).card := by
  have hm : Set.MapsTo (fun p : ℕ × ℕ => f p.1+p.2) ↑(cells N H 0 ×ˢ good (Y/4) Y)
      ↑(Ioc X (3*X)) := by
    rintro ⟨j,y⟩ h
    obtain ⟨hj,hy⟩ := mem_product.mp h
    obtain ⟨h₁,h₂,_,_⟩ := enter_info hn (hf _ hj).1
    have hh := mem_Ioc.mp (mem_filter.mp hy).1
    apply mem_Ioc.mpr
    dsimp only at h₁ h₂ hh ⊢
    omega
  rw [← card_product,card_eq_sum_card_fiberwise hm]
  rfl

end
end A239428.Partial
