import J78
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def goodTotals (X M : ℕ) := (Ioc X (3*X)).filter fun n => M ≤ a n

def Select (f : ℕ → ℕ) (H N : ℕ) :=
  ∀ j ∈ cells N H 0, f j ∈ enters N ∧ (j-1)*H < f j ∧ f j ≤ j*H

theorem selection (H N : ℕ) : ∃ f, Select f H N := by
  have he (j) (hj : j ∈ cells N H 0) :
      ∃ x, x ∈ enters N ∧ (j-1)*H < x ∧ x ≤ j*H := by
    obtain ⟨x,hx,h⟩ := (mem_filter.mp hj).2.2
    exact ⟨x,(Finset.mem_sdiff.mp hx).1,h⟩
  choose! f hf using he
  exact ⟨f,hf⟩

variable {f : ℕ → ℕ}

theorem Select.strict (hf : Select f H N) (hi : j ∈ cells N H 0)
    (ht : t ∈ cells N H 0) (h : j < t) : f j < f t :=
  ((hf _ hi).2.2.trans (Nat.mul_le_mul_right H (show j ≤ t-1 by omega))).trans_lt
    (hf _ ht).2.1

theorem Select.inj (hf : Select f H N) (hi : j ∈ cells N H 0)
    (ht : t ∈ cells N H 0) (h : f j=f t) : j=t := by
  rcases lt_trichotomy j t with h₁|h₁|h₁
  · exact ((hf.strict hi ht h₁).ne h).elim
  · exact h₁
  exact ((hf.strict ht hi h₁).ne h.symm).elim

def bin (f : ℕ → ℕ) (N H Y t : ℕ) :=
  (cells N H 0 ×ˢ good (Y/4) Y).filter fun z => f z.1 + z.2 = t

theorem Select.one (hf : Select f H N) (hn : 0 < N) (hu : Y ≤ N) (t : ℕ) :
    (bin f N H Y t).card ≤ a t := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨j,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hj,hy⟩ := mem_product.mp h
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
    obtain ⟨ha,_,hb,_⟩ := enter_info hn (hf _ hj).1
    change f j+y=t at he
    dsimp only at ha hb h₁ h₂
    refine mem_filter.mpr ⟨mem_Icc.mpr (by dsimp;omega),hg,?_⟩
    change (intervalCount (t-y)).Prime
    rwa [show t-y=f j by omega]
  · rintro ⟨j,y⟩ h ⟨i,z⟩ h' he
    obtain ⟨h,ha⟩ := mem_filter.mp h
    obtain ⟨h',hb⟩ := mem_filter.mp h'
    simp only at he ha hb
    exact Prod.ext (hf.inj (mem_product.mp h).1 (mem_product.mp h').1 (show f j=f i by omega)) he

end
end A239428.Partial
