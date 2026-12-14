import J88
namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def batch (N H J q : ℕ) := (cells N H 0).filter fun j => (j-1)/J=q

def values (f : ℕ → ℕ) (N H J q : ℕ) :=
  (batch N H J q).image (fun j => f j-q*(J*H))

variable {f : ℕ → ℕ}

theorem batch_info (hj : 0 < J) (ht : j ∈ batch N H J q) :
    q*J < j ∧ j ≤ q*J+J := by
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  have hx : 0 < j := (cells_info ht).1
  have h₁ : q*J ≤ j-1 := (Nat.le_div_iff_mul_le hj).mp he.ge
  have h₂ : j-1 < (q+1)*J := (Nat.div_lt_iff_lt_mul hj).mp (by omega)
  rw [Nat.succ_mul] at h₂
  omega

theorem batch_le (hj : 0 < J) : (batch N H J q).card ≤ J := by
  refine (card_le_card (t:=Ioc (q*J) (q*J+J)) ?_).trans (by simp)
  exact fun _ h => mem_Ioc.mpr (batch_info hj h)

theorem location (hf : Select f H N) (hj : 0 < J) (ht : j ∈ batch N H J q) :
    q*(J*H) < f j ∧ f j ≤ q*(J*H)+J*H := by
  have hb := batch_info hj ht
  have h := (hf _ (mem_filter.mp ht).1).2
  have ha := Nat.mul_le_mul_right H (show q*J ≤ j-1 by omega)
  have hc := Nat.mul_le_mul_right H hb.2
  rw [add_mul,mul_assoc] at hc
  rw [mul_assoc] at ha
  omega

theorem values_card (hf : Select f H N) (hj : 0 < J) :
    (values f N H J q).card = (batch N H J q).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have ha := location hf hj hx
  have hb := location hf hj hy
  dsimp at he
  exact hf.inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 (by omega)

theorem selected (hf : Select f H N) (hj : 0 < J) (hn : 0 < N) (hu : 2*(J*H) ≤ N) (q : ℕ) :
    Chosen (values f N H J q) (J*H) (q*(J*H)) := by
  intro y hy
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
  have h := location hf hj hj'
  obtain ⟨ha,_,hb,_⟩ := enter_info hn (hf j (mem_filter.mp hj').1).1
  rw [Nat.add_sub_of_le h.1.le]
  exact ⟨by omega,by omega,hb⟩

end
end A239428.Asymmetric
