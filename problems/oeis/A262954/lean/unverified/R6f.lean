import R6e
open OMA.S_oeis_a262954
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}


abbrev Choice (Z H : ℕ) := Fin Z ⊕ Fin H
abbrev Box (X Y Z H : ℕ) := Fin X × Fin Y × Choice Z H

def term : Choice Z H → ℕ
  | .inl z => quad z.val
  | .inr z => plus z.val

theorem separated (a b : ℕ) : quad a ≠ plus b := by
  rcases Nat.eq_zero_or_pos a with h|h
  · rw [h,quad,plus]
    exact ne_of_lt (by simp)
  exact sq_ne_eight h _

theorem term_inj : Function.Injective (term (Z := Z) (H := H)) := by
  rintro (a|a) (b|b) he
  · exact congrArg Sum.inl (Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) he))
  · exact (separated _ _ he).elim
  · exact (separated _ _ he.symm).elim
  · have ht : (a.val+1)^2 = (b.val+1)^2 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) he
    exact congrArg Sum.inr (Fin.ext (Nat.succ.inj (Nat.pow_left_injective (by decide) ht)))

def position (p : Box X Y Z H) := fourth p.1.val + tri p.2.1.val + term p.2.2
def hits (X Y Z H n : ℕ) := {p ∈ (univ : Finset (Box X Y Z H)) | position p = n}

theorem good (p : Box X Y Z H) (he : position p = n) :
    P n (p.1.val) (p.2.1.val+1) := by
  rcases p with ⟨x,y,(z|z)⟩
  · exact ⟨Nat.succ_pos _,z.val,.inl he⟩
  exact ⟨Nat.succ_pos _,z.val+1,.inr he⟩

theorem fixed (p q : Box X Y Z H) (hp : position p = n) (hq : position q = n)
    (he : (p.1,p.2.1) = (q.1,q.2.1)) : p=q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨u,v,w⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have h := term_inj (Nat.add_left_cancel (hp.trans hq.symm) : term z = term w)
  rw [h]


theorem hits_le (X Y Z H n : ℕ) : (hits X Y Z H n).card ≤ X*Y := by
  have ht : (hits X Y Z H n).card ≤ (univ : Finset (Fin X × Fin Y)).card := by
    refine card_le_card_of_injOn (fun p => (p.1,p.2.1)) (fun p _ => mem_univ _) ?_
    exact fun p hp q hq => fixed p q (mem_filter.mp hp).2 (mem_filter.mp hq).2
  simpa using ht

theorem enough (h : 2 ≤ (hits X Y Z H n).card) : GoalAt n := by
  obtain ⟨p,hp,q,hq,he⟩ := one_lt_card.mp h
  have hp' := (mem_filter.mp hp).2
  have hq' := (mem_filter.mp hq).2
  apply ofTwo (good p hp') (good q hq')
  apply or_iff_not_imp_left.mpr
  intro hh hf
  exact he (fixed p q hp' hq' (Prod.ext (Fin.ext (not_not.mp hh)) (Fin.ext (Nat.succ.inj hf))))

theorem term_sum (w Z H : ℕ) :
    series w quad Z (Nat.log 2 Z+1) + series w plus H (Nat.log 2 H+1) =
    ∑ u : Choice Z H, (2^w)^term u := by
  have hq : Monotone quad := by intro a b hab; unfold quad;gcongr
  have hp : Monotone plus := by intro a b hab; unfold plus;gcongr
  rw [series_eq hq,series_eq hp,Fintype.sum_sum_type]
  exact congrArg₂ (·+·) (Fin.sum_univ_eq_sum_range (fun i => (2^w)^quad i) _).symm
    (Fin.sum_univ_eq_sum_range (fun i => (2^w)^plus i) _).symm

theorem as_sum (w X Y Z H : ℕ) : total w X Y Z H =
    ∑ p : Box X Y Z H, (2^w)^position p := by
  have ht : Monotone tri := by intro a b hab; unfold tri;gcongr
  have hx : Monotone fourth := by intro a b hab; unfold fourth;gcongr
  rw [total,series_eq hx,series_eq ht,term_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => (2^w)^fourth i),
      ← Fin.sum_univ_eq_sum_range (fun i => (2^w)^tri i)]
  rw [sum_mul,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [sum_mul,mul_sum,Fintype.sum_prod_type]
  simp only [position,pow_add,mul_assoc,mul_sum]

end Pack


end A262954
