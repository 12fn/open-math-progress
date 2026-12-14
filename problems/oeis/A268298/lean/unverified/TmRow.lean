import TmIsolate
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def tmTerms (M : ℕ) := M.divisorsAntidiagonal.erase (1,M)

structure TmRow (k m : ℕ) where
  M : ℕ
  large : 1<M
  free : ¬3 ∣ M
  he : a (3^k*M)=1
  e : Fin m ≃ ↥(tmTerms M)

def TmRow.x {k m : ℕ} (r : TmRow k m) (j : Fin m) :=
  min (3^(k+1)*(r.e j).val.2) (r.e j).val.1
def TmRow.y {k m : ℕ} (r : TmRow k m) (j : Fin m) :=
  max (3^(k+1)*(r.e j).val.2) (r.e j).val.1
def TmRow.W {k m : ℕ} (r : TmRow k m) (j : Fin m) :=
  G (3^(k+1)*(r.e j).val.2) (r.e j).val.1
def TmRow.Q {k m : ℕ} (r : TmRow k m) := Nat.sqrt (3^(k+1)*r.M)

lemma tm_three (k : ℕ) : 2<3^(k+1) := by
  rw [pow_succ']; have := pow_pos (by decide : 0<3) k; omega

lemma tmG_exact {a b : ℕ} (ha : 1<a) (hb : 1<b) (h : min a b +1 < max a b) :
    |G a b| = ((max a b).choose (min a b-1):ℤ) := by
  rcases le_total a b with h1|h1
  · rw [min_eq_left h1,max_eq_right h1] at h ⊢
    rw [G_swap,G_F ha h,abs_neg,tf_abs_F]
  · rw [min_eq_right h1,max_eq_left h1] at h ⊢
    rw [G_F hb h,tf_abs_F]

lemma tmG_bound_aux {a b : ℕ} (ha : 1<a) (hb : 1<b) (h : b≤a) :
    |G a b| ≤ (a.choose (b-1):ℤ)+1 := by
  rw [G,B,if_neg hb.ne',if_neg ha.ne',sub_zero,add_zero]
  by_cases he : a=b
  · rw [he,sub_self,abs_zero];positivity
  refine (abs_sub _ _).trans ?_
  rw [tf_abs_F,tf_abs_F]
  rcases (by omega : a-1=b ∨ b<a-1) with hx|hx
  · rw [hx,Nat.choose_self];simp
  rw [Nat.choose_eq_zero_of_lt hx];simp

lemma tmG_bound {a b : ℕ} (ha : 1<a) (hb : 1<b) :
    |G a b| ≤ ((max a b).choose (min a b-1):ℤ)+1 := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h,G_swap,abs_neg]
    exact tmG_bound_aux hb ha h
  · rw [min_eq_right h,max_eq_left h]
    exact tmG_bound_aux ha hb h

lemma tm_row_props {k m : ℕ} (r : TmRow k m) (j : Fin m) :
    1<3^(k+1)*(r.e j).val.2 ∧ 1<(r.e j).val.1 ∧ (r.e j).val.1*(r.e j).val.2=r.M := by
  obtain ⟨hne,h⟩ := mem_erase.mp (r.e j).property
  obtain ⟨hf,hg,_,_,he⟩ := tf_div_info h
  have hu := (tm_three k).trans_le (Nat.le_mul_of_pos_right _ hg)
  refine ⟨by omega,?_,he⟩
  by_contra! hh
  have hf' : (r.e j).val.1=1 := by omega
  rw [hf',one_mul] at he
  exact hne (Prod.ext hf' he)

lemma tm_row_factor {k m : ℕ} (r : TmRow k m) (j : Fin m) :
    3^(k+1)*r.M = r.x j*r.y j := by
  rw [TmRow.x,TmRow.y,min_mul_max,mul_assoc,mul_comm (r.e j).val.2,(tm_row_props r j).2.2]

lemma tm_row_q {k m : ℕ} (r : TmRow k m) (j : Fin m) : r.x j ≤ r.Q := by
  rw [TmRow.Q,Nat.le_sqrt,tm_row_factor r j]
  exact Nat.mul_le_mul_left _ (min_le_max)

lemma tm_row_inj {k m : ℕ} (r : TmRow k m) : Function.Injective r.x := by
  intro i j he
  apply r.e.injective
  apply Subtype.ext
  exact min_inj (by positivity : 0<3^(k+1)) (dvd_pow_self _ (by omega)) r.free
    (mem_of_mem_erase (r.e i).property) (mem_of_mem_erase (r.e j).property) he

lemma tm_row_sum {k m : ℕ} (r : TmRow k m) : ∑ j, r.W j=0 := by
  have hM := Nat.zero_lt_of_lt r.large
  let f := fun z : ℕ × ℕ => G (3^(k+1)*z.2) z.1
  change ∑ j, f (r.e j).val = 0
  have hh := residual (k:=k) hM r.free
  rw [r.he,sub_self] at hh
  have he : (1,r.M)∈r.M.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hM.ne'⟩
  have h1 := sum_erase_add r.M.divisorsAntidiagonal f he
  rw [show f (1,r.M)=0 from G_unit ((tm_three k).trans_le (Nat.le_mul_of_pos_right _ hM)),add_zero] at h1
  exact (r.e.sum_comp (fun z => f z.val)).trans (((tmTerms r.M).sum_attach f).trans (h1.trans hh.symm))
