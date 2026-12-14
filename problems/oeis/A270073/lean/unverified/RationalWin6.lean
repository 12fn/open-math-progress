import RationalInj6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}
variable [Fact p.Prime]


def shifts (p V : ℕ) : Finset (ZMod p) := (Icc 1 V).image Nat.cast

lemma shifts_inj (hv : V<p) : Set.InjOn (Nat.cast : ℕ → ZMod p) (Icc 1 V : Finset ℕ) := by
  intro i hi j hj h
  exact cast_inj ((mem_Icc.mp hi).2.trans_lt hv) ((mem_Icc.mp hj).2.trans_lt hv) h

lemma shifts_card (hv : V<p) : (shifts p V).card=V := by
  rw [shifts,card_image_of_injOn (shifts_inj hv)]
  simp

noncomputable def line (p : ℕ) [Fact p.Prime] (b : Bool) (V : ℕ) (z : ℕ × ℕ) :=
  total (fun j => probe p b (z.1+4*z.2*j)) V

lemma line_bound (b : Bool) (V : ℕ) (z : ℕ × ℕ) : |line p b V z|≤V :=
  bounded (fun _ => bounded_probe _ _) _

lemma line_win (hp : 4<p) (hv : V<p) (hq : 0<q) (hl : q<p) (b : Bool) (i : ℕ) :
    |line p b V (i,q)| ≤ |win (shifts p V) (ratio p (i,q))| := by
  have he : line p b V (i,q) =
      (phase4 b i*χ (4*(q:ZMod p))) * win (shifts p V) (ratio p (i,q)) := by
    rw [line,total,win,shifts,sum_image (shifts_inj hv),mul_sum]
    apply sum_congr rfl
    intro j hj
    have ht : ((i+4*q*j:ℕ):ZMod p)=4*q*(ratio p (i,q)+j) := by
      push_cast
      simp only [ratio,mul_add,mul_div_cancel₀ _ (denom hp hq hl)]
    change phase4 b (i+4*q*j)*χ ((i+4*q*j:ℕ):ZMod p)=_
    rw [phase_plus,ht,Moment.chi_mul,mul_assoc]
  rw [he,abs_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (mul_le_one₀ (phase_abs _ _) (abs_nonneg _) (Moment.abs_le _))

end FourSquareRefinement.RationalSum
