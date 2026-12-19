import Group
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic

noncomputable section
namespace GCA
variable {G : Type} [Group G] [Finite G] {p : ℕ}

-- Commuting factorization into a p-element and an element of order prime to p.
def IsPart (p : ℕ) (x a : G) : Prop :=
  ∃ (b : G) (k m : ℕ), x = a*b ∧ Commute a b ∧ a^(p^k) = 1 ∧ Nat.Coprime p m ∧ b^m = 1

-- One CRT exponent works for all elements of this finite group.
theorem uniform (hp : Nat.Prime p) :
    ∃ e n : ℕ, ∀ x : G, (x^e)^(p^n) = 1 ∧ IsPart p x (x^e) ∧
      ∀ a, IsPart p x a → a = x^e := by
  obtain ⟨n,m,hn,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α:=G)).ne' p hp.ne_one
  have co := hp.coprime_iff_not_dvd.mpr hn
  obtain ⟨e,he,hm⟩ := Nat.chineseRemainder (co.pow_left n) 1 0
  refine ⟨e,n,fun x => ?_⟩
  have hx : (x^e)^(p^n) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have w : (x^(p^n))^m = 1 := by rw [← pow_mul, ← eq]; exact pow_card_eq_one'
    rw [pow_eq_pow_of_modEq hm w, pow_zero]
  refine ⟨hx, ⟨(x^e)⁻¹*x,n,m,by group, ?_,hx,co,?_⟩, ?_⟩
  · exact (Commute.refl _).inv_right.mul_right ((Commute.refl _).pow_left _)
  · have w : (x^m)^(p^n) = 1 := by rw [← pow_mul, mul_comm, ← eq]; exact pow_card_eq_one'
    have y : (x^e)^m = x^m := by
      rw [← pow_mul, mul_comm, pow_mul, pow_eq_pow_of_modEq he w, pow_one]
    rw [(((Commute.refl x).pow_left e).inv_left).mul_pow, inv_pow, y, inv_mul_cancel]
  · rintro a ⟨b,k,l,rfl,c,ha,cl,hb⟩
    have da : orderOf a ∣ p^n := by
      apply ((co.pow_left k).of_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr ha)).dvd_of_dvd_mul_right
      rw [← eq]
      exact orderOf_dvd_natCard _
    have db : orderOf b ∣ m := by
      apply (((cl.pow_left n).symm).of_dvd_left
        (orderOf_dvd_iff_pow_eq_one.mpr hb)).dvd_of_dvd_mul_left
      rw [← eq]
      exact orderOf_dvd_natCard _
    rw [c.mul_pow, pow_eq_pow_of_modEq (he.of_dvd da) (pow_orderOf_eq_one a),
      pow_eq_pow_of_modEq (hm.of_dvd db) (pow_orderOf_eq_one b), pow_one, pow_zero, mul_one]

def part (hp : Nat.Prime p) (x : G) := x ^ (uniform (G:=G) hp).choose
lemma part_spec (hp : Nat.Prime p) (x : G) :
    IsPart p x (part hp x) ∧ ∀ a, IsPart p x a → a = part hp x :=
  ((uniform (G:=G) hp).choose_spec.choose_spec x).2
lemma part_one (hp : Nat.Prime p) : part hp (1:G) = 1 := one_pow _

end GCA
