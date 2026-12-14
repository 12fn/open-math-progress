import R3x
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

variable {m r : ℕ} {f : ℕ → ℝ} {T : ℝ} {S : Finset ℕ}

def row (H m r : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range H with i%m=r, f i

def Rows (H m : ℕ) (f : ℕ → ℝ) (T : ℝ) : Prop :=
  ∀ r < m, |row H m r f| ≤ T / m

theorem row_class (hp : p ∈ primes N) (hr : r < m) (hm : p.Coprime m)
    (n H : ℕ) (a : ℕ) (ha : a < p) :
    ∃ j < p*m, ∀ f : ℕ → ℝ,
      (∑ i ∈ (range H).filter (fun i => i%m=r) with point n i%p=a, f i) =
      row H (p*m) j f := by
  obtain ⟨s,hs,he⟩ := index_residue (a:=phase n) (prime_odd hp) ha
  let j := Nat.chineseRemainder hm s r
  have hj : j.val < p*m := Nat.chineseRemainder_lt_mul hm s r (by omega) (by omega)
  refine ⟨j.val,hj,?_⟩
  intro f
  unfold row
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,point,he]
  have hv : i%(p*m) = j.val ↔ i ≡ j.val [MOD p*m] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hj]
  have hg : j.val%p = s := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hs] using j.property.1
  have hh : j.val%m = r := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hr] using j.property.2
  rw [hv,← Nat.modEq_and_modEq_iff_modEq_mul hm]
  simp only [Nat.ModEq,hg,hh]
  tauto

theorem row_hit (hp : p ∈ primes N) (hm : p.Coprime m)
    (hr : r < m) (n : ℕ) (h : Rows H (p*m) f T) :
    |row H m r (fun i => I n p (point n i) * f i)| ≤ g p * (T/m) := by
  let A := (range H).filter (fun i => i%m=r)
  have ha (a : ℕ) (ht : a ∈ padded n p) :
      |∑ i ∈ A with point n i%p=a, f i| ≤ T / ↑(p*m:ℕ) := by
    obtain ⟨j,hj,hk⟩ := row_class hp hr hm n H a (mem_range.mp ((pad_spec n hp).2.1 ht))
    unfold A
    rw [hk]
    exact h j hj
  have hi := le_trans (abs_sum_le_sum_abs ..) (sum_le_sum ha)
  rw [sum_fiberwise_eq_sum_filter,sum_const,(pad_spec n hp).2.2,nsmul_eq_mul,
      Nat.cast_ofNat,Nat.cast_mul] at hi
  unfold row
  simp only [I,ite_mul,one_mul,zero_mul,← sum_filter]
  apply hi.trans
  unfold g
  exact le_of_eq (by ring)


theorem row_linear (hp : p ∈ primes N) (hm : p.Coprime m)
    (h : Rows H m f T) (h' : Rows H (p*m) f T) (n : ℕ) (a b : ℝ) :
    Rows H m (fun i => (a+b*I n p (point n i))*f i) ((|a| + |b| * g p)*T) := by
  intro r hr
  have he : row H m r (fun i => (a+b*I n p (point n i))*f i) =
      a*row H m r f + b*row H m r (fun i => I n p (point n i)*f i) := by
    simp only [row,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [he]
  apply le_trans (abs_add_le ..)
  rw [abs_mul,abs_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (h r hr) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (row_hit hp hm hr n h') (abs_nonneg _)))
  exact le_of_eq (by ring)

theorem row_single (hp : p ∈ primes N) (hm : p.Coprime m)
    (h : Rows H m f T) (h' : Rows H (p*m) f T) (n : ℕ) :
    Rows H m (fun i => Y n p (point n i)*f i) (2*odds p*T) := by
  have ha := odds_pos hp
  have hh := row_linear hp hm h h' n (odds p) (-(1+odds p))
  rw [abs_neg,abs_of_pos (by linarith : 0 < 1+odds p),abs_of_pos ha,
    mul_comm (1+odds p),g_mul_odds hp,← two_mul] at hh
  simpa only [Y,neg_mul,sub_eq_add_neg] using hh

theorem row_double (hp : p ∈ primes N) (hm : p.Coprime m)
    (h : Rows H m f T) (h' : Rows H (p*m) f T) (ht : 0 ≤ T) (n : ℕ) :
    Rows H m (fun i => Y n p (point n i)^2*f i) (4*odds p*T) := by
  have ha := odds_pos hp
  have hh := row_linear hp hm h h' n (odds p^2) (1-odds p^2)
  rw [abs_of_nonneg (sq_nonneg _)] at hh
  have he (x : ℕ) : Y n p x^2 = odds p^2 + (1-odds p^2)*I n p x := by
    unfold Y I
    split <;> ring
  have hb : |1-odds p^2| ≤ 2*(1+odds p) := by
    rw [abs_le]
    constructor <;> nlinarith [odds_le hp]
  have hi : odds p^2 + |1-odds p^2| * g p ≤ 4*odds p := by
    have hx := mul_le_mul_of_nonneg_right hb (g_range hp).1.le
    nlinarith [g_mul_odds hp,odds_le hp]
  intro r hr
  simp only [he]
  exact (hh r hr).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi ht)
    (Nat.cast_nonneg m))

end
end SplitSieve

end A262954
