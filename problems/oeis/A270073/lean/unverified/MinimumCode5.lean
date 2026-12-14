import MinimumIff5
namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

def ratio (n : ℕ) (f : Spin) := ((value f).toNat/n).sqrt

def valid (n : ℕ) (f : Spin) : Bool :=
  let R := ratio n f
  decide (pivot f≠0 ∧ (n:ℤ)*|pivot f|<f.c^2 ∧ R≠0 ∧
    (R:ℤ) ∣ 2*pivot f ∧ value f=(R:ℤ)^2*n ∧
    ∀ q ∈ R.primeFactors, (q:ℤ) ∣ A f → (q:ℤ) ∣ C f → q%4≠1)

lemma ratio_eq (hn : 0<n) (he : value f=r^2*n) : ratio n f=r.natAbs := by
  have ht : (value f).toNat=r.natAbs^2*n := by
    rw [he,← sq_abs,← Int.natCast_natAbs,← Nat.cast_pow,← Nat.cast_mul,Int.toNat_natCast]
  rw [ratio,ht,Nat.mul_div_cancel _ hn,sq,Nat.sqrt_eq]

lemma valid_iff (hn : 0<n) : valid n f=true ↔ test n f := by
  unfold valid
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hm,hw,hr,hd,he,h⟩
    refine ⟨hm,hw,ratio n f,hd,?_,he⟩
    rw [Int.natAbs_natCast]
    exact fun q hp hq => h q (Nat.mem_primeFactors.mpr ⟨hp,hq,hr⟩)
  rintro ⟨hm,hw,r,hd,h,he⟩
  rw [ratio_eq hn he,Int.natCast_natAbs,abs_dvd,sq_abs]
  have hr : r≠0 := by
    intro hr
    rw [hr,zero_dvd_iff] at hd
    exact hm ((mul_eq_zero.mp hd).resolve_left (by decide))
  refine ⟨hm,hw,Int.natAbs_ne_zero.mpr hr,hd,he,?_⟩
  exact fun q hq => h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

theorem criterion (hs : Squarefree n) (hn : 1<n) :
    Good n ↔ ∃ f, valid n f=true := by
  rw [iff_test hs hn]
  exact exists_congr (fun f => (valid_iff (by omega : 0<n)).symm)

end FourSquareRefinement.Minimum
