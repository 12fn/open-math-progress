import FiveSufficient
namespace FourSquareRefinement.Seven

lemma pellPrimitive {n : ℕ} {x y : ℤ} (hs : Squarefree n) (hn : (n:ℤ)=2*x^2-y^2)
    {q : ℕ} (hq : q.Prime) (hx : (q:ℤ) ∣ x) (hy : (q:ℤ) ∣ y) : False := by
  apply hq.not_isUnit
  apply hs
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul,← sq,hn]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx 2) _) (pow_dvd_pow_of_dvd hy 2)

lemma secondSquare {n : ℕ} {x y u v : ℤ} (hs : Squarefree n) (hx : 0<x)
    (hn : (n:ℤ)=2*x^2-y^2) (hj : (n:ℤ)=2*u^2+7*v^2) :
    IsSquare ((x+u:ℤ):ZMod 7) := by
  have hm : 0 ≤ x+u := by
    by_contra! h
    nlinarith [sq_nonneg y,sq_nonneg v]
  apply normSquare (x+u) (2*(x-u)) y v hm (by linarith)
  intro q hq hns hp ht hy _
  have hd : ¬(q:ℤ) ∣ 2 := by
    intro hd
    have hc : q ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hc with h|h
    · exact hq.ne_one h
    · exact (inert hq hns).1 h
  have hprime := Nat.prime_iff_prime_int.mp hq
  have h' := (hprime.dvd_or_dvd ht).resolve_left hd
  have h₂ : (q:ℤ) ∣ 2*x := by rw [show 2*x=x+u+(x-u) by ring]; exact dvd_add hp h'
  exact pellPrimitive hs hn hq ((hprime.dvd_or_dvd h₂).resolve_left hd) hy

end FourSquareRefinement.Seven
