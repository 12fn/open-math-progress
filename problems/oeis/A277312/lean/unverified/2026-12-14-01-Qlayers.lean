import Qmiddle
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma layers_mul {x y : ℕ} (hs : Squarefree (x*y)) :
    layers (x*y) = layers x * layers y * Nat.gcd (carmichael x) (carmichael y) := by
  have hc := Nat.coprime_of_squarefree_mul hs
  apply Nat.eq_of_mul_eq_mul_right (lam_pos (Nat.pos_of_ne_zero hs.ne_zero))
  rw [layer_identity,Nat.totient_mul hc,carmichael_mul hc,mul_assoc (layers x*layers y),
    Nat.gcd_mul_lcm,← layer_identity,← layer_identity y]
  ring

lemma layer_prime {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : layers q = 1 := by
  have h1 := hq.one_lt
  rw [layers,Nat.totient_prime hq,lam_prime hq h2,Nat.div_self (by omega)]

lemma layer_index {p u g v : ℕ} (hg : g.Prime) (hv : v.Prime)
    (hs : Squarefree (u*(g*v))) (ho : Odd (u*(g*v)))
    (hu : u < p) (he : u*(g*v) - carmichael (u*(g*v)) = p) :
    ∃ w ∈ ((p-u)*carmichael u).divisors, layers (u*(g*v)) = layers u * w := by
  have h0 := Nat.pos_of_ne_zero hs.ne_zero
  have hu0 := Nat.pos_of_dvd_of_pos (dvd_mul_right u (g*v)) h0
  have hl := lam_pos hu0
  have h' := hs.squarefree_of_dvd (dvd_mul_left (g*v) u)
  have h2g : g ≠ 2 := by
    intro h
    have h2 : 2 ∣ u*(g*v) := h ▸ (dvd_mul_right g v).trans (dvd_mul_left ..)
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2)
  have h2v : v ≠ 2 := by
    intro h
    have h2 : 2 ∣ u*(g*v) := h ▸ (dvd_mul_left v g).trans (dvd_mul_left ..)
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2)
  let a := Nat.gcd (carmichael g) (carmichael v)
  let b := Nat.gcd (carmichael u) (carmichael (g*v))
  have ha : a ∣ carmichael (u*(g*v)) :=
    (Nat.gcd_dvd_left ..).trans (carmichael_dvd ((dvd_mul_right g v).trans (dvd_mul_left ..)))
  have h₁ : 1 ≡ g [MOD a] :=
    (Nat.modEq_iff_dvd' hg.one_lt.le).mpr ((lam_prime hg h2g) ▸
      (show a ∣ carmichael g from Nat.gcd_dvd_left ..))
  have h₂ : 1 ≡ v [MOD a] :=
    (Nat.modEq_iff_dvd' hv.one_lt.le).mpr ((lam_prime hv h2v) ▸
      (show a ∣ carmichael v from Nat.gcd_dvd_right ..))
  have h₃ : u ≡ u*(g*v) [MOD a] := by simpa using (h₁.mul h₂).mul_left u
  have h₄ : p ≡ u*(g*v) [MOD a] :=
    (Nat.modEq_iff_dvd' (show p ≤ u*(g*v) by omega)).mpr (by
      rwa [show u*(g*v) - p = carmichael (u*(g*v)) by omega])
  have hd := (Nat.modEq_iff_dvd' hu.le).mp (h₃.trans h₄.symm)
  refine ⟨a*b,Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hd (Nat.gcd_dvd_left ..),
    by have := Nat.sub_pos_of_lt hu; positivity⟩,?_⟩
  rw [layers_mul hs,layers_mul h',layer_prime hg h2g,layer_prime hv h2v,one_mul,one_mul,mul_assoc]
#print axioms layer_index
end OMA.A277312
