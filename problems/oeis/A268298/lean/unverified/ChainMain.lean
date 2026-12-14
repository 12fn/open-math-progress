import ChainSum
open Finset OMA.S_oeis_a268298
namespace A268298

theorem chain_exclude {k L r b : ℕ} {c : ℤ} (ho : Odd L) (h3 : ¬3 ∣ L*2^r)
    (hb : 9*b^2 ≤ 3^(k+1)*(L*2^r)) (hc : |c|=1)
    (hn : ∃ f g : ℕ, f*g=L ∧ b < min (3^(k+1)*g) f)
    (hh : ∀ f g : ℕ, f*g=L → 2^r*min (3^(k+1)*g) f ≤ b ∨
      b < min (3^(k+1)*g) f ∧ tailMass (3^(k+1)*(L*2^r)) b < c*chain r f (3^(k+1)*g)) :
    a (3^k*(L*2^r)) ≠ 1 := by
  intro he
  let t := 3^(k+1)
  let S := L.divisorsAntidiagonal.filter fun z => b < min (t*z.2) z.1
  let B := tailMass (t*(L*2^r)) b
  have h0 : 0 ≤ B := Int.natCast_nonneg _
  have hs (z : ℕ × ℕ) (hz : z ∈ S) : B < c*chain r z.1 (t*z.2) := by
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    have hv := Nat.le_mul_of_pos_left (min (t*z.2) z.1) (by positivity : 0 < 2^r)
    exact ((hh _ _ (Nat.mem_divisorsAntidiagonal.mp hz).1).resolve_left
      (not_le_of_gt (lt_of_lt_of_le hz' hv))).2
  have ha := above_bound h3 hb he
  have hsum := chain_sum (r:=r) (t:=3^(k+1)) (b:=b) ho (fun f g h => (hh f g h).imp_right And.left)
  rw [hsum] at ha
  obtain ⟨f,g,hfg,hb'⟩ := hn
  have hz : (f,g) ∈ S := mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hfg,ho.pos.ne'⟩,hb'⟩
  exact (signed_sum_lt S (fun z => chain r z.1 (t*z.2)) hc h0 ⟨_,hz⟩ hs).not_ge ha
#print axioms chain_exclude
