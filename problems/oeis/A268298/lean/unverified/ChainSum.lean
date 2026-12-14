import ChainMass
open Finset OMA.S_oeis_a268298
namespace A268298

lemma chain_sum {L r t b : ℕ} (ho : Odd L)
    (hh : ∀ f g : ℕ, f*g=L → 2^r*min (t*g) f ≤ b ∨ b < min (t*g) f) :
    (∑ z ∈ (L*2^r).divisorsAntidiagonal, above t b z.1 z.2) =
    ∑ z ∈ L.divisorsAntidiagonal.filter (fun z => b < min (t*z.2) z.1),
      chain r z.1 (t*z.2) := by
  rw [sum_prime_factor Nat.prime_two (Nat.coprime_two_right.mpr ho) r (above t b),sum_filter]
  apply sum_congr rfl
  intro z hz
  exact chain_cut (hh z.1 z.2 (Nat.mem_divisorsAntidiagonal.mp hz).1)

lemma signed_sum_lt {α : Type*} [DecidableEq α] (S : Finset α) (F : α → ℤ)
    {B c : ℤ} (hc : |c|=1) (hb : 0 ≤ B) (hs : S.Nonempty)
    (h : ∀ i ∈ S, B < c*F i) : B < |∑ z ∈ S, F z| := by
  obtain ⟨i,hi⟩ := hs
  have hd := single_le_sum (f:=fun z => c*F z) (fun z hz => hb.trans (h z hz).le) hi
  rw [← mul_sum] at hd
  have hh := hd.trans (le_abs_self _)
  rw [abs_mul,hc,one_mul] at hh
  exact (h i hi).trans_le hh
