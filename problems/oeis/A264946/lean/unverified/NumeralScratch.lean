import Mathlib
namespace A264946Proof
variable {K : Type*} [Field K] [Algebra ℝ K]
lemma derivation_ofNat (D : Derivation ℝ K K) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : K)=0 := D.map_natCast n
end A264946Proof
