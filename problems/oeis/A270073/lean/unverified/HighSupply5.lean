import HighGap5
namespace FourSquareRefinement.High
open Finset Real Window
variable {p q L M N : ℕ}
lemma pool_count (hl : 1000≤L) (hl' : 30≤log L) :
    L^123≤(pool (L^124) (L^126)).card := by
  have hp : 0<L := by omega
  have hu := pool_lower (M:=L^124) (N:=L^126) (by positivity) (Nat.pow_le_pow_right hp (by decide))
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,show (L:ℝ)^126=((L:ℝ)^63)^2 by ring,
    Real.sqrt_sq (by positivity)] at hu
  norm_num at hu
  have ha : (1000:ℝ)≤L := by exact_mod_cast hl
  have hb : (L:ℝ)^63≤(L:ℝ)^123 := pow_le_pow_right₀ (by linarith) (by decide)
  have hd := mul_le_mul_of_nonneg_right hb (show 0≤log L by linarith)
  have he := mul_le_mul_of_nonneg_left (show 1*log L≤126*log L-124*log L-29 by linarith)
    (show 0≤(L:ℝ)^124 by positivity)
  have hf := mul_le_mul_of_nonneg_right ha (show 0≤(L:ℝ)^123*log L by exact mul_nonneg (by positivity) (by linarith))
  suffices (L:ℝ)^123≤(pool (L^124) (L^126)).card by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show 0<log L by linarith)
  linarith only [hu,he,hd,hf,show 0≤(L:ℝ)^123*log L by exact mul_nonneg (by positivity) (by linarith)]

lemma make_supply (hl : 1000≤L) (hl' : 30≤log L) :
    ∃ A : Supply (L^63), L^123≤A.primes.card ∧ ∀ q∈A.primes, L^124<q := by
  classical
  let P := pool (L^124) (L^126)
  have hh (q : ℕ) : ∃ z : Pair, q∈P → zn z=q ∧ bounded (L^63) z := by
    by_cases hq : q∈P
    · obtain ⟨_,hu,hp,hs⟩ := pool_spec.mp hq
      have : Fact q.Prime := ⟨hp⟩
      obtain ⟨a,b,he⟩ := Nat.Prime.sq_add_sq hs
      have hf : a^2+b^2≤(L^63)^2 := by rw [he,← pow_mul];exact hu
      have ha : a≤L^63 := by by_contra! h;have hx := Nat.pow_lt_pow_left h (by decide : 2≠0);omega
      have hb : b≤L^63 := by by_contra! h;have hx := Nat.pow_lt_pow_left h (by decide : 2≠0);omega
      refine ⟨(a,b),fun _ => ⟨?_,?_⟩⟩
      · simp only [zn];exact_mod_cast he
      simp [bounded];exact_mod_cast And.intro ha hb
    exact ⟨(0,0),fun h => (hq h).elim⟩
  choose u hu using hh
  exact ⟨⟨P,u,fun _ h => (pool_spec.mp h).2.2.1,fun q h => (hu q h).1,
    fun q h => (hu q h).2⟩,pool_count hl hl',fun _ h => (pool_spec.mp h).1⟩


end FourSquareRefinement.High
