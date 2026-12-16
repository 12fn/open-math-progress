import SupplyGap5
namespace FourSquareRefinement.Window
open Finset Real Weight Chebyshev
open scoped ArithmeticFunction
variable {M N q L : ℕ}

lemma make_supply (hl : 1000≤L) (hl' : 100≤log L) :
    ∃ A : Supply (L^14), L^23≤A.primes.card ∧ ∀ q∈A.primes, L^24<q := by
  classical
  let P := pool (L^24) (L^28)
  have hh (q : ℕ) : ∃ z : Pair, q∈P → zn z=q ∧ bounded (L^14) z := by
    by_cases hq : q∈P
    · obtain ⟨_,hu,hp,hs⟩ := pool_spec.mp hq
      have : Fact q.Prime := ⟨hp⟩
      obtain ⟨a,b,he⟩ := Nat.Prime.sq_add_sq hs
      have hf : a^2+b^2≤(L^14)^2 := by rw [he,← pow_mul];exact hu
      have ha : a≤L^14 := by by_contra! h;have hx := Nat.pow_lt_pow_left h (by decide : 2≠0);omega
      have hb : b≤L^14 := by by_contra! h;have hx := Nat.pow_lt_pow_left h (by decide : 2≠0);omega
      refine ⟨(a,b),fun _ => ⟨?_,?_⟩⟩
      · simp only [zn];exact_mod_cast he
      simp [bounded];exact_mod_cast And.intro ha hb
    exact ⟨(0,0),fun h => (hq h).elim⟩
  choose u hu using hh
  exact ⟨⟨P,u,fun _ h => (pool_spec.mp h).2.2.1,fun q h => (hu q h).1,
    fun q h => (hu q h).2⟩,pool_count hl hl',fun _ h => (pool_spec.mp h).1⟩

noncomputable def inner (K U V : ℕ) :=
  Boxes.box (2*U*V) ((K:ℤ)-2*U*V)

lemma inner_mem {K U V : ℕ} {z : Pair} (hz : z∈inner K U V) (d : Pair) (hd : bounded (2*U*V) d) :
    z+d∈Boxes.box 0 K := by
  simp only [inner,Boxes.box,mem_product,mem_Ioc,Prod.fst_add,Prod.snd_add] at hz ⊢
  simp only [bounded,abs_le,Nat.cast_mul,Nat.cast_ofNat] at hd
  omega

lemma inner_sub (K U V : ℕ) : inner K U V⊆Boxes.box 0 K := by
  intro z hz
  simpa using inner_mem hz 0 (by simp [bounded];positivity)

lemma inner_size {K U V : ℕ} (hk : 80000*(U*V)≤K) :
    9999*K^2≤10000*(inner K U V).card := by
  have he : (inner K U V).card=(K-4*(U*V))^2 := by
    rw [inner,Boxes.box,card_product,Int.card_Ioc,← sq]
    congr 1
    rw [show (K:ℤ)-2*U*V-2*U*V=K-4*(U*V) by ring]
    rw [← Nat.cast_mul (α:=ℤ) U V]
    omega
  rw [he]
  have hh : 19999*K≤20000*(K-4*(U*V)) := by omega
  nlinarith [Nat.pow_le_pow_left hh 2]

end FourSquareRefinement.Window
