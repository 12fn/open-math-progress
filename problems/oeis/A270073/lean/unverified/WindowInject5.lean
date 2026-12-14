import WindowNorm5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

structure Supply (U : ℕ) where
  primes : Finset ℕ
  elt : ℕ → Pair
  prime : ∀ q∈primes, Nat.Prime q
  norm : ∀ q∈primes, zn (elt q)=q
  bound : ∀ q∈primes, bounded U (elt q)

variable (A : Supply U)

noncomputable def keep (S : Finset Pair) :=
  (S ×ˢ A.primes).filter fun zq => ¬ (zq.2:ℤ) ∣ zn zq.1

def ratio (i : F) (zq : Pair × ℕ) := pt i zq.1/pt i (A.elt zq.2)

variable [Fact p.Prime] [CharP F p]

lemma elt_ne (hp : p%4=3) (hi : i^2= -1) (hu : 2*U<p) (hq : q∈A.primes) :
    pt i (A.elt q)≠0 := by
  intro he
  have hh := bounded_inj hp hi hu (A.bound q hq) (w:=(0,0)) (by simp [bounded])
    (by simpa [pt] using he)
  have h := A.norm q hq
  rw [hh] at h
  simp [zn] at h
  have := (A.prime q hq).pos
  omega

lemma ratio_inj (hp : p%4=3) (hi : i^2= -1) (hu : 2*U<p) (hk : 2*K<p)
    (hku : 2*(2*K*U)<p) {S : Finset Pair} (hs : S⊆Boxes.box 0 K) :
    Set.InjOn (ratio A i) (keep A S) := by
  rintro ⟨z,q⟩ hz ⟨w,r⟩ hw he
  simp only [mem_coe,keep,mem_filter,mem_product] at hz hw
  have hq := hz.1.2
  have hr := hw.1.2
  have h₁ := box_bound (hs hz.1.1)
  have h₂ := box_bound (hs hw.1.1)
  change pt i z/pt i (A.elt q)=pt i w/pt i (A.elt r) at he
  have hf := (div_eq_div_iff (elt_ne A hp hi hu hq) (elt_ne A hp hi hu hr)).mp he
  rw [← pt_prod hi,← pt_prod hi] at hf
  have hn := congrArg zn (bounded_inj hp hi hku (prod_bound h₁ (A.bound r hr))
    (prod_bound h₂ (A.bound q hq)) hf)
  rw [zn_prod,zn_prod,A.norm q hq,A.norm r hr] at hn
  have hd : (q:ℤ) ∣ zn z*r := by rw [hn];exact dvd_mul_left _ _
  have hh := (Nat.prime_iff_prime_int.mp (A.prime q hq)).dvd_mul.mp hd
  have hqr := (Nat.prime_dvd_prime_iff_eq (A.prime q hq) (A.prime r hr)).mp
    (Int.natCast_dvd_natCast.mp (hh.resolve_left hz.2))
  subst r
  have he' := (div_left_inj' (elt_ne A hp hi hu hq)).mp he
  exact Prod.ext (bounded_inj hp hi hk h₁ h₂ he') rfl

end FourSquareRefinement.Window
