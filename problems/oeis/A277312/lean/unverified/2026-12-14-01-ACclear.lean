import ACcover
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma clearOf_not_dvd {X n r : ℕ} {S : Finset ℕ} (hn : n ∈ clearOf X S)
    (hr : r ∈ S) : ¬ r ∣ n := fun h =>
  (Finset.mem_sdiff.mp hn).2 (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨(Finset.mem_sdiff.mp hn).1,h⟩⟩)

lemma clearOf_upper {X : ℕ} {S : Finset ℕ} (hx : 0 < X)
    (hs : S ⊆ Nat.primesLE X) :
    mass (clearOf X S) * mass S ≤ 1+2*Real.log X := by
  let T (r : ℕ) := (clearOf X S).image (r*·)
  have hd : (S : Set ℕ).PairwiseDisjoint T := by
    intro r hr s hS he
    rw [Function.onFun,disjoint_left]
    intro x hxr hxs
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hxr
    obtain ⟨m,hm,heq⟩ := mem_image.mp hxs
    have hp := (Nat.mem_primesLE.mp (hs hr)).2
    have hq := (Nat.mem_primesLE.mp (hs hS)).2
    have hdiv : r ∣ s*m := by rw [heq]; exact dvd_mul_right ..
    exact he ((Nat.prime_dvd_prime_iff_eq hp hq).mp
      ((hp.dvd_mul.mp hdiv).resolve_right (clearOf_not_dvd hm hr)))
  have hsub : S.biUnion T ⊆ Icc 1 (X^2) := by
    intro x hx'
    obtain ⟨r,hr,him⟩ := mem_biUnion.mp hx'
    obtain ⟨n,hn,rfl⟩ := mem_image.mp him
    obtain ⟨hrx,hpr⟩ := Nat.mem_primesLE.mp (hs hr)
    obtain ⟨hn0,hnX⟩ := mem_Icc.mp (Finset.mem_sdiff.mp hn).1
    exact mem_Icc.mpr ⟨Nat.mul_pos hpr.pos hn0,by rw [sq]; exact Nat.mul_le_mul hrx hnX⟩
  have he : mass (clearOf X S) * mass S = mass (S.biUnion T) := by
    rw [show mass S = ∑ r ∈ S, 1 / (r:ℝ) from rfl,mul_sum,
      show mass (S.biUnion T) = ∑ r ∈ S, mass (T r) from sum_biUnion hd]
    apply sum_congr rfl
    intro r hr
    rw [←mul_div_assoc,mul_one]
    exact (mass_scaling _ (Nat.mem_primesLE.mp (hs hr)).2.pos).symm
  rw [he]
  exact (mass_mono hsub).trans ((mass_sides (pow_pos hx 2)).2.trans_eq (by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]))
#print axioms clearOf_upper

end OMA.A277312
