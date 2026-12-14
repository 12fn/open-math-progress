import R4r
open OMA.S_oeis_a262954
namespace A262954
namespace RedLog
open Finset Sift SplitSieve Straight
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d e : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Wave Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

open ArithmeticFunction in
theorem ram_mul (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (x y : ℕ) :
    ram (p*q) x y = ram p x y * ram q x y := by
  rw [ram_formula (Nat.mul_pos hp hq),ram_formula hp,ram_formula hq,divisor_product hc,
    sum_mul_sum]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  obtain ⟨hu,_⟩ := Nat.mem_divisors.mp hu
  obtain ⟨hv,_⟩ := Nat.mem_divisors.mp hv
  have he := Nat.modEq_and_modEq_iff_modEq_mul (a:=x) (b:=y) (Nat.Coprime.of_dvd hu hv hc)
  rw [← Nat.div_mul_div_comm hu hv,isMultiplicative_moebius.map_mul_of_coprime
    (Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd hu) (Nat.div_dvd_of_dvd hv) hc)]
  simp only [← he]
  push_cast
  by_cases h₁ : x ≡ y [MOD u] <;> by_cases h₂ : x ≡ y [MOD v] <;>
    simp only [h₁,h₂,true_and,false_and,ite_true,ite_false] <;> ring

theorem ram_one (x y : ℕ) : ram 1 x y = 1 := by
  simp [ram,red,chord]

theorem ram_prime (hp : p.Prime) (x y : ℕ) :
    ram p x y = (if x ≡ y [MOD p] then (p:ℂ) else 0) - 1 := by
  have h := ram_all hp.pos x y
  rw [Nat.Prime.divisors hp,sum_insert (by simp [hp.ne_one.symm]),sum_singleton,ram_one] at h
  linear_combination h


theorem block_crt {α : Type} [AddCommMonoid α] (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) (n : ℕ) (f : ℕ → ℕ → α) :
    ∑ y ∈ blocked n (p*q), f (y%p) (y%q) =
      ∑ y ∈ blocked n p, ∑ z ∈ blocked n q, f y z := by
  let g (y : ℕ) := (y%p,y%q)
  let S := (blocked n p) ×ˢ (blocked n q)
  have hm : Set.MapsTo g (blocked n (p*q)) (↑S : Set (ℕ × ℕ)) := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr (mem_filter.mp hy).2
    have ht (k : ℕ) : y%k ≡ y [MOD k] := Nat.mod_mod _ _
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
      (((ht _).pow 4).mul_left 8).trans h₁⟩,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
      (((ht _).pow 4).mul_left 8).trans h₂⟩⟩
  have hi : Set.InjOn g (blocked n (p*q)) := by
    intro y hy z hz h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul (a := y) (b := z) hc).mp (Prod.mk.inj h)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hy).1) (mem_range.mp (mem_filter.mp hz).1)
  have he : S.card = (blocked n (p*q)).card := by rw [blocked_mul hp hq hc,card_product]
  have hs := surjOn_of_injOn_of_card_le _ hm hi he.le
  rw [← sum_product' ]
  exact sum_of_injOn g hi hm (fun _ h hn => (hn (hs h)).elim) (fun _ _ => rfl)

def core (n x b : ℕ) := ∑ y ∈ blocked n b, ram b x y

theorem core_mul (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (n x : ℕ) :
    core n x (p*q) = core n x p * core n x q := by
  rw [core,core,core,sum_mul_sum,← block_crt hp hq hc n (fun y z => ram p x y * ram q x z)]
  refine sum_congr rfl fun y _ => ?_
  rw [ram_mul hp hq hc]
  exact congrArg₂ (·*·) (ram_congr (Nat.ModEq.refl x) (Nat.ModEq.symm (Nat.mod_mod y p)))
    (ram_congr (Nat.ModEq.refl x) (Nat.ModEq.symm (Nat.mod_mod y q)))


theorem core_one (n x : ℕ) : core n x 1 = 1 := by
  simp [core,ram_one]

theorem core_prime (hp : p.Prime) (n x : ℕ) :
    core n x p = (if x%p ∈ blocked n p then (p:ℂ) else 0) - (blocked n p).card := by
  unfold core
  have hh (y : ℕ) (hy : y ∈ blocked n p) :
      ram p x y = (if x%p=y then (p:ℂ) else 0) - 1 := by
    simp only [ram_prime hp,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)]
  rw [sum_congr rfl hh,sum_sub_distrib]
  simp

theorem diff_prime (hn : (2*H)^4 ≤ n) (hi : i < H) (hp : p.Prime) (hr : p%4=3) :
    (localDiff n i p:ℂ) = ((DivSum.chi 1 p:ℂ)/p) * core n (point n i) p := by
  have hs : ¬DivSum.valid 1 p := by simp [DivSum.valid]; omega
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [localDiff,rate,core_prime hp,DivSum.chi,if_neg hs,point,
    residue_divides hp (phase_spec hn hi).1]
  unfold Sift.residual
  split <;> push_cast <;> field_simp <;> ring

theorem diff_prod (hz : 1 < Z) (hn : (2*H)^4 ≤ n) (hi : i < H) (hd : d ⊆ pool Z M) :
    (w (localDiff n i) d:ℂ) =
      ((DivSum.chi 1 (modulus d):ℂ)/modulus d) * core n (point n i) (modulus d) := by
  induction d using Finset.induction_on with
  | empty => simp [w,modulus,core_one,DivSum.chi,DivSum.valid]
  | @insert p d hp ih =>
    obtain ⟨ht,hd⟩ := insert_subset_iff.mp hd
    obtain ⟨hpp,hr,_⟩ := mem_pool.mp ht
    have hs := hd.trans (pool_sub ..)
    have hc := mod_coprime hpp hs hp
    have ho : modulus d % 2 = 1 := rough_odd hz (mod_rough hs)
    rw [w,prod_insert hp,modulus,prod_insert hp]
    change ((localDiff n i p * w (localDiff n i) d:ℝ):ℂ) =
      ((DivSum.chi 1 (p*modulus d):ℂ)/(↑(p*modulus d))) * core n (point n i) (p*modulus d)
    rw [Complex.ofReal_mul,diff_prime hn hi hpp hr,ih hd,core_mul hpp.pos (mod_val hs) hc,
      DivSum.chi_mul 1 (by omega : p%2=1) ho]
    push_cast
    rw [← div_mul_div_comm]
    ring

end
end RedLog


end A262954
