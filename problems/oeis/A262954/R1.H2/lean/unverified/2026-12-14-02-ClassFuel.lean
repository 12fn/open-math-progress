import FixedClass

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

open Filter

theorem target_surplus (hm : m%8=1) (hp : p.Prime) (ha : (p:ZMod (8*m))=targetClass m)
    (hu : 8*n+1=m*r^2) : surplus n p=2 := by
  have ho := (target_symbol hm ha).1
  have hr : p%4=3 := by omega
  have ht := surplus_at hp n 0
  rw [zero_add,pow_one,if_pos hr,if_pos hr] at ht
  rw [ht]
  split
  · rfl
  next h =>
    have he : blocked n p=∅ :=
      eq_empty_of_forall_notMem fun _ hx => h (forced_ram hm hp ha hu hx)
    simp [he]

theorem target_fuel (hm : m%8=1) (hu : 8*n+1=m*r^2) (Z k : ℕ) :
    ∑ p∈apPrimes (targetClass m) Z (2*k-7) (2*k),(1:ℝ)/p ≤ fuel n (fixed Z k) := by
  have hs : apPrimes (targetClass m) Z (2*k-7) (2*k) ⊆ fixed Z k := by
    intro p h
    obtain ⟨hp,hr,ha⟩ := mem_filter.mp h
    have hh := (target_symbol hm ha).1
    exact mem_pool.mpr ⟨hr,by omega,(mem_Ioc.mp hp).2,(mem_Ioc.mp hp).1⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun p => surplus n p/p) (fun _ _ _ => div_nonneg (surplus_nn _ _) (by positivity)))
  apply sum_le_sum
  intro p hp
  obtain ⟨_,hr,ha⟩ := mem_filter.mp hp
  rw [target_surplus hm hr ha hu]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem target_density (hm : m%8=1) (hk : 13≤k) :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ Z : ℕ in atTop, ∀ n r, 8*n+1=m*r^2 → v ≤ fuel n (fixed Z k) := by
  haveI : NeZero (8*m) := ⟨by omega⟩
  obtain ⟨v,hv,hh⟩ := ap_recip (target_unit m) (by omega : 2*k-7<2*k)
  refine ⟨v,hv,?_⟩
  filter_upwards [hh] with Z h
  exact fun _ _ he => h.trans (target_fuel hm he Z k)

end
end A262954.LogMean

