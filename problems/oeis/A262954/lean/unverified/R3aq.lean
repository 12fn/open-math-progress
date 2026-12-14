import R3ap
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}

def gauss (n m : ℕ) : ℝ := Short.single 1 n m

theorem gauss_eq (n : ℕ) (ho : m%2=1) :
    gauss n m = (chi 1 m:ℝ)*(blocked n m).card/m := by
  simp [gauss,Short.single,ho]

theorem abs_gauss (n : ℕ) (ho : m%2=1) :
    |gauss n m| = ((blocked n m).card:ℝ)/m := by
  have hi : |(chi 1 m:ℝ)| = 1 := by unfold chi; split <;> norm_num
  rw [gauss_eq n ho,abs_div,abs_mul,hi,one_mul,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]

theorem gauss_valid (hz : 2 ≤ Z) (X n : ℕ) : Valid Z X (gauss n) := by
  intro p hp
  obtain ⟨h,_,hpr⟩ := mem_ps.mp hp
  have ht : p ≠ 2 := by omega
  have ho := hpr.eq_two_or_odd.resolve_left ht
  constructor
  · rw [abs_gauss n ho]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (block_valid (n:=n) hpr ht).2.1)
      (by positivity)
  split
  next hj =>
    apply le_trans _ (neg_abs_le _)
    rw [abs_gauss n ho]
    exact neg_le_neg (div_le_div_of_nonneg_right
      (by exact_mod_cast bad_roots hpr hj n) (by positivity))
  next hj =>
    have he : DivSum.valid 1 p := by simp [DivSum.valid]; omega
    rw [neg_zero,gauss_eq n ho,chi,if_pos he]
    positivity

theorem mod_val (hd : d ⊆ ps Z X) : 0 < modulus d :=
  prod_pos fun p hp => ps_pos p (hd hp)

theorem mod_primes (hd : d ⊆ ps Z X) : (modulus d).primeFactors = d :=
  Nat.primeFactors_prod fun _ hp => (mem_ps.mp (hd hp)).2.2

theorem mod_rough (hd : d ⊆ ps Z X) : Rough Z (modulus d) := by
  intro p hp hv
  have h := Nat.mem_primeFactors.mpr ⟨hp,hv,(mod_val hd).ne'⟩
  rw [mod_primes hd] at h
  exact (mem_ps.mp (hd h)).1

theorem mod_height (hd : d ⊆ ps Z X) : height d = Real.log (modulus d) := by
  rw [modulus,Nat.cast_prod,Real.log_prod]
  · rfl
  intro p hp
  exact_mod_cast (ps_pos _ (hd hp)).ne'


theorem mod_coprime (hp : p.Prime) (hd : d ⊆ ps Z X) (hn : p ∉ d) :
    p.Coprime (modulus d) := by
  refine hp.coprime_iff_not_dvd.mpr fun h => hn ?_
  rw [← mod_primes hd]
  exact Nat.mem_primeFactors.mpr ⟨hp,h,(mod_val hd).ne'⟩

theorem weight_mod (n : ℕ) (hd : d ⊆ ps Z X) :
    w (gauss n) d = gauss n (modulus d) := by
  induction d using Finset.induction_on with
  | empty => simp [w,gauss,modulus]
  | @insert p d hp ih =>
    obtain ⟨hm,hd⟩ := insert_subset_iff.mp hd
    have hh := mod_coprime (mem_ps.mp hm).2.2 hd hp
    rw [w,prod_insert hp,modulus,prod_insert hp]
    change gauss n p * w (gauss n) d = gauss n (p*modulus d)
    rw [ih hd,gauss,gauss,gauss,Short.single_mul hh,Rat.cast_mul]

theorem mod_sq (hd : d ⊆ ps Z X) : Squarefree (modulus d) := by
  induction d using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p d hp ih =>
    obtain ⟨hm,hd⟩ := insert_subset_iff.mp hd
    have hpr := (mem_ps.mp hm).2.2
    have hh := mod_coprime hpr hd hp
    rw [modulus,prod_insert hp]
    exact (Nat.squarefree_mul hh).mpr ⟨hpr.squarefree,ih hd⟩


open scoped Classical
def shortSet (Z X : ℕ) := {m ∈ Icc 1 X | Rough Z m ∧ Squarefree m}

theorem mem_short : m ∈ shortSet Z X ↔ 0 < m ∧ m ≤ X ∧ Rough Z m ∧ Squarefree m := by
  simp only [shortSet,mem_filter,mem_Icc,and_assoc,Nat.succ_le_iff]

theorem sum_short (hx : 0 < X) (f : ℕ → ℝ) :
    ∑ m ∈ shortSet Z X, f m =
    ∑ d ∈ (ps Z X).powerset with height d ≤ Real.log X, f (modulus d) := by
  symm
  refine sum_bij' (fun d _ => modulus d) (fun m _ => m.primeFactors) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro d hd
    obtain ⟨hs,ht⟩ := mem_filter.mp hd
    replace hs := mem_powerset.mp hs
    rw [mod_height hs,Real.log_le_log_iff (by exact_mod_cast mod_val hs)
      (by exact_mod_cast hx)] at ht
    exact mem_short.mpr ⟨mod_val hs,by exact_mod_cast ht,mod_rough hs,mod_sq hs⟩
  · intro m hm
    obtain ⟨hm,ht,hr,hs⟩ := mem_short.mp hm
    have hh : m.primeFactors ⊆ ps Z X := by
      intro p hp
      obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_ps.mpr ⟨hr p hp hp',(Nat.le_of_dvd hm hp').trans ht,hp⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr hh,?_⟩
    rw [mod_height hh,modulus,Nat.prod_primeFactors_of_squarefree hs]
    exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast ht)
  · exact fun _ hd => mod_primes (mem_powerset.mp (mem_filter.mp hd).1)
  · exact fun _ hm => Nat.prod_primeFactors_of_squarefree (mem_short.mp hm).2.2.2

theorem short_gauss (n : ℕ) (hx : 0 < X) :
    ∑ m ∈ shortSet Z X, gauss n m = part (ps Z X) (gauss n) (Real.log X) := by
  rw [sum_short hx,part,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [weight_mod n (mem_powerset.mp hd)]
  simp [cut]

theorem abs_short (n : ℕ) (hx : 0 < X) :
    ∑ m ∈ shortSet Z X, |gauss n m| ≤ V (ps Z X) (gauss n) := by
  rw [sum_short hx,V]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun d => height d ≤ Real.log X) _) (fun _ _ _ => abs_nonneg _))
  exact le_of_eq (sum_congr rfl fun _ hd =>
    congrArg abs (weight_mod n (mem_powerset.mp (mem_filter.mp hd).1)).symm)

end
end Straight

end A262954
