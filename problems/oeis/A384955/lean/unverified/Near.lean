import Equivalence

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def factorialProduct (ds : List ℕ) := (ds.map Nat.factorial).prod
def complementDigits (ds : List ℕ) := ds.flatMap fun d => (List.range 10).erase d

theorem complement_stats (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    ds.sum + (complementDigits ds).sum = 45*ds.length ∧
    factorialProduct ds * factorialProduct (complementDigits ds) =
      (factorialProduct (List.range 10))^ds.length := by
  induction ds with
  | nil => simp [complementDigits,factorialProduct]
  | cons d ds ih =>
    have hp := List.perm_cons_erase (List.mem_range.mpr (hd d List.mem_cons_self))
    have hsum : 45 = d+((List.range 10).erase d).sum := hp.sum_eq
    have hprod : factorialProduct (List.range 10) =
        d.factorial*factorialProduct ((List.range 10).erase d) := (hp.map Nat.factorial).prod_eq
    obtain ⟨hs,hq⟩ := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    change (d+ds.sum) + (((List.range 10).erase d)++complementDigits ds).sum = _ ∧ _
    constructor
    · rw [List.sum_append,List.length_cons]
      omega
    · simp only [factorialProduct,List.map_cons,List.prod_cons,complementDigits,List.flatMap_cons,
        List.map_append,List.prod_append,List.length_cons,pow_succ] at hq hprod ⊢
      rw [← hq, hprod]
      ring

def commonValue (k : ℕ) :=
  (45*k+9).factorial/((factorialProduct (List.range 10))^k * (9 : ℕ).factorial)

theorem all_suffixes (k r bound : ℕ) (hr : r < 10^k) :
    ∃ m, bound < m ∧ m%10^k = r ∧ decimalSum m = 45*k+9 ∧ a m = commonValue k := by
  let ds := Nat.digitsAppend 10 k r
  let fill := complementDigits ds
  let body := (ds++fill)++List.replicate bound 0
  let full := body++[9]
  let m := Nat.ofDigits 10 full
  have hl : ds.length = k := Nat.length_digitsAppend (by decide) _ hr
  have hd : ∀ d ∈ ds, d < 10 := fun d hh => Nat.lt_of_mem_digitsAppend (by decide) k d hh
  have hf : ∀ d ∈ fill, d < 10 := by
    intro d hh
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hh
    exact List.mem_range.mp (List.mem_of_mem_erase he)
  have hall : ∀ d ∈ full, d < 10 := by
    intro d hh
    simp only [full,body,List.mem_append,List.mem_replicate,List.mem_singleton] at hh
    rcases hh with ((hds|hfill)|⟨_,rfl⟩)|rfl
    · exact hd _ hds
    · exact hf _ hfill
    · decide
    · decide
  have hm : Nat.digits 10 m = full := Nat.digits_ofDigits _ (by decide) full hall (by simp [full])
  have hlen : bound ≤ body.length := by simp [body]; omega
  have hbig : bound < m := by
    have hpow : 10^bound ≤ 10^body.length := Nat.pow_le_pow_right (by decide) hlen
    have hb : bound < 10^bound := Nat.lt_pow_self (by decide)
    change bound < Nat.ofDigits 10 (body++[9])
    rw [Nat.ofDigits_append]
    simp only [Nat.ofDigits_singleton]
    omega
  have hr' : m % 10^k = r := by
    change Nat.ofDigits 10 (((ds++fill)++List.replicate bound 0)++[9]) % 10^k = r
    rw [List.append_assoc,List.append_assoc,Nat.ofDigits_append,hl,Nat.add_mul_mod_self_left]
    simp [ds,Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits,Nat.mod_eq_of_lt hr]
  obtain ⟨hs,hq⟩ := complement_stats ds hd
  change ds.sum + fill.sum = _ at hs
  change factorialProduct ds*factorialProduct fill = _ at hq
  rw [hl] at hs hq
  have hs' : full.sum = 45*k+9 := by simp [full,body]; omega
  have hq' : factorialProduct full = (factorialProduct (List.range 10))^k * (9 : ℕ).factorial := by
    simp only [full,body,factorialProduct,List.map_append,List.prod_append,List.map_replicate,
      Nat.factorial_zero,List.prod_replicate,one_pow,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    change (factorialProduct ds*factorialProduct fill)*_ = _
    rw [hq]
    rfl
  refine ⟨m,hbig,hr',?_,?_⟩
  · simpa [decimalSum,hm] using hs'
  · change (Nat.digits 10 m).sum.factorial/factorialProduct (Nat.digits 10 m) = _
    rw [hm,hs',hq']
    rfl

theorem commonValue_positive (k : ℕ) : 0 < commonValue k := by
  obtain ⟨m,_,_,_,he⟩ := all_suffixes k 0 0 (by positivity)
  rw [← he]
  let ds := Nat.digits 10 m
  exact Nat.div_pos (Nat.le_of_dvd ds.sum.factorial_pos (denominator_dvd ds)) (denominator_pos ds)

theorem arbitrarily_close_suffix (k bound : ℕ) (hk : 0 < k) :
    ∃ n t m u, n = 10^t*m ∧ a n = 10^t*u ∧ ¬10 ∣ m ∧ ¬10 ∣ u ∧
      u%10^k = m%10^k ∧ decimalSum n = 45*k+9 ∧ bound < n ∧ a n < n := by
  let N := commonValue k
  let t := padicValNat 10 N
  let u := stripped N
  have hp : 0 < N := commonValue_positive k
  have hu : ¬10 ∣ u := Nat.not_dvd_divMaxPow (by decide) hp.ne'
  have he : 10^t*u = N := Nat.pow_padicValNat_mul_divMaxPow _ _
  obtain ⟨m,hm,hs,hd,ha⟩ := all_suffixes k (u%10^k) (max bound N) (Nat.mod_lt _ (by positivity))
  have hm0 : 0 < m := by omega
  have hmod : m%10 = u%10 := by
    have h := congrArg (fun z => z%10) hs
    simpa only [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 hk.ne')] using h
  have hm' : ¬10 ∣ m := by omega
  have hn : a (10^t*m) = N := (shifted_a m t).trans ha
  refine ⟨10^t*m,t,m,u,rfl,hn.trans he.symm,hm',hu,hs.symm,?_,?_,?_⟩
  · simpa [decimalSum,trailing_digits m t hm0] using hd
  · have hmn : m ≤ 10^t*m := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · rw [hn]
    have hmn : m ≤ 10^t*m := Nat.le_mul_of_pos_left _ (by positivity)
    omega

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.arbitrarily_close_suffix
