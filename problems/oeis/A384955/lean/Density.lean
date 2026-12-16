import Moduli

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def nonzeroPlace (d : ℕ) : ℕ := if d = 0 then 0 else 1

def weight (b d : ℕ) : ℕ :=
  b*(d-1) + 8*(d/5) - Nat.clog 10 (d.factorial^8)

/-- A finite verification on the digit alphabet. -/
def digitEstimate (b : ℕ) : Prop := ∀ d : Fin 10,
  10^(weight b d.val + b*nonzeroPlace d.val) * d.val.factorial^8 ≤
    10^(b*d.val + 8*d.val.factorial.factorization 5)

theorem weight_places (b : ℕ) (he : digitEstimate b) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < 10) :
    10^((ds.map (weight b)).sum + b*(ds.map nonzeroPlace).sum) * (ds.map Nat.factorial).prod^8 ≤
      10^(b*ds.sum + 8*(ds.map Nat.factorial).prod.factorization 5) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have H := Nat.mul_le_mul (he ⟨d, hd d List.mem_cons_self⟩)
      (ih (fun _ hx => hd _ (List.mem_cons_of_mem _ hx)))
    simp only [List.map_cons, List.sum_cons, List.prod_cons, mul_pow,
      Nat.factorization_mul d.factorial_ne_zero (denominator_pos ds).ne', Finsupp.add_apply]
    dsimp only at H
    convert H using 1 <;> ring_nf

theorem fixed_budget (b m t : ℕ) (he : digitEstimate b) (hm : 0 < m)
    (hr : 8*(Nat.digits 10 m).length ≤ b*((Nat.digits 10 m).map nonzeroPlace).sum)
    (hn : a (10^t*m) = 10^t*m) :
    let ds := Nat.digits 10 m
    (ds.map (weight b)).sum + 8 * Nat.log 10 ds.sum.factorial < b*ds.sum + 8*(ds.sum/4) := by
  let ds := Nat.digits 10 m
  let s := ds.sum
  let q := (ds.map Nat.factorial).prod
  let r := (ds.map nonzeroPlace).sum
  let W := (ds.map (weight b)).sum
  have hp := fixed_product hn
  rw [trailing_digits m t hm] at hp
  simp at hp
  change 10^t*m*q = s.factorial at hp
  have hv := congrArg (fun v : ℕ => v.factorization 5) hp
  rw [Nat.factorization_mul (Nat.mul_pos (by positivity) hm).ne' (denominator_pos ds).ne',
    Finsupp.add_apply, shifted_valuation 5 m t hm (by decide +kernel)] at hv
  change t + m.factorization 5 + q.factorization 5 = s.factorial.factorization 5 at hv
  have ht : t+q.factorization 5 ≤ s/4 := by
    have h := Nat.factorization_factorial_le_div_pred Nat.prime_five s
    omega
  have hlen := Nat.lt_base_pow_length_digits (b := 10) (m := m) (by decide)
  have hm8 : m^8 < 10^(b*r) := by
    have h := Nat.pow_lt_pow_left hlen (by decide : 8 ≠ 0)
    rw [← pow_mul] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by simpa [ds,r,Nat.mul_comm] using hr))
  have hd := weight_places b he ds (fun _ hx => Nat.digits_lt_base (by decide) hx)
  change 10^(W+b*r)*q^8 ≤ 10^(b*s+8*q.factorization 5) at hd
  have hlog := Nat.pow_log_le_self 10 s.factorial_ne_zero
  have hp8 : (10^t)^8 * m^8 * q^8 = s.factorial^8 := by rw [← hp]; simp [mul_pow]
  change W + 8 * Nat.log 10 s.factorial < b*s + 8*(s/4)
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
  calc
    10^(W + 8*Nat.log 10 s.factorial) ≤ 10^W * s.factorial^8 := by
      rw [pow_add, Nat.mul_comm 8, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)
    _ = (10^t)^8 * (10^W * q^8) * m^8 := by rw [← hp8]; ring
    _ < (10^t)^8 * (10^W * q^8) * 10^(b*r) := by
      have hq : 0 < q := denominator_pos ds
      gcongr
    _ = 10^(8*t) * (10^(W+b*r)*q^8) := by rw [pow_add, ← pow_mul, Nat.mul_comm t 8]; ring
    _ ≤ 10^(8*t) * 10^(b*s+8*q.factorization 5) := Nat.mul_le_mul_left _ hd
    _ = 10^(8*t+(b*s+8*q.factorization 5)) := (pow_add ..).symm
    _ ≤ 10^(b*s+8*(s/4)) := Nat.pow_le_pow_right (by decide) (by omega)

set_option maxRecDepth 4096 in
theorem factorial_sparse_tail {s : ℕ} (hs : 479 ≤ s) :
    2*s+s/4 ≤ Nat.log 10 s.factorial := by
  apply (Nat.le_log_iff_pow_le (by decide) s.factorial_ne_zero).mpr
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 483
    · interval_cases s <;> decide +kernel
    · obtain ⟨u,rfl⟩ : ∃ u, s = u+4 := ⟨s-4, by omega⟩
      have hu : 479 ≤ u := by omega
      have prev := ih u (by omega) hu
      rw [show 2*(u+4)+(u+4)/4 = (2*u+u/4)+9 by omega, pow_add]
      calc
        _ ≤ u.factorial * 10^9 := Nat.mul_le_mul_right _ prev
        _ ≤ u.factorial * ((u+1)*(u+2)*(u+3)*(u+4)) := by
          apply Nat.mul_le_mul_left
          calc
            10^9 ≤ (479+1)*(479+2)*(479+3)*(479+4) := by decide
            _ ≤ _ := by gcongr
        _ = _ := by simp [Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem three_dvd_sum {n : ℕ} (hn : a n = n) (hs : 27 ≤ (Nat.digits 10 n).sum) :
    3 ∣ (Nat.digits 10 n).sum := by
  have h := three_factor_fixed hn
  have ne : n ≠ 0 := by rintro rfl; simp [a] at hn
  have h₃ : 3 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) ne).mpr (by omega)
  have hm := Nat.modEq_digits_sum 3 10 (by decide) n
  change n%3 = _ at hm
  omega

def stripBlock (n k : ℕ) : ℕ := if n % (10^k) = 0 then n/(10^k) else n

def profile (n : ℕ) := ((Nat.digits 10 n).sum, ((Nat.digits 10 n).map Nat.factorial).prod)

theorem stripBlock_profile (n k : ℕ) : profile (stripBlock n k) = profile n := by
  unfold stripBlock
  split
  · rename_i hz
    have h := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz)
    rw [Nat.mul_comm] at h
    by_cases hn : n/(10^k) = 0
    · rw [hn, Nat.mul_zero] at h
      simp [hn,h]
    · conv_rhs => rw [← h]
      simp [profile, trailing_digits _ _ (Nat.pos_of_ne_zero hn)]
  · rfl

def compact (n : ℕ) : ℕ :=
  [64,32,16,8,4,2,1].foldl stripBlock n

theorem compact_profile (n : ℕ) : profile (compact n) = profile n := by
  have h (ks : List ℕ) (m : ℕ) : profile (ks.foldl stripBlock m) = profile m := by
    induction ks generalizing m with
    | nil => rfl
    | cons k ks ih => exact (ih _).trans (stripBlock_profile m k)
  exact h _ _

def fastLeaf (s sf q : ℕ) : Bool :=
  let n := sf/q
  n == 1 || n == 1512 || n % 9 != s % 9 || !(compatible (2*s+1) (compact n) s q)

theorem fastLeaf_sound {n : ℕ} (hn : a n = n)
    (hc : fastLeaf (profile n).1 (profile n).1.factorial (profile n).2 = true) :
    n = 1 ∨ n = 1512 := by
  have hp : (profile n).1.factorial/(profile n).2 = n := hn
  have h := compatible_self (2*(profile n).1+1) (compact n)
  change compatible _ _ (profile (compact n)).1 (profile (compact n)).2 = true at h
  rw [compact_profile] at h
  have hm : n%9 = (profile n).1%9 := Nat.modEq_digits_sum 9 10 (by decide) n
  simpa [fastLeaf, hp, h, hm] using hc

theorem remove_weight (w : ℕ → ℕ) (ds : List ℕ) (d : ℕ) :
    (ds.map w).sum = ds.count d * w d + ((ds.filter (· != d)).map w).sum := by
  induction ds with
  | nil => simp
  | cons e es ih =>
    by_cases h : e = d
    · subst e
      simp [List.count_cons_self, Nat.add_mul, ih, Nat.add_comm, Nat.add_assoc]
    · simp [List.count_cons_of_ne h, h, ih, Nat.add_left_comm]

def limitedCount (d w s b : ℕ) : ℕ :=
  if w = 0 then s/d else min (s/d) (b/w)

def weightedDenominators (w : ℕ → ℕ) (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, q => test q
  | k+1, s, b, q =>
    let d := k+2
    (List.range (limitedCount d (w d) s b + 1)).all fun c =>
      weightedDenominators w test k (s-c*d) (b-c*w d) (q*d.factorial^c)

theorem weightedDenominators_sound (w : ℕ → ℕ) (test : ℕ → Bool) (k : ℕ)
    (ds : List ℕ) (b q : ℕ) (hd : ∀ x ∈ ds, x ≤ k+1) (hb : (ds.map w).sum ≤ b)
    (hc : weightedDenominators w test k ds.sum b q = true) :
    test (q*(ds.map Nat.factorial).prod) = true := by
  induction k generalizing ds b q with
  | zero =>
    apply allDenominators_sound test 0 ds q hd
    exact hc
  | succ k ih =>
    let d := k+2
    let c := ds.count d
    let rest := ds.filter (· != d)
    obtain ⟨hs, hq⟩ := remove_value ds d
    change ds.sum = c*d + rest.sum at hs
    change (ds.map Nat.factorial).prod = d.factorial^c * (rest.map Nat.factorial).prod at hq
    have hw := remove_weight w ds d
    change (ds.map w).sum = c*w d + (rest.map w).sum at hw
    have hcs : c ≤ ds.sum / d := (Nat.le_div_iff_mul_le (by dsimp [d]; omega)).mpr (by omega)
    have hlim : c ≤ limitedCount d (w d) ds.sum b := by
      unfold limitedCount
      split
      · exact hcs
      · rename_i hw'
        exact le_min hcs ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hw')).mpr (by omega))
    have branch := List.all_eq_true.mp hc c (List.mem_range.mpr (Nat.lt_succ_of_le hlim))
    change weightedDenominators w test k (ds.sum-c*d) (b-c*w d) (q*d.factorial^c) = true at branch
    rw [show ds.sum-c*d = rest.sum by omega] at branch
    rw [hq, ← Nat.mul_assoc]
    apply ih rest _ _ _ (by omega) branch
    intro x hx
    obtain ⟨hx,hne⟩ := List.mem_filter.mp hx
    have hx' := hd x hx
    simp only [bne_iff_ne,d] at hne
    omega

def spend (s : ℕ) := 8 * Nat.log 10 s.factorial

def allowance (b s : ℕ) := b*s+8*(s/4)

def checkDensity (b s : ℕ) : Bool :=
  if s < 45 || (27 ≤ s && s%3 != 0) || (54 ≤ s && s%9 != 0) then true
  else if allowance b s ≤ spend s then true
  else weightedDenominators (weight b) (fastLeaf s s.factorial) 8 s
    (allowance b s - spend s - 1) 1

theorem checkDensity_sound (b m t : ℕ) (he : digitEstimate b) (hm : 0 < m)
    (hr : 8*(Nat.digits 10 m).length ≤ b*((Nat.digits 10 m).map nonzeroPlace).sum)
    (hn : a (10^t*m) = 10^t*m) (hs : 45 ≤ (Nat.digits 10 m).sum)
    (hc : checkDensity b (Nat.digits 10 m).sum = true) :
    10^t*m = 1 ∨ 10^t*m = 1512 := by
  let n := 10^t*m
  let ds := Nat.digits 10 m
  let s := ds.sum
  have hshift : profile n = profile m := by simp [profile,n,trailing_digits m t hm]
  change 45 ≤ s at hs
  have hsum : (Nat.digits 10 n).sum = s := congrArg Prod.fst hshift
  have h₃ : s%3 = 0 := by
    have h := three_dvd_sum hn (by rw [hsum]; omega)
    rw [hsum] at h
    omega
  have h₉ (hh : 54 ≤ s) : s%9 = 0 := by
    have h := nine_dvd_sum hn (by rw [hsum]; exact hh)
    rw [hsum] at h
    omega
  have hw := fixed_budget b m t he hm hr hn
  change (ds.map (weight b)).sum + spend s < allowance b s at hw
  change checkDensity b s = true at hc
  have hsmall : ¬s < 45 := Nat.not_lt.mpr hs
  have hsieve : (decide (54 ≤ s) && (s%9 != 0)) = false := by
    by_cases hh : 54 ≤ s <;> simp [hh,h₉]
  simp only [checkDensity, decide_eq_false hsmall, h₃, bne_self_eq_false, Bool.and_false,
    hsieve, Bool.or_self, Bool.false_eq_true, if_false, if_neg (by omega : ¬allowance b s ≤ spend s)] at hc
  apply fastLeaf_sound hn
  rw [hshift]
  have hd : ∀ x ∈ ds, x ≤ 8+1 := fun x hx => by
    have h := Nat.digits_lt_base (by decide : 1 < 10) hx
    omega
  have h := weightedDenominators_sound (weight b) (fastLeaf s s.factorial) 8 ds
    (allowance b s - spend s - 1) 1 hd (by omega) hc
  simpa [profile, ds, s] using h

end OMA.DecimalMultinomial
