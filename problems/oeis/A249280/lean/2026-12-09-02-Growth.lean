import Mathlib
namespace OMA.S_oeis_a249280
def revAdd (m : ℕ) : ℕ := m + Nat.ofDigits 10 (Nat.digits 10 m).reverse
def IsPandigital (m : ℕ) : Prop := ∀ d < 10, d ∈ Nat.digits 10 m
end OMA.S_oeis_a249280
open OMA.S_oeis_a249280
namespace ReverseAddGrowth

lemma reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
    Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10^(L.length-1) := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    have ha : a < 10 := digits a (by simp)
    have hl : Nat.ofDigits 10 L < 10^L.length :=
      Nat.ofDigits_lt_base_pow_length (by decide) (fun d hd => digits d (by simp [hd]))
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      Nat.ofDigits_cons, Nat.ofDigits_append,
      List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, Nat.zero_add]
    simp

lemma reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
    (Nat.ofDigits 10 L % 10) * 10^(L.length-1) ≤ Nat.ofDigits 10 L.reverse := by
  cases L with
  | nil => simp
  | cons a L =>
    have ha : a < 10 := digits a (by simp)
    rw [Nat.ofDigits_reverse_cons, Nat.ofDigits_cons]
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha]
    rw [Nat.mul_comm a]
    omega

lemma length_eq_of_bounds (K n : ℕ) (lo : 10^K ≤ n) (hi : n < 10^(K+1)) :
    (Nat.digits 10 n).length = K+1 := by
  have a := (Nat.lt_digits_length_iff (by decide : 1<10) n).mpr lo
  have b := (Nat.digits_length_le_iff (by decide : 1<10) n).mpr hi
  omega

def endpointSum (K n : ℕ) : ℕ := n % 10 + n / 10^K

lemma endpoint_doubles (K n : ℕ) (lo : 10^K ≤ n) (hi : revAdd n < 10^(K+1)) :
    2 * endpointSum K n ≤ endpointSum K (revAdd n) := by
  have mono : n ≤ revAdd n := Nat.le_add_right _ _
  have hlen := length_eq_of_bounds K n lo (mono.trans_lt hi)
  have hrevmod := reverse_word_mod (Nat.digits 10 n) (fun d hd => Nat.digits_lt_base (by decide) hd)
  have hrevlower := reverse_word_lower (Nat.digits 10 n) (fun d hd => Nat.digits_lt_base (by decide) hd)
  simp only [Nat.ofDigits_digits, hlen, Nat.add_sub_cancel] at hrevmod hrevlower
  have hB : 0 < (10:ℕ)^K := by positivity
  have hn := Nat.div_mul_le_self n (10^K)
  have hbound : endpointSum K n * 10^K ≤ revAdd n := by
    unfold endpointSum revAdd
    nlinarith
  have hs : endpointSum K n < 10 := by
    rw [pow_succ] at hi
    nlinarith
  have hmod : revAdd n % 10 = endpointSum K n := by
    unfold revAdd endpointSum
    rw [Nat.add_mod, hrevmod]
    exact Nat.mod_eq_of_lt hs
  have hdiv : endpointSum K n ≤ revAdd n / 10^K :=
    (Nat.le_div_iff_mul_le hB).mpr hbound
  change 2 * endpointSum K n ≤ revAdd n % 10 + revAdd n / 10^K
  rw [hmod]
  omega

lemma iterates_mono (n : ℕ) : Monotone (fun k => revAdd^[k] n) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  exact Nat.le_add_right _ _

lemma growth_within_five (K n : ℕ) (lo : 10^K ≤ n) :
    10^(K+1) ≤ revAdd^[5] n := by
  by_contra h
  have htop : revAdd^[5] n < 10^(K+1) := by omega
  have mono := iterates_mono n
  have low (j : ℕ) : 10^K ≤ revAdd^[j] n :=
    lo.trans (mono (Nat.zero_le j))
  have high (j : ℕ) (hj : j ≤ 5) : revAdd^[j] n < 10^(K+1) :=
    (mono hj).trans_lt htop
  have double (j : ℕ) (hj : j < 5) :
      2 * endpointSum K (revAdd^[j] n) ≤ endpointSum K (revAdd^[j+1] n) := by
    rw [Function.iterate_succ_apply']
    apply endpoint_doubles K _ (low j)
    simpa only [Function.iterate_succ_apply'] using high (j+1) (by omega)
  have hB : 0 < (10:ℕ)^K := by positivity
  have start : 1 ≤ endpointSum K n := by
    have := (Nat.le_div_iff_mul_le hB).mpr (by simpa using lo : 1 * 10^K ≤ n)
    unfold endpointSum
    omega
  have d0 := double 0 (by decide)
  have d1 := double 1 (by decide)
  have d2 := double 2 (by decide)
  have d3 := double 3 (by decide)
  have d4 := double 4 (by decide)
  norm_num only [Nat.reduceAdd, Function.iterate_zero, id_eq] at d0 d1 d2 d3 d4
  have bound : endpointSum K (revAdd^[5] n) ≤ 18 := by
    have hm := Nat.mod_lt (revAdd^[5] n) (by decide : 0<10)
    have hd : revAdd^[5] n / 10^K < 10 := by
      apply (Nat.div_lt_iff_lt_mul hB).mpr
      simpa only [pow_succ, Nat.mul_comm] using htop
    unfold endpointSum
    omega
  omega

lemma growth_blocks (K n t : ℕ) (lo : 10^K ≤ n) :
    10^(K+t) ≤ revAdd^[5*t] n := by
  induction t with
  | zero => simpa using lo
  | succ t ih =>
    have h := growth_within_five (K+t) (revAdd^[5*t] n) ih
    rw [show 5*(t+1) = 5+5*t by omega, Function.iterate_add_apply]
    simpa [Nat.add_assoc] using h

end ReverseAddGrowth
