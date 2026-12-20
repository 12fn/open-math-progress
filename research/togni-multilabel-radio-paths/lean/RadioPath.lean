/-
Radio k-labelings of paths = the m = 1 case of Togni's (m,k)-radio labelings (arXiv:2610.25863, Def. 1.1).
Kernel-checked lower bounds  λ_k(P_n) ≥ ⌈(k+1)²/2⌉ - 1  for all n ≥ ⌈(k+1)²/2⌉,  k = 3, 4, 5, 6.
Imports RadioBase (definitions, soundness) and Radio6Parts (the 24 sub-searches for k = 6).
-/
import RadioBase
import Radio6Parts
namespace RadioPath

theorem search3 : search 3 7 8 [] = false := by decide +kernel
theorem search4 : search 4 12 13 [] = false := by decide +kernel
theorem search5 : search 5 17 18 [] = false := by decide +kernel
theorem search6 : search 6 24 25 [] = false := by
  apply search_split (by decide)
  intro c hc
  match c, hc with
  | 0, _ => exact s6_0
  | 1, _ => exact s6_1
  | 2, _ => exact s6_2
  | 3, _ => exact s6_3
  | 4, _ => exact s6_4
  | 5, _ => exact s6_5
  | 6, _ => exact s6_6
  | 7, _ => exact s6_7
  | 8, _ => exact s6_8
  | 9, _ => exact s6_9
  | 10, _ => exact s6_10
  | 11, _ => exact s6_11
  | 12, _ => exact s6_12
  | 13, _ => exact s6_13
  | 14, _ => exact s6_14
  | 15, _ => exact s6_15
  | 16, _ => exact s6_16
  | 17, _ => exact s6_17
  | 18, _ => exact s6_18
  | 19, _ => exact s6_19
  | 20, _ => exact s6_20
  | 21, _ => exact s6_21
  | 22, _ => exact s6_22
  | 23, _ => exact s6_23
  | n + 24, h => omega

/-- k = 3: no radio 3-labeling of `P_n` of span ≤ 6 for n ≥ 8  (so λ_3(P_n) ≥ 7 = ⌈16/2⌉ - 1). -/
theorem radio3_lower (n : Nat) (hn : 8 ≤ n) (f : Nat → Nat) (a : Nat)
    (hspan : ∀ i, i < n → a ≤ f i ∧ f i ≤ a + 6) : ¬ IsRadio 3 n f := no_labeling_span search3 n hn f a hspan
/-- k = 4: no radio 4-labeling of `P_n` of span ≤ 11 for n ≥ 13  (so λ_4(P_n) ≥ 12 = ⌈25/2⌉ - 1). -/
theorem radio4_lower (n : Nat) (hn : 13 ≤ n) (f : Nat → Nat) (a : Nat)
    (hspan : ∀ i, i < n → a ≤ f i ∧ f i ≤ a + 11) : ¬ IsRadio 4 n f := no_labeling_span search4 n hn f a hspan
/-- k = 5: no radio 5-labeling of `P_n` of span ≤ 16 for n ≥ 18  (so λ_5(P_n) ≥ 17 = ⌈36/2⌉ - 1). -/
theorem radio5_lower (n : Nat) (hn : 18 ≤ n) (f : Nat → Nat) (a : Nat)
    (hspan : ∀ i, i < n → a ≤ f i ∧ f i ≤ a + 16) : ¬ IsRadio 5 n f := no_labeling_span search5 n hn f a hspan
/-- k = 6: no radio 6-labeling of `P_n` of span ≤ 23 for n ≥ 25  (so λ_6(P_n) ≥ 24 = ⌈49/2⌉ - 1). -/
theorem radio6_lower (n : Nat) (hn : 25 ≤ n) (f : Nat → Nat) (a : Nat)
    (hspan : ∀ i, i < n → a ≤ f i ∧ f i ≤ a + 23) : ¬ IsRadio 6 n f := no_labeling_span search6 n hn f a hspan

end RadioPath

#print axioms RadioPath.radio3_lower
#print axioms RadioPath.radio4_lower
#print axioms RadioPath.radio5_lower
#print axioms RadioPath.radio6_lower
