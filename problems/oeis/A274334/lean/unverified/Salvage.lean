import Mathlib
import PrimeRange000
import PrimeRange001
import PrimeRange002
import PrimeRange003
import PrimeRange004
import PrimeRange005
import PrimeRange006
import PrimeRange007
import PrimeRange008
import PrimeRange009
import PrimeRange010
import PrimeRange011
import PrimeRange012
import PrimeRange013
import PrimeRange014
import PrimeRange015
import PrimeRange016
import PrimeRange017
import PrimeRange018
import PrimeRange019
import PrimeRange020
import PrimeRange021
import PrimeRange022
import PrimeRange023
import PrimeRange024
import PrimeRange025
import PrimeRange026
import PrimeRange027
import PrimeRange028
import PrimeRange029
import PrimeRange030
import PrimeRange031
import PrimeRange032
import PrimeRange033
import PrimeRange034
import PrimeRange035
import PrimeRange036
import PrimeRange037
import PrimeRange038
import PrimeRange039
import PrimeExtra000
import PrimeExtra001
import PrimeExtra002
import PrimeExtra003
import PrimeExtra004
import PrimeExtra005
import PrimeExtra006
import PrimeExtra007
import PrimeExtra008
import PrimeExtra009
import PrimeExtra010
import PrimeExtra011
import PrimeExtra012
import PrimeExtra013
import PrimeExtra014
import PrimeExtra015
import PrimeExtra016
import PrimeExtra017
import PrimeExtra018
import PrimeExtra019
import PrimeExtra020
import PrimeExtra021
import PrimeExtra022
import PrimeExtra023
import PrimeExtra024
import PrimeExtra025
import PrimeExtra026
import PrimeExtra027
import PrimeExtra028
import PrimeExtra029
import PrimeExtra030
import PrimeExtra031
import PrimeExtra032
import PrimeExtra033
import PrimeExtra034
import PrimeExtra035
import PrimeExtra036
import PrimeExtra037
import PrimeExtra038
import PrimeExtra039
import PrimeExtra040
import PrimeExtra041
import PrimeExtra042
import PrimeExtra043
import PrimeExtra044
import PrimeExtra045
import PrimeExtra046
import PrimeExtra047
import PrimeExtra048
import PrimeExtra049
import PrimeExtra050
import PrimeExtra051
import PrimeExtra052
import PrimeExtra053
import PrimeExtra054
import PrimeExtra055
import PrimeExtra056
import PrimeExtra057
import PrimeExtra058
import PrimeExtra059
import PrimeExtra060
import PrimeExtra061
import PrimeExtra062
import PrimeExtra063
import PrimeExtra064
import PrimeExtra065
import PrimeExtra066
import PrimeExtra067
import PrimeExtra068
import PrimeExtra069
import PrimeExtra070
import PrimeExtra071
import PrimeExtra072
import PrimeExtra073
import PrimeExtra074
import PrimeExtra075
import PrimeExtra076
import PrimeExtra077
import PrimeExtra078
import PrimeExtra079
import PrimeExtra080
import PrimeExtra081
import PrimeExtra082
import PrimeExtra083
import PrimeExtra084
import PrimeExtra085
import PrimeExtra086
import PrimeExtra087
import PrimeExtra088
import PrimeExtra089
import PrimeExtra090
import PrimeExtra091
import PrimeExtra092
import PrimeExtra093
import PrimeExtra094
import PrimeExtra095
import PrimeExtra096
import PrimeExtra097
import PrimeExtra098
import PrimeExtra099
import PrimeExtra100
import PrimeExtra101
import PrimeExtra102
import PrimeExtra103
import PrimeExtra104
import PrimeExtra105
import PrimeExtra106
import PrimeExtra107
import PrimeExtra108
import PrimeExtra109
import PrimeExtra110
import PrimeExtra111
import PrimeExtra112
import PrimeExtra113
import PrimeExtra114
import PrimeExtra115
import PrimeExtra116
import PrimeExtra117
import PrimeExtra118
import PrimeExtra119
import PrimeExtra120
import PrimeExtra121
import PrimeExtra122
import PrimeExtra123
import PrimeExtra124
import PrimeExtra125
import PrimeExtra126
import PrimeExtra127
import PrimeExtra128
import PrimeExtra129
import PrimeExtra130
import PrimeExtra131
import PrimeExtra132
import PrimeExtra133
import PrimeExtra134
import PrimeExtra135
import PrimeExtra136
import PrimeExtra137
import PrimeExtra138
import PrimeExtra139
import PrimeExtra140
import PrimeExtra141
import PrimeExtra142
import PrimeExtra143
import PrimeExtra144
import PrimeExtra145
import PrimeExtra146
import PrimeExtra147
import PrimeExtra148
import PrimeExtra149
import PrimeExtra150
import PrimeExtra151
import PrimeExtra152
import PrimeExtra153
import PrimeExtra154
import PrimeExtra155
import PrimeExtra156
import PrimeExtra157
import PrimeExtra158
import PrimeExtra159

-- Kernel-checked finite classifications, reductions, identities, and obstructions.


namespace FourPositiveCubes

def IsTerm (k : ℕ) : Prop :=
  ∃ w x y z : ℕ, 0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    k ^ 3 = w ^ 3 + x ^ 3 + y ^ 3 + z ^ 3

noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

theorem enumeration_implies_all_terms
    (h : ∀ n : ℕ, 50 < n → a n = n + 21) :
    ∀ k : ℕ, 72 ≤ k → IsTerm k := by
  intro k hk
  have he : Nat.nth IsTerm (k - 21 - 1) = k := by
    have := h (k - 21) (by omega)
    simpa only [a, Nat.sub_add_cancel (by omega : 21 ≤ k)] using this
  have hm := Nat.nth_mem_of_ne_zero (p := IsTerm) (n := k - 21 - 1) (by omega)
  rwa [he] at hm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a274334.R1.lean#L34-L37 (via LTS Wiki)
theorem isTerm_mul {d : ℕ} (h : IsTerm d) {m : ℕ} (hm : 0 < m) : IsTerm (d * m) := by
  obtain ⟨w, x, y, z, hw, hx, hy, hz, e⟩ := h
  exact ⟨w * m, x * m, y * m, z * m, Nat.mul_pos hw hm, Nat.mul_pos hx hm,
    Nat.mul_pos hy hm, Nat.mul_pos hz hm, by rw [mul_pow, e]; ring⟩

theorem seven : IsTerm 7 := by
  exact ⟨1, 1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

open scoped BigOperators

theorem affine_rigidity {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (m r : ℝ)
    (hu : ∀ i, 0 < u i)
    (h0 : ∑ i, u i ^ 3 = m ^ 3)
    (h1 : ∑ i, u i ^ 2 * v i = m ^ 2 * r)
    (h2 : ∑ i, u i * v i ^ 2 = m * r ^ 2) :
    ∀ i, m * v i = r * u i := by
  have hz : ∑ i, u i * (m * v i - r * u i) ^ 2 = 0 := by
    calc
      _ = m ^ 2 * (∑ i, u i * v i ^ 2) -
          2 * m * r * (∑ i, u i ^ 2 * v i) + r ^ 2 * (∑ i, u i ^ 3) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [h0, h1, h2]; ring
  have hn : ∀ i ∈ Finset.univ, 0 ≤ u i * (m * v i - r * u i) ^ 2 := by
    intro i _
    exact mul_nonneg (le_of_lt (hu i)) (sq_nonneg _)
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i)
  have hs : (m * v i - r * u i) ^ 2 = 0 :=
    (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hu i))
  nlinarith [sq_nonneg (m * v i - r * u i)]

theorem quadratic_identity (u v : ℤ) :
    (u ^ 2 + 12*u*v + 6*v^2)^3 =
      (u ^ 2 - 12*u*v + 6*v^2)^3 +
      (u ^ 2 + 12*u*v - 6*v^2)^3 +
      (-u ^ 2 + 12*u*v + 6*v^2)^3 + (12*u*v)^3 := by ring

end FourPositiveCubes


set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace FourPositiveCubes

def exceptions : Finset ℕ :=
  {0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 19, 22, 27, 29, 47, 58, 61, 71}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L7-L12 (via LTS Wiki)
def icb (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) ^ 3 ≤ r then icb r f ((lo + hi) / 2) hi
    else icb r f lo ((lo + hi) / 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L14-L25 (via LTS Wiki)
lemma icb_spec (z : ℕ) : ∀ f lo hi, lo ≤ z → z < hi → hi - lo ≤ f → icb (z ^ 3) f lo hi = z
  | 0, lo, hi, h1, h2, h3 => by omega
  | f + 1, lo, hi, h1, h2, h3 => by
    simp only [icb]
    split_ifs with h4 h5
    · omega
    · have : (lo + hi) / 2 ≤ z := (Nat.pow_le_pow_iff_left (by norm_num)).mp h5
      exact icb_spec z f _ hi this h2 (by omega)
    · have : z < (lo + hi) / 2 := by
        by_contra hc
        exact h5 (Nat.pow_le_pow_left (by omega) 3)
      exact icb_spec z f lo _ h1 this (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L27-L29 (via LTS Wiki)
def cnd (k w x y : ℕ) : Bool :=
  !(decide (w ^ 3 + x ^ 3 + y ^ 3 < k ^ 3)) ||
    decide ((icb (k ^ 3 - (w ^ 3 + x ^ 3 + y ^ 3)) k 0 k) ^ 3 ≠ k ^ 3 - (w ^ 3 + x ^ 3 + y ^ 3))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L31-L32 (via LTS Wiki)
def rowOK (k w : ℕ) : Bool :=
  (List.range' w (k - w)).all fun x => (List.range' x (k - x)).all fun y => cnd k w x y

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L34-L35 (via LTS Wiki)
lemma lt_of_cube_lt {a k : ℕ} (h : a ^ 3 < k ^ 3) : a < k :=
  lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L37-L48 (via LTS Wiki)
lemma sort3 (w x y : ℕ) : ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧
    a ^ 3 + b ^ 3 + c ^ 3 = w ^ 3 + x ^ 3 + y ^ 3 ∧
    (a = w ∨ a = x ∨ a = y) ∧ (b = w ∨ b = x ∨ b = y) ∧ (c = w ∨ c = x ∨ c = y) := by
  rcases le_total w x with h1 | h1 <;> rcases le_total x y with h2 | h2 <;>
    rcases le_total w y with h3 | h3 <;>
    first
    | exact ⟨w, x, y, by omega, by omega, by ring, by simp, by simp, by simp⟩
    | exact ⟨w, y, x, by omega, by omega, by ring, by simp, by simp, by simp⟩
    | exact ⟨x, w, y, by omega, by omega, by ring, by simp, by simp, by simp⟩
    | exact ⟨x, y, w, by omega, by omega, by ring, by simp, by simp, by simp⟩
    | exact ⟨y, w, x, by omega, by omega, by ring, by simp, by simp, by simp⟩
    | exact ⟨y, x, w, by omega, by omega, by ring, by simp, by simp, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L50-L70 (via LTS Wiki)
lemma not_term (k : ℕ) (h : ∀ w, 1 ≤ w → w < k → rowOK k w = true) :
    ¬ IsTerm k := by
  rintro ⟨w, x, y, z, hw, hx, hy, hz, e⟩
  obtain ⟨a, b, c, hab, hbc, hs, ha, hb, hc⟩ := sort3 w x y
  have pw : 0 < w ^ 3 := by positivity
  have px : 0 < x ^ 3 := by positivity
  have py : 0 < y ^ 3 := by positivity
  have pz : 0 < z ^ 3 := by positivity
  have hwk : w < k := lt_of_cube_lt (by omega)
  have hxk : x < k := lt_of_cube_lt (by omega)
  have hyk : y < k := lt_of_cube_lt (by omega)
  have hzk : z < k := lt_of_cube_lt (by omega)
  have ha1 : 1 ≤ a := by omega
  have hck : c < k := by omega
  have := h a ha1 (by omega)
  simp only [rowOK, List.all_eq_true, List.mem_range'_1] at this
  have := this b ⟨hab, by omega⟩ c ⟨hbc, by omega⟩
  have hs' : a ^ 3 + b ^ 3 + c ^ 3 < k ^ 3 := by omega
  have hr : k ^ 3 - (a ^ 3 + b ^ 3 + c ^ 3) = z ^ 3 := by omega
  simp only [cnd, hr, icb_spec z k 0 k (Nat.zero_le _) hzk (by omega)] at this
  simp [hs'] at this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L72-L78 (via LTS Wiki)
lemma okOf {k lo hi : ℕ} (h1 : ∀ w, lo ≤ w → w < hi → rowOK k w = true)
    (h2 : ∀ w, hi ≤ w → w < k → rowOK k w = true) :
    ∀ w, lo ≤ w → w < k → rowOK k w = true := by
  intro w a b
  rcases Nat.lt_or_ge w hi with e | e
  · exact h1 w a e
  · exact h2 w e b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L80-L81 (via LTS Wiki)
lemma ok0 : ∀ w, 1 ≤ w → w < 0 → rowOK 0 w = true := by
  intro w h1 h2; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L83-L84 (via LTS Wiki)
lemma ok1 : ∀ w, 1 ≤ w → w < 1 → rowOK 1 w = true := by
  intro w h1 h2; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L86-L86 (via LTS Wiki)
lemma ok2 : ∀ w, 1 ≤ w → w < 2 → rowOK 2 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L88-L88 (via LTS Wiki)
lemma ok3 : ∀ w, 1 ≤ w → w < 3 → rowOK 3 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L90-L90 (via LTS Wiki)
lemma ok4 : ∀ w, 1 ≤ w → w < 4 → rowOK 4 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L92-L92 (via LTS Wiki)
lemma ok5 : ∀ w, 1 ≤ w → w < 5 → rowOK 5 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L94-L94 (via LTS Wiki)
lemma ok6 : ∀ w, 1 ≤ w → w < 6 → rowOK 6 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L96-L96 (via LTS Wiki)
lemma ok8 : ∀ w, 1 ≤ w → w < 8 → rowOK 8 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L98-L98 (via LTS Wiki)
lemma ok9 : ∀ w, 1 ≤ w → w < 9 → rowOK 9 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L100-L100 (via LTS Wiki)
lemma ok10 : ∀ w, 1 ≤ w → w < 10 → rowOK 10 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L102-L102 (via LTS Wiki)
lemma ok11 : ∀ w, 1 ≤ w → w < 11 → rowOK 11 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L104-L104 (via LTS Wiki)
lemma ok15 : ∀ w, 1 ≤ w → w < 15 → rowOK 15 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L106-L106 (via LTS Wiki)
lemma ok16 : ∀ w, 1 ≤ w → w < 16 → rowOK 16 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L108-L108 (via LTS Wiki)
lemma ok17 : ∀ w, 1 ≤ w → w < 17 → rowOK 17 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L110-L110 (via LTS Wiki)
lemma ok19 : ∀ w, 1 ≤ w → w < 19 → rowOK 19 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L112-L112 (via LTS Wiki)
lemma ok22 : ∀ w, 1 ≤ w → w < 22 → rowOK 22 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L114-L114 (via LTS Wiki)
lemma ok27 : ∀ w, 1 ≤ w → w < 27 → rowOK 27 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L116-L116 (via LTS Wiki)
lemma ok29 : ∀ w, 1 ≤ w → w < 29 → rowOK 29 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L118-L118 (via LTS Wiki)
lemma c47_1 : ∀ w, 1 ≤ w → w < 7 → rowOK 47 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L120-L120 (via LTS Wiki)
lemma c47_7 : ∀ w, 7 ≤ w → w < 15 → rowOK 47 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L122-L122 (via LTS Wiki)
lemma c47_15 : ∀ w, 15 ≤ w → w < 47 → rowOK 47 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L124-L125 (via LTS Wiki)
lemma ok47 : ∀ w, 1 ≤ w → w < 47 → rowOK 47 w = true :=
  okOf c47_1 (okOf c47_7 c47_15)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L127-L127 (via LTS Wiki)
lemma c58_1 : ∀ w, 1 ≤ w → w < 4 → rowOK 58 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L129-L129 (via LTS Wiki)
lemma c58_4 : ∀ w, 4 ≤ w → w < 8 → rowOK 58 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L131-L131 (via LTS Wiki)
lemma c58_8 : ∀ w, 8 ≤ w → w < 13 → rowOK 58 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L133-L133 (via LTS Wiki)
lemma c58_13 : ∀ w, 13 ≤ w → w < 19 → rowOK 58 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L135-L135 (via LTS Wiki)
lemma c58_19 : ∀ w, 19 ≤ w → w < 28 → rowOK 58 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L137-L137 (via LTS Wiki)
lemma c58_28 : ∀ w, 28 ≤ w → w < 58 → rowOK 58 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L139-L140 (via LTS Wiki)
lemma ok58 : ∀ w, 1 ≤ w → w < 58 → rowOK 58 w = true :=
  okOf c58_1 (okOf c58_4 (okOf c58_8 (okOf c58_13 (okOf c58_19 c58_28))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L142-L142 (via LTS Wiki)
lemma c61_1 : ∀ w, 1 ≤ w → w < 4 → rowOK 61 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L144-L144 (via LTS Wiki)
lemma c61_4 : ∀ w, 4 ≤ w → w < 7 → rowOK 61 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L146-L146 (via LTS Wiki)
lemma c61_7 : ∀ w, 7 ≤ w → w < 11 → rowOK 61 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L148-L148 (via LTS Wiki)
lemma c61_11 : ∀ w, 11 ≤ w → w < 16 → rowOK 61 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L150-L150 (via LTS Wiki)
lemma c61_16 : ∀ w, 16 ≤ w → w < 22 → rowOK 61 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L152-L152 (via LTS Wiki)
lemma c61_22 : ∀ w, 22 ≤ w → w < 31 → rowOK 61 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L154-L154 (via LTS Wiki)
lemma c61_31 : ∀ w, 31 ≤ w → w < 61 → rowOK 61 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L156-L157 (via LTS Wiki)
lemma ok61 : ∀ w, 1 ≤ w → w < 61 → rowOK 61 w = true :=
  okOf c61_1 (okOf c61_4 (okOf c61_7 (okOf c61_11 (okOf c61_16 (okOf c61_22 c61_31)))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L159-L159 (via LTS Wiki)
lemma c71_1 : ∀ w, 1 ≤ w → w < 3 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L161-L161 (via LTS Wiki)
lemma c71_3 : ∀ w, 3 ≤ w → w < 5 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L163-L163 (via LTS Wiki)
lemma c71_5 : ∀ w, 5 ≤ w → w < 7 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L165-L165 (via LTS Wiki)
lemma c71_7 : ∀ w, 7 ≤ w → w < 9 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L167-L167 (via LTS Wiki)
lemma c71_9 : ∀ w, 9 ≤ w → w < 12 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L169-L169 (via LTS Wiki)
lemma c71_12 : ∀ w, 12 ≤ w → w < 15 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L171-L171 (via LTS Wiki)
lemma c71_15 : ∀ w, 15 ≤ w → w < 18 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L173-L173 (via LTS Wiki)
lemma c71_18 : ∀ w, 18 ≤ w → w < 22 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L175-L175 (via LTS Wiki)
lemma c71_22 : ∀ w, 22 ≤ w → w < 27 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L177-L177 (via LTS Wiki)
lemma c71_27 : ∀ w, 27 ≤ w → w < 33 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L179-L179 (via LTS Wiki)
lemma c71_33 : ∀ w, 33 ≤ w → w < 43 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L181-L181 (via LTS Wiki)
lemma c71_43 : ∀ w, 43 ≤ w → w < 71 → rowOK 71 w = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L183-L185 (via LTS Wiki)
lemma ok71 : ∀ w, 1 ≤ w → w < 71 → rowOK 71 w = true :=
  okOf c71_1 (okOf c71_3 (okOf c71_5 (okOf c71_7 (okOf c71_9 (okOf c71_12
    (okOf c71_15 (okOf c71_18 (okOf c71_22 (okOf c71_27 (okOf c71_33 c71_43))))))))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H3.lean#L187-L212 (via LTS Wiki)
theorem exceptions_not_terms : ∀ k ∈ exceptions, ¬ IsTerm k := by
  intro k hk
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_term _ ok0
  · exact not_term _ ok1
  · exact not_term _ ok2
  · exact not_term _ ok3
  · exact not_term _ ok4
  · exact not_term _ ok5
  · exact not_term _ ok6
  · exact not_term _ ok8
  · exact not_term _ ok9
  · exact not_term _ ok10
  · exact not_term _ ok11
  · exact not_term _ ok15
  · exact not_term _ ok16
  · exact not_term _ ok17
  · exact not_term _ ok19
  · exact not_term _ ok22
  · exact not_term _ ok27
  · exact not_term _ ok29
  · exact not_term _ ok47
  · exact not_term _ ok58
  · exact not_term _ ok61
  · exact not_term _ ok71

end FourPositiveCubes


set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FourPositiveCubes

private def witnesses0 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (1, 1, 5, 6),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (3, 3, 7, 11),
  (1, 5, 7, 12),
  (2, 2, 10, 12),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (1, 7, 14, 14),
  (0, 0, 0, 0),
  (11, 12, 13, 14),
  (3, 3, 15, 18),
  (0, 0, 0, 0),
  (6, 14, 15, 18),
  (6, 6, 14, 22),
  (7, 9, 9, 24),
  (2, 10, 14, 24),
  (0, 0, 0, 0),
  (2, 4, 13, 27),
  (0, 0, 0, 0),
  (13, 15, 21, 23),
  (9, 13, 17, 28),
  (7, 8, 17, 30),
  (3, 14, 15, 31),
  (11, 13, 24, 28),
  (5, 5, 25, 30),
  (9, 9, 21, 33),
  (6, 16, 28, 29),
  (3, 5, 28, 32),
  (2, 7, 16, 38),
  (22, 24, 26, 28),
  (5, 6, 21, 39),
  (6, 6, 30, 36),
  (15, 28, 29, 31),
  (16, 24, 29, 35),
  (10, 13, 14, 44),
  (12, 28, 30, 36),
  (0, 0, 0, 0),
  (12, 12, 28, 44),
  (1, 1, 24, 47) ]

private def validWitness0 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses0[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (0+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness0 j) := by
  unfold validWitness0
  infer_instance

private theorem witness_valid0 : ∀ j : Fin 50, 0+j.val ∉ exceptions → validWitness0 j.val := by
  decide +kernel

private theorem terms_block0 (k : ℕ) (hlo : 0 ≤ k) (hhi : k < 50)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 0+(k-0)=k := by omega
  have h := witness_valid0 ⟨k-0, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses0[k-0]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses0[k-0]!).1, (witnesses0[k-0]!).2.1,
    (witnesses0[k-0]!).2.2.1, (witnesses0[k-0]!).2.2.2, h⟩

private def witnesses1 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (14, 18, 18, 48),
  (7, 16, 29, 47),
  (4, 20, 28, 48),
  (3, 35, 36, 39),
  (7, 17, 38, 46),
  (7, 12, 34, 50),
  (4, 8, 26, 54),
  (1, 8, 42, 48),
  (0, 0, 0, 0),
  (14, 19, 44, 48),
  (15, 15, 35, 55),
  (0, 0, 0, 0),
  (5, 6, 35, 58),
  (5, 9, 40, 57),
  (8, 15, 49, 52),
  (4, 5, 29, 63),
  (8, 10, 33, 63),
  (7, 17, 43, 60),
  (22, 26, 48, 56),
  (6, 28, 53, 54),
  (10, 10, 50, 60),
  (0, 0, 0, 0),
  (3, 18, 29, 70),
  (21, 23, 52, 61),
  (12, 32, 56, 58),
  (13, 23, 54, 63),
  (6, 10, 56, 64),
  (2, 13, 60, 62),
  (2, 7, 44, 73),
  (7, 25, 47, 72),
  (13, 14, 44, 75),
  (8, 21, 51, 73),
  (10, 12, 42, 78),
  (5, 7, 39, 80),
  (6, 12, 39, 81),
  (4, 4, 54, 77),
  (6, 36, 51, 77),
  (14, 39, 54, 76),
  (22, 24, 35, 85),
  (6, 15, 35, 87),
  (19, 21, 62, 78),
  (13, 13, 65, 78),
  (6, 8, 29, 91),
  (2, 5, 37, 91),
  (13, 27, 60, 84),
  (8, 23, 45, 91),
  (13, 21, 41, 93),
  (3, 16, 63, 87),
  (2, 2, 48, 94),
  (6, 8, 60, 91) ]

private def validWitness1 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses1[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (50+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness1 j) := by
  unfold validWitness1
  infer_instance

private theorem witness_valid1 : ∀ j : Fin 50, 50+j.val ∉ exceptions → validWitness1 j.val := by
  decide +kernel

private theorem terms_block1 (k : ℕ) (hlo : 50 ≤ k) (hhi : k < 100)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 50+(k-50)=k := by omega
  have h := witness_valid1 ⟨k-50, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses1[k-50]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses1[k-50]!).1, (witnesses1[k-50]!).2.1,
    (witnesses1[k-50]!).2.2.1, (witnesses1[k-50]!).2.2.2, h⟩

private def witnesses2 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (28, 36, 36, 96),
  (12, 13, 44, 98),
  (14, 32, 58, 94),
  (5, 19, 79, 84),
  (8, 40, 56, 96),
  (15, 15, 75, 90),
  (7, 9, 81, 87),
  (22, 35, 36, 104),
  (15, 24, 49, 104),
  (14, 16, 61, 102),
  (9, 17, 83, 91),
  (7, 16, 62, 104),
  (8, 16, 52, 108),
  (32, 32, 49, 108),
  (9, 15, 84, 96),
  (15, 21, 52, 111),
  (21, 48, 60, 107),
  (6, 21, 48, 114),
  (28, 38, 88, 96),
  (17, 17, 85, 102),
  (6, 25, 30, 119),
  (7, 7, 35, 120),
  (27, 29, 94, 98),
  (15, 18, 63, 117),
  (10, 12, 70, 116),
  (8, 20, 70, 117),
  (10, 18, 80, 114),
  (27, 37, 63, 120),
  (16, 30, 98, 104),
  (3, 7, 92, 111),
  (8, 10, 58, 126),
  (6, 20, 35, 130),
  (16, 20, 66, 126),
  (19, 19, 95, 114),
  (11, 21, 35, 133),
  (21, 29, 42, 133),
  (21, 33, 75, 127),
  (9, 9, 96, 119),
  (20, 37, 91, 122),
  (14, 40, 75, 130),
  (10, 20, 65, 135),
  (11, 21, 106, 117),
  (7, 9, 85, 131),
  (18, 20, 55, 140),
  (6, 36, 58, 140),
  (13, 56, 57, 139),
  (21, 31, 53, 143),
  (3, 3, 72, 141),
  (7, 17, 72, 142),
  (29, 39, 56, 145) ]

private def validWitness2 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses2[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (100+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness2 j) := by
  unfold validWitness2
  infer_instance

private theorem witness_valid2 : ∀ j : Fin 50, 100+j.val ∉ exceptions → validWitness2 j.val := by
  decide +kernel

private theorem terms_block2 (k : ℕ) (hlo : 100 ≤ k) (hhi : k < 150)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 100+(k-100)=k := by omega
  have h := witness_valid2 ⟨k-100, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses2[k-100]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses2[k-100]!).1, (witnesses2[k-100]!).2.1,
    (witnesses2[k-100]!).2.2.1, (witnesses2[k-100]!).2.2.2, h⟩

private def witnesses3 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (5, 43, 82, 140),
  (12, 25, 49, 149),
  (12, 20, 112, 128),
  (29, 33, 115, 126),
  (4, 26, 120, 124),
  (5, 23, 39, 154),
  (4, 14, 88, 146),
  (6, 21, 40, 156),
  (21, 29, 107, 139),
  (1, 14, 103, 143),
  (26, 28, 88, 150),
  (15, 26, 51, 159),
  (13, 35, 64, 158),
  (1, 1, 54, 161),
  (20, 24, 84, 156),
  (7, 11, 43, 164),
  (10, 14, 78, 160),
  (7, 17, 120, 143),
  (13, 23, 95, 157),
  (7, 18, 69, 165),
  (8, 8, 108, 154),
  (3, 24, 126, 144),
  (15, 28, 114, 153),
  (19, 41, 105, 158),
  (18, 49, 104, 159),
  (5, 10, 81, 169),
  (28, 29, 74, 171),
  (9, 14, 132, 148),
  (12, 30, 70, 174),
  (18, 26, 99, 168),
  (14, 31, 81, 174),
  (37, 40, 105, 167),
  (5, 11, 58, 180),
  (9, 27, 43, 182),
  (12, 16, 58, 182),
  (6, 18, 140, 153),
  (4, 10, 74, 182),
  (8, 55, 133, 159),
  (31, 38, 81, 182),
  (8, 26, 142, 157),
  (15, 25, 140, 160),
  (14, 57, 125, 169),
  (11, 28, 104, 181),
  (1, 31, 144, 161),
  (6, 32, 126, 174),
  (12, 15, 87, 189),
  (4, 4, 96, 188),
  (11, 69, 77, 190),
  (12, 16, 120, 182),
  (7, 74, 118, 180) ]

private def validWitness3 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses3[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (150+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness3 j) := by
  unfold validWitness3
  infer_instance

private theorem witness_valid3 : ∀ j : Fin 50, 150+j.val ∉ exceptions → validWitness3 j.val := by
  decide +kernel

private theorem terms_block3 (k : ℕ) (hlo : 150 ≤ k) (hhi : k < 200)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 150+(k-150)=k := by omega
  have h := witness_valid3 ⟨k-150, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses3[k-150]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses3[k-150]!).1, (witnesses3[k-150]!).2.1,
    (witnesses3[k-150]!).2.2.1, (witnesses3[k-150]!).2.2.2, h⟩

private def witnesses4 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (8, 31, 156, 161),
  (7, 11, 62, 199),
  (24, 26, 88, 196),
  (14, 27, 70, 200),
  (14, 39, 57, 202),
  (6, 32, 133, 184),
  (10, 38, 158, 168),
  (15, 18, 110, 196),
  (14, 45, 163, 166),
  (21, 35, 145, 182),
  (8, 12, 73, 207),
  (4, 6, 51, 210),
  (14, 18, 162, 174),
  (42, 45, 130, 194),
  (18, 30, 133, 195),
  (19, 23, 168, 173),
  (16, 26, 49, 215),
  (1, 2, 52, 216),
  (28, 32, 122, 204),
  (14, 27, 162, 184),
  (18, 34, 166, 182),
  (14, 56, 126, 205),
  (14, 32, 124, 208),
  (7, 42, 42, 222),
  (17, 26, 172, 183),
  (14, 22, 177, 180),
  (7, 38, 46, 225),
  (58, 59, 174, 182),
  (18, 30, 168, 192),
  (21, 26, 76, 226),
  (30, 42, 104, 222),
  (6, 39, 180, 186),
  (4, 43, 140, 213),
  (26, 49, 144, 212),
  (6, 21, 132, 219),
  (2, 10, 147, 214),
  (2, 12, 143, 217),
  (16, 21, 117, 227),
  (4, 12, 139, 221),
  (7, 32, 78, 236),
  (26, 29, 67, 238),
  (9, 28, 94, 236),
  (14, 14, 70, 240),
  (19, 38, 140, 226),
  (4, 13, 56, 243),
  (5, 5, 120, 235),
  (8, 22, 167, 217),
  (7, 8, 174, 214),
  (20, 24, 140, 232),
  (15, 21, 117, 240) ]

private def validWitness4 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses4[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (200+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness4 j) := by
  unfold validWitness4
  infer_instance

private theorem witness_valid4 : ∀ j : Fin 50, 200+j.val ∉ exceptions → validWitness4 j.val := by
  decide +kernel

private theorem terms_block4 (k : ℕ) (hlo : 200 ≤ k) (hhi : k < 250)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 200+(k-200)=k := by omega
  have h := witness_valid4 ⟨k-200, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses4[k-200]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses4[k-200]!).1, (witnesses4[k-200]!).2.1,
    (witnesses4[k-200]!).2.2.1, (witnesses4[k-200]!).2.2.2, h⟩

private def witnesses5 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (7, 12, 177, 216),
  (1, 35, 180, 215),
  (18, 36, 117, 243),
  (9, 12, 91, 249),
  (9, 54, 191, 210),
  (12, 12, 162, 231),
  (6, 30, 175, 225),
  (4, 17, 182, 222),
  (6, 14, 184, 222),
  (9, 9, 150, 241),
  (16, 20, 116, 252),
  (21, 25, 111, 254),
  (31, 33, 70, 260),
  (18, 38, 207, 210),
  (32, 40, 132, 252),
  (13, 42, 207, 213),
  (23, 33, 72, 264),
  (18, 45, 105, 261),
  (7, 9, 186, 234),
  (21, 40, 122, 260),
  (21, 27, 74, 268),
  (5, 7, 195, 232),
  (29, 33, 189, 237),
  (1, 17, 87, 270),
  (18, 18, 192, 238),
  (26, 46, 123, 266),
  (18, 24, 87, 273),
  (16, 21, 60, 276),
  (6, 35, 220, 221),
  (6, 15, 111, 273),
  (30, 31, 121, 272),
  (2, 18, 105, 276),
  (16, 35, 104, 277),
  (19, 22, 188, 252),
  (14, 18, 170, 262),
  (5, 21, 78, 283),
  (6, 37, 196, 251),
  (35, 42, 147, 273),
  (4, 26, 217, 239),
  (33, 39, 217, 240),
  (19, 38, 189, 260),
  (6, 8, 91, 288),
  (9, 13, 147, 279),
  (12, 21, 221, 243),
  (6, 6, 144, 282),
  (25, 75, 84, 291),
  (2, 30, 91, 293),
  (18, 24, 180, 273),
  (10, 14, 225, 247),
  (9, 38, 231, 243) ]

private def validWitness5 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses5[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (250+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness5 j) := by
  unfold validWitness5
  infer_instance

private theorem witness_valid5 : ∀ j : Fin 50, 250+j.val ∉ exceptions → validWitness5 j.val := by
  decide +kernel

private theorem terms_block5 (k : ℕ) (hlo : 250 ≤ k) (hhi : k < 300)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 250+(k-250)=k := by omega
  have h := witness_valid5 ⟨k-250, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses5[k-250]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses5[k-250]!).1, (witnesses5[k-250]!).2.1,
    (witnesses5[k-250]!).2.2.1, (witnesses5[k-250]!).2.2.2, h⟩

private def witnesses6 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (7, 34, 137, 290),
  (13, 18, 177, 279),
  (24, 50, 98, 298),
  (22, 24, 63, 302),
  (21, 27, 178, 282),
  (30, 56, 241, 242),
  (18, 21, 124, 299),
  (7, 19, 65, 306),
  (5, 19, 212, 270),
  (14, 37, 124, 302),
  (9, 22, 119, 304),
  (2, 26, 238, 255),
  (8, 28, 176, 292),
  (42, 52, 162, 297),
  (27, 28, 221, 272),
  (10, 15, 249, 251),
  (13, 18, 242, 259),
  (29, 92, 178, 294),
  (2, 28, 206, 286),
  (14, 34, 127, 312),
  (28, 29, 227, 276),
  (10, 41, 179, 301),
  (4, 13, 206, 291),
  (39, 47, 53, 322),
  (8, 21, 235, 276),
  (20, 25, 145, 315),
  (2, 2, 108, 322),
  (14, 31, 208, 296),
  (36, 49, 54, 327),
  (3, 8, 215, 295),
  (14, 22, 86, 328),
  (14, 16, 99, 328),
  (20, 28, 156, 320),
  (21, 48, 186, 312),
  (14, 34, 240, 286),
  (34, 42, 215, 302),
  (26, 46, 190, 314),
  (13, 43, 252, 281),
  (11, 19, 189, 317),
  (10, 56, 262, 275),
  (16, 16, 216, 308),
  (13, 84, 164, 326),
  (2, 19, 70, 341),
  (7, 7, 168, 329),
  (30, 56, 228, 306),
  (25, 26, 224, 310),
  (6, 7, 169, 332),
  (27, 32, 156, 336),
  (5, 84, 211, 318),
  (38, 69, 121, 343) ]

private def validWitness6 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses6[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (300+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness6 j) := by
  unfold validWitness6
  infer_instance

private theorem witness_valid6 : ∀ j : Fin 50, 300+j.val ∉ exceptions → validWitness6 j.val := by
  decide +kernel

private theorem terms_block6 (k : ℕ) (hlo : 300 ≤ k) (hhi : k < 350)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 300+(k-300)=k := by omega
  have h := witness_valid6 ⟨k-300, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses6[k-300]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses6[k-300]!).1, (witnesses6[k-300]!).2.1,
    (witnesses6[k-300]!).2.2.1, (witnesses6[k-300]!).2.2.2, h⟩

private def witnesses7 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (10, 20, 162, 338),
  (12, 21, 191, 331),
  (55, 58, 273, 284),
  (10, 21, 203, 329),
  (18, 28, 264, 296),
  (2, 52, 147, 346),
  (7, 18, 104, 353),
  (13, 18, 72, 356),
  (1, 49, 267, 299),
  (35, 75, 193, 338),
  (28, 62, 162, 348),
  (44, 55, 109, 357),
  (21, 83, 202, 338),
  (21, 21, 105, 360),
  (4, 21, 210, 339),
  (42, 53, 56, 364),
  (18, 54, 86, 364),
  (24, 71, 94, 364),
  (24, 32, 116, 364),
  (18, 26, 217, 342),
  (12, 36, 280, 306),
  (53, 53, 265, 318),
  (8, 20, 148, 364),
  (14, 27, 169, 361),
  (26, 84, 167, 361),
  (14, 15, 274, 318),
  (19, 21, 244, 338),
  (27, 43, 203, 356),
  (7, 28, 74, 377),
  (4, 4, 150, 371),
  (5, 22, 156, 371),
  (6, 45, 70, 380),
  (22, 27, 261, 336),
  (31, 66, 182, 368),
  (6, 56, 205, 363),
  (1, 1, 96, 383),
  (8, 33, 168, 375),
  (9, 21, 276, 333),
  (16, 63, 166, 377),
  (9, 33, 198, 371),
  (13, 23, 273, 339),
  (7, 38, 202, 372),
  (8, 8, 192, 376),
  (28, 39, 243, 359),
  (2, 19, 210, 373),
  (27, 42, 170, 384),
  (24, 32, 240, 364),
  (21, 74, 208, 376),
  (46, 47, 210, 377),
  (4, 15, 264, 356) ]

private def validWitness7 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses7[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (350+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness7 j) := by
  unfold validWitness7
  infer_instance

private theorem witness_valid7 : ∀ j : Fin 50, 350+j.val ∉ exceptions → validWitness7 j.val := by
  decide +kernel

private theorem terms_block7 (k : ℕ) (hlo : 350 ≤ k) (hhi : k < 400)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 350+(k-350)=k := by omega
  have h := witness_valid7 ⟨k-350, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses7[k-350]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses7[k-350]!).1, (witnesses7[k-350]!).2.1,
    (witnesses7[k-350]!).2.2.1, (witnesses7[k-350]!).2.2.2, h⟩

private def witnesses8 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (16, 62, 312, 322),
  (2, 81, 161, 391),
  (14, 22, 124, 398),
  (11, 25, 252, 367),
  (30, 47, 206, 385),
  (11, 49, 241, 374),
  (11, 37, 124, 402),
  (7, 23, 240, 377),
  (11, 12, 189, 394),
  (10, 41, 169, 399),
  (7, 26, 225, 386),
  (27, 27, 288, 357),
  (13, 43, 185, 399),
  (8, 21, 152, 406),
  (1, 11, 259, 377),
  (14, 37, 319, 339),
  (31, 53, 111, 413),
  (22, 46, 266, 377),
  (33, 55, 308, 352),
  (9, 13, 146, 413),
  (16, 24, 146, 414),
  (10, 21, 193, 407),
  (8, 12, 102, 420),
  (27, 51, 280, 377),
  (12, 39, 154, 417),
  (20, 20, 270, 385),
  (1, 26, 231, 402),
  (22, 27, 253, 395),
  (36, 60, 266, 390),
  (13, 42, 78, 428),
  (13, 27, 268, 392),
  (39, 48, 168, 422),
  (21, 24, 140, 427),
  (10, 57, 320, 364),
  (2, 4, 104, 432),
  (50, 52, 67, 434),
  (25, 30, 103, 434),
  (23, 26, 271, 399),
  (28, 54, 324, 368),
  (34, 63, 66, 438),
  (21, 32, 299, 388),
  (9, 9, 216, 423),
  (14, 25, 120, 439),
  (11, 42, 80, 442),
  (2, 35, 325, 376),
  (30, 75, 175, 435),
  (10, 56, 117, 443),
  (26, 28, 143, 442),
  (6, 25, 351, 360),
  (15, 56, 179, 439) ]

private def validWitness8 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses8[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (400+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness8 j) := by
  unfold validWitness8
  infer_instance

private theorem witness_valid8 : ∀ j : Fin 50, 400+j.val ∉ exceptions → validWitness8 j.val := by
  decide +kernel

private theorem terms_block8 (k : ℕ) (hlo : 400 ≤ k) (hhi : k < 450)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 400+(k-400)=k := by omega
  have h := witness_valid8 ⟨k-400, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses8[k-400]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses8[k-400]!).1, (witnesses8[k-400]!).2.1,
    (witnesses8[k-400]!).2.2.1, (witnesses8[k-400]!).2.2.2, h⟩

private def witnesses9 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (7, 38, 312, 393),
  (55, 66, 231, 429),
  (56, 62, 235, 429),
  (36, 75, 147, 447),
  (52, 56, 67, 453),
  (28, 35, 203, 441),
  (1, 37, 83, 455),
  (21, 43, 242, 433),
  (10, 17, 252, 431),
  (22, 59, 203, 445),
  (30, 40, 145, 455),
  (24, 26, 253, 434),
  (12, 78, 360, 372),
  (49, 51, 132, 459),
  (19, 53, 177, 455),
  (9, 12, 364, 374),
  (52, 98, 288, 424),
  (2, 55, 357, 383),
  (12, 42, 264, 438),
  (4, 24, 125, 466),
  (4, 20, 294, 428),
  (11, 35, 208, 457),
  (4, 24, 286, 434),
  (15, 21, 149, 468),
  (32, 42, 234, 454),
  (26, 67, 202, 462),
  (8, 24, 278, 442),
  (21, 34, 345, 407),
  (14, 64, 156, 472),
  (31, 32, 308, 432),
  (21, 43, 200, 468),
  (4, 7, 237, 461),
  (21, 41, 195, 471),
  (4, 38, 176, 475),
  (28, 28, 140, 480),
  (23, 53, 273, 454),
  (15, 49, 230, 468),
  (16, 42, 151, 482),
  (8, 26, 112, 486),
  (3, 3, 162, 483),
  (2, 10, 129, 487),
  (20, 95, 169, 483),
  (6, 15, 113, 490),
  (25, 54, 203, 481),
  (14, 16, 348, 428),
  (21, 33, 129, 492),
  (13, 49, 327, 443),
  (25, 26, 113, 495),
  (12, 39, 88, 497),
  (14, 67, 312, 454) ]

private def validWitness9 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses9[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (450+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness9 j) := by
  unfold validWitness9
  infer_instance

private theorem witness_valid9 : ∀ j : Fin 50, 450+j.val ∉ exceptions → validWitness9 j.val := by
  decide +kernel

private theorem terms_block9 (k : ℕ) (hlo : 450 ≤ k) (hhi : k < 500)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 450+(k-450)=k := by omega
  have h := witness_valid9 ⟨k-450, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses9[k-450]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses9[k-450]!).1, (witnesses9[k-450]!).2.1,
    (witnesses9[k-450]!).2.2.1, (witnesses9[k-450]!).2.2.2, h⟩

private def witnesses10 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (14, 24, 354, 432),
  (1, 35, 305, 460),
  (2, 70, 360, 430),
  (31, 39, 164, 497),
  (11, 13, 340, 446),
  (9, 21, 91, 504),
  (18, 24, 182, 498),
  (19, 53, 374, 427),
  (20, 25, 319, 462),
  (32, 54, 364, 437),
  (24, 24, 324, 462),
  (5, 33, 361, 442),
  (12, 60, 350, 450),
  (9, 11, 133, 510),
  (8, 34, 364, 444),
  (3, 15, 240, 497),
  (12, 28, 368, 444),
  (60, 61, 224, 502),
  (15, 18, 185, 510),
  (21, 35, 399, 424),
  (32, 40, 232, 504),
  (2, 12, 392, 433),
  (42, 50, 222, 508),
  (6, 88, 259, 500),
  (51, 69, 182, 516),
  (17, 19, 289, 494),
  (36, 76, 414, 420),
  (22, 39, 194, 518),
  (64, 80, 264, 504),
  (17, 22, 312, 490),
  (2, 47, 364, 465),
  (3, 6, 119, 529),
  (5, 19, 382, 456),
  (21, 48, 344, 480),
  (11, 28, 94, 533),
  (52, 56, 279, 508),
  (14, 18, 372, 468),
  (16, 41, 418, 434),
  (13, 35, 396, 454),
  (11, 11, 264, 517),
  (14, 31, 282, 513),
  (37, 46, 117, 539),
  (10, 14, 390, 464),
  (13, 56, 401, 457),
  (58, 66, 378, 474),
  (44, 54, 353, 490),
  (5, 8, 331, 502),
  (43, 57, 420, 447),
  (36, 36, 384, 476),
  (12, 19, 207, 539) ]

private def validWitness10 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses10[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (500+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness10 j) := by
  unfold validWitness10
  infer_instance

private theorem witness_valid10 : ∀ j : Fin 50, 500+j.val ∉ exceptions → validWitness10 j.val := by
  decide +kernel

private theorem terms_block10 (k : ℕ) (hlo : 500 ≤ k) (hhi : k < 550)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 500+(k-500)=k := by omega
  have h := witness_valid10 ⟨k-500, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses10[k-500]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses10[k-500]!).1, (witnesses10[k-500]!).2.1,
    (witnesses10[k-500]!).2.2.1, (witnesses10[k-500]!).2.2.2, h⟩

private def witnesses11 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (30, 84, 195, 541),
  (31, 44, 390, 476),
  (36, 48, 174, 546),
  (1, 18, 418, 458),
  (32, 42, 120, 552),
  (18, 54, 420, 459),
  (19, 53, 252, 538),
  (8, 72, 213, 546),
  (12, 30, 222, 546),
  (24, 28, 239, 544),
  (40, 65, 383, 492),
  (18, 39, 271, 539),
  (4, 36, 210, 552),
  (3, 20, 98, 562),
  (23, 41, 364, 508),
  (14, 61, 138, 562),
  (38, 44, 376, 504),
  (15, 52, 398, 492),
  (28, 36, 340, 524),
  (53, 84, 253, 551),
  (14, 19, 341, 526),
  (2, 13, 375, 511),
  (12, 74, 392, 502),
  (14, 43, 425, 481),
  (3, 27, 345, 529),
  (5, 51, 95, 574),
  (19, 46, 413, 494),
  (53, 55, 154, 573),
  (2, 39, 98, 577),
  (3, 93, 432, 483),
  (38, 76, 378, 520),
  (5, 12, 316, 548),
  (12, 16, 182, 576),
  (7, 26, 246, 568),
  (3, 21, 323, 549),
  (32, 46, 314, 553),
  (15, 17, 370, 532),
  (27, 126, 438, 488),
  (12, 12, 288, 564),
  (7, 9, 445, 488),
  (22, 29, 224, 579),
  (6, 39, 446, 490),
  (4, 60, 182, 586),
  (31, 35, 383, 534),
  (36, 48, 360, 546),
  (24, 29, 397, 529),
  (20, 28, 450, 494),
  (19, 53, 408, 525),
  (12, 67, 294, 573),
  (30, 60, 423, 518) ]

private def validWitness11 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses11[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (550+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness11 j) := by
  unfold validWitness11
  infer_instance

private theorem witness_valid11 : ∀ j : Fin 50, 550+j.val ∉ exceptions → validWitness11 j.val := by
  decide +kernel

private theorem terms_block11 (k : ℕ) (hlo : 550 ≤ k) (hhi : k < 600)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 550+(k-550)=k := by omega
  have h := witness_valid11 ⟨k-550, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses11[k-550]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses11[k-550]!).1, (witnesses11[k-550]!).2.1,
    (witnesses11[k-550]!).2.2.1, (witnesses11[k-550]!).2.2.2, h⟩

private def witnesses12 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (14, 15, 129, 598),
  (1, 52, 98, 600),
  (26, 36, 354, 558),
  (21, 33, 186, 597),
  (33, 46, 127, 602),
  (35, 35, 175, 600),
  (44, 48, 126, 604),
  (29, 55, 234, 595),
  (18, 45, 482, 483),
  (15, 31, 419, 534),
  (22, 47, 100, 609),
  (33, 35, 408, 543),
  (7, 28, 377, 560),
  (21, 21, 270, 595),
  (14, 38, 130, 612),
  (42, 76, 258, 599),
  (10, 38, 424, 540),
  (65, 72, 356, 574),
  (2, 35, 178, 613),
  (14, 19, 330, 586),
  (18, 44, 238, 608),
  (35, 55, 128, 619),
  (19, 44, 469, 516),
  (5, 39, 472, 515),
  (37, 48, 291, 602),
  (12, 22, 105, 624),
  (20, 61, 347, 588),
  (3, 28, 359, 585),
  (54, 56, 442, 544),
  (29, 41, 420, 559),
  (3, 26, 270, 613),
  (37, 39, 363, 588),
  (26, 36, 484, 518),
  (12, 18, 153, 630),
  (6, 67, 165, 630),
  (36, 62, 356, 595),
  (4, 56, 412, 572),
  (13, 13, 312, 611),
  (7, 32, 417, 572),
  (14, 70, 455, 550),
  (56, 58, 454, 552),
  (77, 96, 221, 631),
  (14, 40, 451, 557),
  (70, 84, 371, 598),
  (8, 26, 412, 582),
  (15, 35, 460, 555),
  (4, 13, 315, 620),
  (33, 54, 413, 585),
  (16, 42, 470, 552),
  (13, 75, 470, 553) ]

private def validWitness12 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses12[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (600+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness12 j) := by
  unfold validWitness12
  infer_instance

private theorem witness_valid12 : ∀ j : Fin 50, 600+j.val ∉ exceptions → validWitness12 j.val := by
  decide +kernel

private theorem terms_block12 (k : ℕ) (hlo : 600 ≤ k) (hhi : k < 650)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 600+(k-600)=k := by omega
  have h := witness_valid12 ⟨k-600, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses12[k-600]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses12[k-600]!).1, (witnesses12[k-600]!).2.1,
    (witnesses12[k-600]!).2.2.1, (witnesses12[k-600]!).2.2.2, h⟩

private def witnesses13 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (40, 50, 290, 630),
  (3, 6, 156, 648),
  (4, 4, 216, 644),
  (28, 53, 450, 572),
  (5, 35, 136, 652),
  (21, 44, 247, 643),
  (72, 98, 108, 654),
  (20, 73, 182, 652),
  (6, 16, 430, 590),
  (4, 11, 518, 528),
  (28, 44, 172, 656),
  (26, 30, 157, 658),
  (28, 32, 198, 656),
  (24, 57, 367, 623),
  (40, 56, 312, 640),
  (10, 50, 218, 657),
  (22, 22, 377, 623),
  (12, 91, 288, 648),
  (1, 35, 479, 573),
  (30, 69, 242, 658),
  (18, 70, 425, 607),
  (6, 28, 482, 575),
  (51, 78, 516, 549),
  (21, 64, 533, 535),
  (23, 38, 441, 604),
  (20, 27, 336, 646),
  (10, 37, 534, 539),
  (13, 84, 152, 674),
  (54, 87, 182, 673),
  (14, 39, 304, 658),
  (32, 32, 432, 616),
  (48, 105, 424, 620),
  (7, 11, 439, 615),
  (18, 26, 323, 658),
  (4, 38, 140, 682),
  (45, 45, 480, 595),
  (14, 14, 336, 658),
  (8, 39, 406, 636),
  (1, 70, 239, 678),
  (20, 64, 425, 630),
  (37, 59, 394, 644),
  (26, 42, 400, 643),
  (5, 9, 455, 619),
  (25, 26, 499, 593),
  (15, 26, 385, 652),
  (9, 9, 294, 677),
  (14, 31, 417, 642),
  (48, 58, 513, 588),
  (20, 25, 336, 671),
  (26, 73, 361, 665) ]

private def validWitness13 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses13[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (650+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness13 j) := by
  unfold validWitness13
  infer_instance

private theorem witness_valid13 : ∀ j : Fin 50, 650+j.val ∉ exceptions → validWitness13 j.val := by
  decide +kernel

private theorem terms_block13 (k : ℕ) (hlo : 650 ≤ k) (hhi : k < 700)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 650+(k-650)=k := by omega
  have h := witness_valid13 ⟨k-650, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses13[k-650]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses13[k-650]!).1, (witnesses13[k-650]!).2.1,
    (witnesses13[k-650]!).2.2.1, (witnesses13[k-650]!).2.2.2, h⟩

private def witnesses14 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (20, 40, 324, 676),
  (25, 53, 468, 623),
  (22, 38, 301, 683),
  (11, 28, 507, 601),
  (15, 38, 273, 690),
  (6, 30, 441, 642),
  (7, 17, 546, 574),
  (57, 59, 416, 655),
  (11, 25, 511, 605),
  (37, 61, 504, 611),
  (35, 45, 425, 655),
  (7, 15, 542, 585),
  (14, 36, 208, 706),
  (29, 70, 227, 705),
  (12, 36, 417, 663),
  (2, 22, 115, 714),
  (30, 74, 377, 679),
  (13, 54, 378, 680),
  (19, 65, 315, 697),
  (18, 42, 447, 656),
  (35, 47, 295, 703),
  (37, 89, 426, 667),
  (57, 95, 532, 608),
  (13, 21, 473, 648),
  (16, 63, 572, 577),
  (23, 49, 468, 653),
  (12, 19, 368, 693),
  (4, 45, 385, 689),
  (8, 42, 420, 678),
  (2, 15, 147, 727),
  (18, 91, 477, 654),
  (38, 80, 564, 595),
  (12, 39, 168, 729),
  (34, 73, 231, 725),
  (13, 44, 168, 731),
  (15, 15, 360, 705),
  (9, 52, 114, 735),
  (26, 105, 506, 646),
  (6, 38, 169, 735),
  (34, 44, 336, 715),
  (24, 72, 560, 612),
  (21, 24, 522, 642),
  (13, 58, 534, 635),
  (31, 50, 455, 681),
  (16, 40, 296, 728),
  (28, 57, 458, 682),
  (28, 54, 338, 722),
  (15, 28, 215, 741),
  (76, 79, 377, 714),
  (26, 37, 309, 731) ]

private def validWitness14 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses14[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (700+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness14 j) := by
  unfold validWitness14
  infer_instance

private theorem witness_valid14 : ∀ j : Fin 50, 700+j.val ∉ exceptions → validWitness14 j.val := by
  decide +kernel

private theorem terms_block14 (k : ℕ) (hlo : 700 ≤ k) (hhi : k < 750)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 700+(k-700)=k := by omega
  have h := witness_valid14 ⟨k-700, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses14[k-700]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses14[k-700]!).1, (witnesses14[k-700]!).2.1,
    (witnesses14[k-700]!).2.2.1, (witnesses14[k-700]!).2.2.2, h⟩

private def witnesses15 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (28, 30, 548, 636),
  (1, 1, 150, 749),
  (38, 42, 488, 676),
  (22, 86, 521, 658),
  (14, 36, 433, 703),
  (2, 38, 238, 747),
  (6, 50, 405, 715),
  (7, 77, 592, 609),
  (8, 8, 300, 742),
  (7, 38, 540, 654),
  (10, 44, 312, 742),
  (32, 45, 217, 755),
  (12, 90, 140, 760),
  (3, 11, 598, 613),
  (44, 54, 522, 672),
  (36, 36, 486, 693),
  (41, 84, 391, 730),
  (58, 63, 248, 758),
  (33, 36, 479, 700),
  (3, 85, 105, 768),
  (2, 2, 192, 766),
  (34, 42, 596, 627),
  (16, 66, 336, 750),
  (5, 26, 310, 756),
  (18, 42, 552, 666),
  (19, 105, 499, 698),
  (1, 62, 560, 663),
  (27, 27, 450, 723),
  (23, 31, 121, 777),
  (47, 78, 613, 623),
  (26, 46, 546, 678),
  (21, 72, 426, 736),
  (14, 76, 404, 744),
  (33, 75, 515, 700),
  (16, 16, 384, 752),
  (36, 56, 345, 762),
  (7, 17, 478, 722),
  (6, 28, 586, 659),
  (4, 38, 420, 746),
  (6, 70, 381, 758),
  (47, 73, 438, 742),
  (23, 36, 122, 790),
  (48, 64, 480, 728),
  (1, 4, 348, 770),
  (23, 38, 409, 756),
  (9, 37, 224, 789),
  (41, 88, 279, 784),
  (6, 92, 301, 782),
  (4, 11, 124, 797),
  (49, 113, 630, 637) ]

private def validWitness15 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses15[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (750+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness15 j) := by
  unfold validWitness15
  infer_instance

private theorem witness_valid15 : ∀ j : Fin 50, 750+j.val ∉ exceptions → validWitness15 j.val := by
  decide +kernel

private theorem terms_block15 (k : ℕ) (hlo : 750 ≤ k) (hhi : k < 800)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 750+(k-750)=k := by omega
  have h := witness_valid15 ⟨k-750, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses15[k-750]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses15[k-750]!).1, (witnesses15[k-750]!).2.1,
    (witnesses15[k-750]!).2.2.1, (witnesses15[k-750]!).2.2.2, h⟩

private def witnesses16 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (51, 66, 501, 728),
  (13, 59, 177, 798),
  (38, 106, 519, 721),
  (13, 38, 365, 777),
  (21, 27, 558, 702),
  (22, 29, 124, 804),
  (22, 50, 504, 734),
  (38, 88, 574, 695),
  (60, 94, 412, 770),
  (23, 54, 197, 805),
  (47, 52, 396, 777),
  (49, 89, 492, 745),
  (22, 74, 248, 804),
  (15, 21, 585, 696),
  (14, 46, 480, 754),
  (5, 5, 270, 805),
  (22, 24, 378, 788),
  (7, 17, 360, 793),
  (20, 82, 338, 798),
  (3, 51, 261, 810),
  (8, 37, 411, 784),
  (29, 92, 594, 700),
  (2, 61, 180, 819),
  (14, 15, 460, 772),
  (26, 86, 370, 798),
  (35, 55, 215, 820),
  (16, 42, 304, 812),
  (59, 158, 546, 736),
  (2, 22, 518, 754),
  (43, 55, 272, 819),
  (8, 42, 403, 797),
  (48, 63, 180, 828),
  (4, 27, 538, 749),
  (17, 17, 408, 799),
  (44, 92, 532, 754),
  (35, 85, 600, 715),
  (7, 74, 521, 762),
  (18, 45, 333, 819),
  (18, 26, 292, 826),
  (23, 26, 300, 826),
  (32, 48, 292, 828),
  (4, 42, 458, 793),
  (20, 42, 386, 814),
  (26, 40, 322, 827),
  (16, 24, 204, 840),
  (3, 33, 512, 777),
  (35, 58, 124, 845),
  (49, 49, 245, 840),
  (14, 40, 533, 771),
  (57, 66, 564, 756) ]

private def validWitness16 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses16[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (800+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness16 j) := by
  unfold validWitness16
  infer_instance

private theorem witness_valid16 : ∀ j : Fin 50, 800+j.val ∉ exceptions → validWitness16 j.val := by
  decide +kernel

private theorem terms_block16 (k : ℕ) (hlo : 800 ≤ k) (hhi : k < 850)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 800+(k-800)=k := by omega
  have h := witness_valid16 ⟨k-800, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses16[k-800]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses16[k-800]!).1, (witnesses16[k-800]!).2.1,
    (witnesses16[k-800]!).2.2.1, (witnesses16[k-800]!).2.2.2, h⟩

private def witnesses17 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (40, 40, 540, 770),
  (3, 70, 452, 806),
  (5, 19, 287, 841),
  (75, 91, 536, 775),
  (16, 26, 411, 821),
  (26, 46, 639, 714),
  (28, 30, 129, 855),
  (27, 49, 296, 845),
  (22, 77, 484, 803),
  (3, 54, 546, 778),
  (26, 54, 536, 784),
  (25, 45, 236, 855),
  (78, 96, 336, 844),
  (39, 54, 270, 854),
  (42, 48, 280, 854),
  (49, 51, 454, 821),
  (41, 96, 295, 854),
  (27, 40, 504, 806),
  (4, 8, 208, 864),
  (37, 78, 584, 770),
  (57, 114, 567, 780),
  (47, 70, 205, 867),
  (50, 60, 206, 868),
  (18, 24, 273, 864),
  (20, 39, 664, 721),
  (3, 20, 190, 872),
  (27, 39, 441, 837),
  (28, 58, 414, 845),
  (56, 59, 646, 741),
  (26, 46, 378, 855),
  (42, 64, 598, 776),
  (66, 66, 449, 840),
  (18, 18, 432, 846),
  (19, 35, 253, 876),
  (11, 49, 483, 833),
  (45, 70, 660, 740),
  (22, 84, 160, 884),
  (26, 47, 490, 834),
  (4, 70, 650, 752),
  (5, 52, 625, 771),
  (70, 137, 390, 863),
  (54, 72, 540, 819),
  (7, 69, 365, 871),
  (20, 37, 296, 882),
  (9, 26, 615, 784),
  (12, 38, 478, 847),
  (15, 24, 689, 732),
  (1, 15, 336, 881),
  (21, 43, 336, 882),
  (17, 93, 637, 776) ]

private def validWitness17 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses17[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (850+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness17 j) := by
  unfold validWitness17
  infer_instance

private theorem witness_valid17 : ∀ j : Fin 50, 850+j.val ∉ exceptions → validWitness17 j.val := by
  decide +kernel

private theorem terms_block17 (k : ℕ) (hlo : 850 ≤ k) (hhi : k < 900)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 850+(k-850)=k := by omega
  have h := witness_valid17 ⟨k-850, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses17[k-850]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses17[k-850]!).1, (witnesses17[k-850]!).2.1,
    (witnesses17[k-850]!).2.2.1, (witnesses17[k-850]!).2.2.2, h⟩

private def witnesses18 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (14, 76, 624, 786),
  (19, 37, 504, 845),
  (96, 139, 701, 728),
  (17, 30, 307, 891),
  (12, 63, 256, 897),
  (42, 95, 559, 827),
  (20, 56, 583, 817),
  (16, 63, 375, 885),
  (21, 42, 584, 819),
  (14, 68, 229, 904),
  (3, 4, 460, 869),
  (18, 38, 270, 903),
  (2, 74, 166, 910),
  (55, 77, 429, 880),
  (42, 86, 484, 866),
  (27, 74, 430, 882),
  (20, 34, 504, 862),
  (16, 81, 353, 899),
  (18, 29, 196, 915),
  (31, 50, 282, 910),
  (20, 65, 511, 864),
  (21, 57, 195, 918),
  (7, 48, 620, 817),
  (14, 48, 283, 914),
  (15, 57, 636, 810),
  (24, 79, 581, 841),
  (14, 111, 676, 785),
  (42, 111, 372, 906),
  (37, 67, 546, 860),
  (16, 89, 230, 924),
  (18, 24, 728, 748),
  (19, 19, 456, 893),
  (14, 111, 561, 858),
  (37, 59, 133, 932),
  (54, 105, 447, 898),
  (44, 44, 594, 847),
  (33, 42, 136, 935),
  (7, 17, 346, 921),
  (13, 14, 686, 795),
  (6, 36, 434, 907),
  (21, 22, 138, 939),
  (26, 61, 504, 890),
  (27, 51, 611, 847),
  (12, 124, 679, 806),
  (8, 48, 572, 868),
  (30, 45, 747, 753),
  (11, 13, 252, 940),
  (100, 107, 678, 812),
  (13, 56, 136, 947),
  (37, 54, 742, 764) ]

private def validWitness18 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses18[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (900+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness18 j) := by
  unfold validWitness18
  infer_instance

private theorem witness_valid18 : ∀ j : Fin 50, 900+j.val ∉ exceptions → validWitness18 j.val := by
  decide +kernel

private theorem terms_block18 (k : ℕ) (hlo : 900 ≤ k) (hhi : k < 950)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 900+(k-900)=k := by omega
  have h := witness_valid18 ⟨k-900, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses18[k-900]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses18[k-900]!).1, (witnesses18[k-900]!).2.1,
    (witnesses18[k-900]!).2.2.1, (witnesses18[k-900]!).2.2.2, h⟩

private def witnesses19 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (3, 77, 131, 949),
  (7, 29, 139, 950),
  (16, 48, 556, 884),
  (4, 26, 660, 833),
  (42, 68, 690, 814),
  (35, 64, 370, 936),
  (2, 27, 525, 900),
  (20, 79, 741, 777),
  (62, 64, 616, 864),
  (15, 26, 583, 881),
  (53, 67, 278, 952),
  (28, 65, 384, 940),
  (8, 14, 474, 922),
  (5, 64, 301, 953),
  (31, 41, 735, 793),
  (5, 36, 140, 964),
  (12, 39, 618, 873),
  (36, 39, 643, 861),
  (56, 56, 280, 960),
  (46, 52, 476, 929),
  (14, 34, 387, 949),
  (6, 64, 626, 875),
  (24, 63, 705, 828),
  (43, 62, 499, 927),
  (32, 84, 302, 964),
  (15, 44, 622, 882),
  (16, 52, 224, 972),
  (39, 41, 406, 953),
  (6, 6, 324, 966),
  (7, 15, 741, 810),
  (4, 20, 258, 974),
  (9, 13, 396, 959),
  (13, 84, 323, 970),
  (2, 6, 742, 815),
  (12, 30, 226, 980),
  (18, 70, 769, 794),
  (14, 54, 243, 981),
  (9, 24, 645, 885),
  (28, 32, 696, 856),
  (21, 89, 660, 879),
  (3, 35, 579, 919),
  (15, 49, 538, 935),
  (21, 38, 227, 988),
  (17, 24, 387, 973),
  (31, 36, 705, 858),
  (11, 30, 614, 910),
  (26, 51, 469, 960),
  (28, 125, 741, 835),
  (32, 91, 173, 996),
  (26, 63, 501, 955) ]

private def validWitness19 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses19[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (950+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness19 j) := by
  unfold validWitness19
  infer_instance

private theorem witness_valid19 : ∀ j : Fin 50, 950+j.val ∉ exceptions → validWitness19 j.val := by
  decide +kernel

private theorem terms_block19 (k : ℕ) (hlo : 950 ≤ k) (hhi : k < 1000)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 950+(k-950)=k := by omega
  have h := witness_valid19 ⟨k-950, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses19[k-950]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses19[k-950]!).1, (witnesses19[k-950]!).2.1,
    (witnesses19[k-950]!).2.2.1, (witnesses19[k-950]!).2.2.2, h⟩

private def witnesses20 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (24, 25, 559, 938),
  (40, 57, 206, 998),
  (2, 70, 610, 920),
  (26, 28, 499, 960),
  (39, 42, 320, 993),
  (35, 55, 310, 995),
  (62, 78, 328, 994),
  (34, 75, 329, 995),
  (22, 26, 680, 892),
  (28, 57, 276, 1002),
  (18, 42, 182, 1008),
  (1, 105, 657, 908),
  (36, 48, 364, 996),
  (13, 35, 290, 1005),
  (35, 37, 290, 1006),
  (7, 63, 753, 852),
  (40, 50, 638, 924),
  (58, 95, 447, 987),
  (64, 108, 728, 874),
  (74, 92, 579, 952),
  (13, 56, 526, 971),
  (28, 45, 698, 898),
  (10, 66, 722, 884),
  (19, 39, 765, 854),
  (24, 120, 700, 900),
  (14, 74, 460, 993),
  (18, 22, 266, 1020),
  (27, 30, 280, 1020),
  (16, 68, 728, 888),
  (13, 23, 633, 942),
  (6, 30, 480, 994),
  (54, 78, 303, 1022),
  (4, 31, 458, 1001),
  (4, 4, 294, 1025),
  (120, 122, 448, 1004),
  (24, 44, 294, 1027),
  (30, 36, 370, 1020),
  (2, 105, 227, 1033),
  (18, 21, 507, 996),
  (8, 139, 217, 1035),
  (42, 62, 211, 1037),
  (81, 96, 468, 1008),
  (4, 24, 784, 866),
  (15, 59, 625, 962),
  (80, 93, 291, 1036),
  (16, 21, 308, 1036),
  (56, 111, 537, 996),
  (4, 35, 401, 1027),
  (63, 104, 640, 961),
  (105, 122, 804, 858) ]

private def validWitness20 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses20[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1000+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness20 j) := by
  unfold validWitness20
  infer_instance

private theorem witness_valid20 : ∀ j : Fin 50, 1000+j.val ∉ exceptions → validWitness20 j.val := by
  decide +kernel

private theorem terms_block20 (k : ℕ) (hlo : 1000 ≤ k) (hhi : k < 1050)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1000+(k-1000)=k := by omega
  have h := witness_valid20 ⟨k-1000, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses20[k-1000]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses20[k-1000]!).1, (witnesses20[k-1000]!).2.1,
    (witnesses20[k-1000]!).2.2.1, (witnesses20[k-1000]!).2.2.2, h⟩

private def witnesses21 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (9, 38, 792, 871),
  (42, 51, 702, 934),
  (13, 44, 459, 1022),
  (14, 20, 790, 877),
  (44, 78, 388, 1036),
  (20, 30, 255, 1050),
  (3, 92, 637, 972),
  (41, 54, 214, 1054),
  (34, 44, 624, 980),
  (30, 59, 310, 1050),
  (4, 94, 728, 930),
  (32, 32, 588, 997),
  (6, 12, 238, 1058),
  (10, 66, 351, 1050),
  (10, 38, 764, 912),
  (41, 57, 672, 967),
  (29, 43, 238, 1062),
  (38, 163, 180, 1064),
  (21, 54, 312, 1059),
  (13, 70, 783, 905),
  (26, 99, 405, 1050),
  (39, 54, 216, 1068),
  (28, 36, 744, 936),
  (44, 84, 497, 1036),
  (35, 45, 217, 1071),
  (4, 60, 371, 1060),
  (26, 70, 792, 908),
  (13, 168, 828, 878),
  (22, 22, 528, 1034),
  (14, 17, 589, 1017),
  (1, 26, 191, 1078),
  (34, 38, 784, 921),
  (47, 57, 217, 1079),
  (2, 70, 859, 860),
  (20, 28, 780, 928),
  (5, 10, 260, 1080),
  (21, 32, 411, 1066),
  (85, 124, 455, 1059),
  (27, 75, 315, 1079),
  (63, 63, 315, 1080),
  (39, 83, 787, 931),
  (26, 33, 277, 1085),
  (10, 16, 662, 1004),
  (34, 67, 819, 911),
  (11, 42, 152, 1093),
  (25, 31, 719, 980),
  (72, 72, 768, 952),
  (23, 76, 413, 1077),
  (24, 38, 414, 1078),
  (23, 24, 625, 1027) ]

private def validWitness21 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses21[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1050+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness21 j) := by
  unfold validWitness21
  infer_instance

private theorem witness_valid21 : ∀ j : Fin 50, 1050+j.val ∉ exceptions → validWitness21 j.val := by
  decide +kernel

private theorem terms_block21 (k : ℕ) (hlo : 1050 ≤ k) (hhi : k < 1100)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1050+(k-1050)=k := by omega
  have h := witness_valid21 ⟨k-1050, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses21[k-1050]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses21[k-1050]!).1, (witnesses21[k-1050]!).2.1,
    (witnesses21[k-1050]!).2.2.1, (witnesses21[k-1050]!).2.2.2, h⟩

private def witnesses22 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (29, 48, 483, 1068),
  (5, 9, 319, 1092),
  (63, 87, 445, 1077),
  (32, 35, 717, 991),
  (48, 71, 721, 990),
  (14, 25, 222, 1102),
  (2, 36, 836, 916),
  (28, 78, 147, 1106),
  (20, 37, 736, 987),
  (14, 29, 787, 957),
  (17, 21, 879, 883),
  (26, 31, 154, 1110),
  (38, 106, 504, 1076),
  (7, 98, 721, 1001),
  (21, 43, 605, 1051),
  (22, 48, 683, 1022),
  (21, 48, 563, 1066),
  (16, 29, 462, 1090),
  (12, 29, 784, 971),
  (42, 81, 507, 1083),
  (22, 61, 822, 947),
  (47, 60, 245, 1117),
  (1, 27, 323, 1113),
  (1, 63, 586, 1067),
  (8, 72, 420, 1104),
  (42, 45, 822, 954),
  (18, 26, 853, 931),
  (8, 8, 894, 895),
  (3, 15, 665, 1045),
  (114, 122, 634, 1057),
  (17, 63, 782, 988),
  (35, 38, 589, 1075),
  (48, 67, 728, 1021),
  (35, 39, 538, 1091),
  (21, 84, 222, 1131),
  (28, 87, 652, 1058),
  (14, 41, 156, 1135),
  (12, 12, 450, 1113),
  (49, 95, 472, 1110),
  (27, 104, 140, 1138),
  (28, 38, 682, 1052),
  (7, 7, 378, 1127),
  (4, 26, 750, 1022),
  (42, 85, 761, 1017),
  (3, 37, 227, 1141),
  (16, 122, 494, 1113),
  (24, 33, 350, 1135),
  (63, 67, 542, 1105),
  (5, 18, 158, 1147),
  (13, 22, 158, 1148) ]

private def validWitness22 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses22[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1100+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness22 j) := by
  unfold validWitness22
  infer_instance

private theorem witness_valid22 : ∀ j : Fin 50, 1100+j.val ∉ exceptions → validWitness22 j.val := by
  decide +kernel

private theorem terms_block22 (k : ℕ) (hlo : 1100 ≤ k) (hhi : k < 1150)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1100+(k-1100)=k := by omega
  have h := witness_valid22 ⟨k-1100, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses22[k-1100]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses22[k-1100]!).1, (witnesses22[k-1100]!).2.1,
    (witnesses22[k-1100]!).2.2.1, (witnesses22[k-1100]!).2.2.2, h⟩

private def witnesses23 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (49, 90, 359, 1138),
  (20, 39, 556, 1106),
  (38, 92, 826, 988),
  (7, 55, 780, 1019),
  (2, 3, 509, 1120),
  (3, 3, 288, 1149),
  (22, 50, 157, 1155),
  (57, 81, 194, 1155),
  (42, 79, 537, 1118),
  (39, 84, 558, 1114),
  (54, 78, 269, 1155),
  (6, 42, 353, 1150),
  (10, 24, 632, 1096),
  (56, 99, 361, 1151),
  (24, 32, 364, 1152),
  (21, 104, 730, 1060),
  (14, 52, 492, 1136),
  (6, 13, 891, 959),
  (6, 42, 646, 1098),
  (41, 78, 764, 1048),
  (21, 67, 905, 951),
  (49, 138, 683, 1087),
  (7, 17, 801, 1031),
  (21, 64, 332, 1164),
  (62, 91, 330, 1165),
  (10, 50, 735, 1070),
  (24, 24, 576, 1128),
  (13, 28, 921, 947),
  (14, 18, 890, 976),
  (84, 117, 729, 1077),
  (32, 52, 231, 1177),
  (18, 80, 581, 1132),
  (14, 31, 876, 993),
  (31, 40, 428, 1164),
  (15, 49, 368, 1172),
  (46, 75, 777, 1061),
  (13, 35, 256, 1182),
  (76, 99, 224, 1184),
  (29, 40, 203, 1186),
  (91, 97, 137, 1188),
  (9, 55, 422, 1172),
  (39, 92, 700, 1104),
  (40, 56, 900, 988),
  (51, 83, 931, 962),
  (35, 86, 589, 1144),
  (55, 63, 653, 1126),
  (21, 67, 635, 1133),
  (12, 45, 792, 1068),
  (38, 49, 310, 1191),
  (16, 23, 546, 1160) ]

private def validWitness23 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses23[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1150+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness23 j) := by
  unfold validWitness23
  infer_instance

private theorem witness_valid23 : ∀ j : Fin 50, 1150+j.val ∉ exceptions → validWitness23 j.val := by
  decide +kernel

private theorem terms_block23 (k : ℕ) (hlo : 1150 ≤ k) (hhi : k < 1200)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1150+(k-1150)=k := by omega
  have h := witness_valid23 ⟨k-1150, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses23[k-1150]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses23[k-1150]!).1, (witnesses23[k-1150]!).2.1,
    (witnesses23[k-1150]!).2.2.1, (witnesses23[k-1150]!).2.2.2, h⟩

private def witnesses24 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (28, 30, 258, 1196),
  (18, 26, 820, 1057),
  (26, 43, 278, 1197),
  (27, 68, 912, 994),
  (46, 47, 234, 1201),
  (45, 140, 470, 1180),
  (14, 18, 279, 1201),
  (63, 91, 798, 1077),
  (54, 84, 639, 1145),
  (34, 41, 259, 1205),
  (70, 70, 350, 1200),
  (39, 42, 903, 1013),
  (5, 58, 259, 1208),
  (79, 168, 849, 1053),
  (58, 110, 468, 1190),
  (31, 37, 260, 1211),
  (26, 36, 931, 997),
  (54, 87, 893, 1029),
  (30, 62, 838, 1068),
  (37, 61, 609, 1166),
  (21, 32, 683, 1144),
  (21, 69, 720, 1131),
  (12, 43, 261, 1218),
  (17, 36, 721, 1133),
  (11, 42, 549, 1186),
  (25, 25, 600, 1175),
  (42, 42, 540, 1190),
  (3, 8, 406, 1212),
  (28, 76, 260, 1224),
  (14, 32, 165, 1228),
  (21, 78, 675, 1158),
  (49, 54, 569, 1189),
  (23, 33, 356, 1222),
  (81, 81, 864, 1071),
  (8, 49, 871, 1068),
  (35, 40, 870, 1070),
  (23, 56, 538, 1201),
  (21, 40, 523, 1205),
  (28, 38, 660, 1172),
  (8, 22, 332, 1231),
  (16, 35, 477, 1216),
  (23, 49, 332, 1233),
  (3, 33, 777, 1131),
  (9, 74, 301, 1237),
  (38, 88, 938, 1032),
  (53, 76, 749, 1147),
  (2, 43, 166, 1245),
  (7, 36, 962, 1016),
  (7, 29, 967, 1013),
  (40, 76, 161, 1248) ]

private def validWitness24 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses24[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1200+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness24 j) := by
  unfold validWitness24
  infer_instance

private theorem witness_valid24 : ∀ j : Fin 50, 1200+j.val ∉ exceptions → validWitness24 j.val := by
  decide +kernel

private theorem terms_block24 (k : ℕ) (hlo : 1200 ≤ k) (hhi : k < 1250)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1200+(k-1200)=k := by omega
  have h := witness_valid24 ⟨k-1200, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses24[k-1200]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses24[k-1200]!).1, (witnesses24[k-1200]!).2.1,
    (witnesses24[k-1200]!).2.2.1, (witnesses24[k-1200]!).2.2.2, h⟩

private def witnesses25 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (24, 44, 210, 1248),
  (42, 118, 611, 1200),
  (3, 91, 283, 1247),
  (20, 36, 816, 1125),
  (6, 56, 718, 1170),
  (31, 36, 987, 1005),
  (6, 77, 467, 1234),
  (27, 39, 438, 1239),
  (5, 19, 750, 1162),
  (28, 152, 339, 1250),
  (6, 52, 540, 1226),
  (53, 90, 658, 1198),
  (74, 78, 726, 1176),
  (13, 14, 483, 1239),
  (12, 71, 889, 1096),
  (45, 60, 455, 1245),
  (24, 36, 306, 1260),
  (8, 40, 243, 1264),
  (39, 98, 841, 1130),
  (5, 7, 169, 1268),
  (13, 35, 268, 1266),
  (47, 65, 903, 1096),
  (8, 112, 824, 1144),
  (7, 37, 549, 1238),
  (26, 26, 624, 1222),
  (60, 60, 810, 1155),
  (22, 43, 213, 1274),
  (69, 71, 266, 1273),
  (3, 78, 693, 1206),
  (31, 39, 308, 1273),
  (112, 116, 908, 1104),
  (9, 41, 967, 1062),
  (28, 81, 652, 1223),
  (62, 114, 694, 1211),
  (7, 71, 377, 1273),
  (20, 85, 910, 1110),
  (45, 62, 819, 1164),
  (6, 7, 803, 1173),
  (6, 39, 640, 1233),
  (62, 65, 694, 1218),
  (7, 49, 476, 1268),
  (49, 83, 268, 1287),
  (8, 26, 630, 1240),
  (13, 21, 171, 1292),
  (61, 76, 896, 1131),
  (38, 39, 170, 1294),
  (63, 72, 420, 1281),
  (1, 1, 216, 1295),
  (42, 65, 927, 1116),
  (2, 91, 914, 1126) ]

private def validWitness25 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses25[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1250+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness25 j) := by
  unfold validWitness25
  infer_instance

private theorem witness_valid25 : ∀ j : Fin 50, 1250+j.val ∉ exceptions → validWitness25 j.val := by
  decide +kernel

private theorem terms_block25 (k : ℕ) (hlo : 1250 ≤ k) (hhi : k < 1300)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1250+(k-1250)=k := by omega
  have h := witness_valid25 ⟨k-1250, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses25[k-1250]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses25[k-1250]!).1, (witnesses25[k-1250]!).2.1,
    (witnesses25[k-1250]!).2.2.1, (witnesses25[k-1250]!).2.2.2, h⟩

private def witnesses26 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (82, 85, 1020, 1043),
  (32, 133, 234, 1298),
  (6, 12, 312, 1296),
  (2, 108, 511, 1276),
  (8, 8, 432, 1288),
  (105, 125, 555, 1270),
  (1, 63, 432, 1290),
  (38, 91, 440, 1290),
  (14, 31, 890, 1153),
  (43, 65, 913, 1140),
  (17, 42, 676, 1247),
  (28, 39, 852, 1178),
  (32, 49, 502, 1287),
  (14, 34, 249, 1310),
  (21, 55, 171, 1313),
  (21, 27, 586, 1275),
  (12, 32, 860, 1180),
  (21, 74, 313, 1311),
  (8, 22, 1036, 1056),
  (2, 143, 616, 1272),
  (49, 72, 887, 1170),
  (6, 12, 673, 1260),
  (52, 60, 314, 1316),
  (27, 27, 648, 1269),
  (39, 40, 518, 1297),
  (26, 53, 688, 1260),
  (42, 75, 360, 1317),
  (111, 112, 324, 1320),
  (31, 35, 771, 1235),
  (33, 126, 240, 1326),
  (34, 57, 962, 1135),
  (77, 77, 385, 1320),
  (13, 32, 651, 1278),
  (21, 28, 670, 1274),
  (44, 121, 719, 1260),
  (88, 119, 888, 1188),
  (31, 49, 806, 1230),
  (5, 37, 879, 1196),
  (66, 119, 681, 1276),
  (43, 79, 668, 1281),
  (8, 42, 481, 1319),
  (78, 84, 429, 1326),
  (12, 56, 964, 1150),
  (14, 96, 928, 1175),
  (18, 75, 1053, 1080),
  (65, 84, 541, 1315),
  (56, 86, 997, 1131),
  (45, 168, 537, 1317),
  (46, 76, 882, 1208),
  (4, 77, 906, 1196) ]

private def validWitness26 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses26[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1300+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness26 j) := by
  unfold validWitness26
  infer_instance

private theorem witness_valid26 : ∀ j : Fin 50, 1300+j.val ∉ exceptions → validWitness26 j.val := by
  decide +kernel

private theorem terms_block26 (k : ℕ) (hlo : 1300 ≤ k) (hhi : k < 1350)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1300+(k-1300)=k := by omega
  have h := witness_valid26 ⟨k-1300, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses26[k-1300]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses26[k-1300]!).1, (witnesses26[k-1300]!).2.1,
    (witnesses26[k-1300]!).2.2.1, (witnesses26[k-1300]!).2.2.2, h⟩

private def witnesses27 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (9, 52, 336, 1343),
  (35, 49, 402, 1339),
  (35, 49, 669, 1295),
  (25, 38, 366, 1344),
  (33, 85, 251, 1351),
  (25, 35, 975, 1160),
  (17, 78, 300, 1351),
  (42, 61, 1074, 1080),
  (19, 44, 557, 1326),
  (98, 111, 795, 1261),
  (10, 51, 574, 1325),
  (62, 183, 1027, 1127),
  (5, 91, 218, 1360),
  (23, 40, 957, 1183),
  (14, 22, 878, 1230),
  (15, 24, 601, 1325),
  (36, 52, 646, 1316),
  (36, 36, 726, 1295),
  (21, 54, 542, 1339),
  (52, 72, 868, 1241),
  (11, 90, 693, 1308),
  (19, 71, 780, 1281),
  (28, 28, 672, 1316),
  (12, 36, 725, 1302),
  (21, 48, 578, 1339),
  (35, 73, 531, 1348),
  (63, 65, 1084, 1100),
  (26, 70, 970, 1193),
  (16, 42, 257, 1375),
  (32, 75, 383, 1369),
  (18, 26, 721, 1311),
  (29, 133, 936, 1219),
  (52, 84, 800, 1286),
  (7, 62, 506, 1360),
  (10, 18, 910, 1238),
  (13, 50, 791, 1293),
  (14, 39, 553, 1356),
  (36, 51, 1032, 1162),
  (30, 52, 770, 1304),
  (60, 80, 514, 1365),
  (18, 18, 588, 1354),
  (5, 21, 373, 1382),
  (28, 62, 834, 1284),
  (10, 43, 891, 1259),
  (17, 46, 359, 1386),
  (27, 36, 1092, 1122),
  (10, 21, 180, 1395),
  (72, 249, 551, 1365),
  (13, 59, 756, 1320),
  (28, 55, 344, 1392) ]

private def validWitness27 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses27[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1350+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness27 j) := by
  unfold validWitness27
  infer_instance

private theorem witness_valid27 : ∀ j : Fin 50, 1350+j.val ∉ exceptions → validWitness27 j.val := by
  decide +kernel

private theorem terms_block27 (k : ℕ) (hlo : 1350 ≤ k) (hhi : k < 1400)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1350+(k-1350)=k := by omega
  have h := witness_valid27 ⟨k-1350, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses27[k-1350]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses27[k-1350]!).1, (witnesses27[k-1350]!).2.1,
    (witnesses27[k-1350]!).2.2.1, (witnesses27[k-1350]!).2.2.2, h⟩

private def witnesses28 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (48, 69, 858, 1283),
  (1, 42, 800, 1308),
  (58, 91, 1100, 1125),
  (98, 139, 788, 1314),
  (44, 76, 602, 1366),
  (10, 90, 525, 1380),
  (22, 56, 1014, 1202),
  (13, 59, 695, 1348),
  (30, 76, 546, 1380),
  (39, 46, 1007, 1211),
  (12, 60, 882, 1284),
  (19, 84, 638, 1366),
  (14, 34, 1092, 1148),
  (24, 104, 742, 1341),
  (27, 37, 456, 1398),
  (95, 110, 940, 1260),
  (22, 50, 1022, 1210),
  (15, 76, 769, 1337),
  (11, 62, 645, 1372),
  (10, 19, 182, 1418),
  (44, 49, 1084, 1167),
  (29, 29, 696, 1363),
  (11, 30, 1116, 1141),
  (28, 39, 814, 1328),
  (28, 72, 416, 1412),
  (9, 105, 743, 1354),
  (38, 79, 378, 1417),
  (90, 113, 325, 1421),
  (19, 32, 365, 1420),
  (1, 107, 934, 1281),
  (4, 44, 230, 1428),
  (35, 43, 1118, 1153),
  (21, 43, 736, 1364),
  (14, 129, 806, 1342),
  (7, 33, 183, 1433),
  (39, 93, 600, 1399),
  (86, 117, 158, 1435),
  (28, 53, 720, 1374),
  (36, 84, 894, 1312),
  (14, 86, 988, 1263),
  (70, 94, 590, 1406),
  (49, 52, 638, 1398),
  (10, 65, 264, 1439),
  (12, 21, 711, 1383),
  (78, 85, 643, 1400),
  (47, 78, 395, 1435),
  (26, 42, 946, 1296),
  (60, 115, 1095, 1197),
  (35, 111, 887, 1327),
  (13, 37, 1124, 1175) ]

private def validWitness28 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses28[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1400+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness28 j) := by
  unfold validWitness28
  infer_instance

private theorem witness_valid28 : ∀ j : Fin 50, 1400+j.val ∉ exceptions → validWitness28 j.val := by
  decide +kernel

private theorem terms_block28 (k : ℕ) (hlo : 1400 ≤ k) (hhi : k < 1450)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1400+(k-1400)=k := by omega
  have h := witness_valid28 ⟨k-1400, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses28[k-1400]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses28[k-1400]!).1, (witnesses28[k-1400]!).2.1,
    (witnesses28[k-1400]!).2.2.1, (witnesses28[k-1400]!).2.2.2, h⟩

private def witnesses29 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (25, 36, 266, 1447),
  (51, 116, 784, 1370),
  (24, 38, 736, 1386),
  (47, 91, 1059, 1234),
  (7, 26, 233, 1452),
  (30, 40, 455, 1440),
  (4, 16, 411, 1445),
  (8, 63, 293, 1453),
  (4, 30, 294, 1454),
  (112, 114, 307, 1454),
  (45, 65, 735, 1395),
  (31, 89, 1157, 1162),
  (61, 157, 1127, 1191),
  (67, 107, 705, 1406),
  (24, 78, 336, 1458),
  (60, 105, 1105, 1215),
  (14, 89, 744, 1399),
  (9, 9, 486, 1449),
  (26, 88, 336, 1462),
  (29, 69, 840, 1371),
  (6, 30, 387, 1461),
  (29, 63, 859, 1366),
  (28, 74, 267, 1469),
  (71, 84, 447, 1459),
  (91, 137, 915, 1345),
  (77, 118, 587, 1443),
  (18, 45, 339, 1470),
  (28, 42, 357, 1470),
  (68, 88, 672, 1430),
  (9, 119, 1159, 1188),
  (54, 103, 1169, 1180),
  (42, 84, 590, 1449),
  (42, 48, 1044, 1284),
  (13, 83, 840, 1387),
  (26, 116, 1068, 1270),
  (31, 39, 788, 1407),
  (62, 100, 910, 1362),
  (84, 143, 146, 1486),
  (32, 80, 592, 1456),
  (31, 48, 1071, 1275),
  (50, 70, 1125, 1235),
  (75, 78, 339, 1485),
  (67, 72, 532, 1469),
  (78, 125, 1038, 1302),
  (30, 56, 430, 1482),
  (32, 63, 562, 1468),
  (23, 28, 1098, 1265),
  (26, 54, 924, 1369),
  (52, 74, 618, 1462),
  (8, 89, 835, 1407) ]

private def validWitness29 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses29[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1450+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness29 j) := by
  unfold validWitness29
  infer_instance

private theorem witness_valid29 : ∀ j : Fin 50, 1450+j.val ∉ exceptions → validWitness29 j.val := by
  decide +kernel

private theorem terms_block29 (k : ℕ) (hlo : 1450 ≤ k) (hhi : k < 1500)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1450+(k-1450)=k := by omega
  have h := witness_valid29 ⟨k-1450, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses29[k-1450]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses29[k-1450]!).1, (witnesses29[k-1450]!).2.1,
    (witnesses29[k-1450]!).2.2.1, (witnesses29[k-1450]!).2.2.2, h⟩

private def witnesses30 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (56, 60, 1096, 1272),
  (22, 47, 651, 1459),
  (2, 2, 300, 1498),
  (3, 105, 915, 1380),
  (13, 22, 1028, 1323),
  (7, 27, 1190, 1199),
  (39, 62, 1164, 1225),
  (99, 99, 1056, 1309),
  (28, 72, 866, 1406),
  (64, 119, 227, 1507),
  (25, 48, 559, 1484),
  (57, 168, 629, 1473),
  (33, 39, 1020, 1338),
  (28, 55, 611, 1479),
  (39, 81, 236, 1512),
  (32, 55, 301, 1511),
  (16, 16, 600, 1484),
  (5, 42, 618, 1482),
  (33, 71, 1144, 1260),
  (7, 14, 364, 1512),
  (37, 66, 770, 1451),
  (48, 88, 945, 1388),
  (19, 69, 686, 1474),
  (28, 155, 936, 1394),
  (25, 38, 903, 1410),
  (13, 84, 1070, 1324),
  (6, 22, 1196, 1226),
  (48, 79, 1086, 1316),
  (1, 55, 240, 1526),
  (60, 62, 1209, 1218),
  (72, 72, 972, 1386),
  (1, 41, 616, 1497),
  (33, 39, 1008, 1370),
  (15, 99, 1083, 1326),
  (22, 37, 699, 1484),
  (2, 10, 623, 1500),
  (66, 72, 958, 1400),
  (30, 34, 1152, 1281),
  (40, 95, 1209, 1232),
  (3, 16, 1134, 1298),
  (4, 4, 384, 1532),
  (1, 3, 473, 1526),
  (22, 41, 1036, 1367),
  (119, 181, 795, 1468),
  (14, 99, 237, 1542),
  (9, 45, 720, 1491),
  (10, 52, 620, 1512),
  (11, 12, 1108, 1328),
  (42, 82, 575, 1521),
  (57, 58, 241, 1547) ]

private def validWitness30 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses30[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1500+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness30 j) := by
  unfold validWitness30
  infer_instance

private theorem witness_valid30 : ∀ j : Fin 50, 1500+j.val ∉ exceptions → validWitness30 j.val := by
  decide +kernel

private theorem terms_block30 (k : ℕ) (hlo : 1500 ≤ k) (hhi : k < 1550)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1500+(k-1500)=k := by omega
  have h := witness_valid30 ⟨k-1500, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses30[k-1500]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses30[k-1500]!).1, (witnesses30[k-1500]!).2.1,
    (witnesses30[k-1500]!).2.2.1, (witnesses30[k-1500]!).2.2.2, h⟩

private def witnesses31 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (24, 79, 665, 1508),
  (23, 158, 910, 1438),
  (2, 124, 1120, 1326),
  (52, 113, 1154, 1302),
  (45, 54, 555, 1530),
  (10, 130, 1190, 1275),
  (16, 29, 402, 1547),
  (42, 47, 243, 1555),
  (37, 91, 1016, 1398),
  (5, 37, 1076, 1365),
  (52, 92, 1092, 1356),
  (1, 16, 194, 1560),
  (77, 99, 935, 1441),
  (6, 36, 1176, 1299),
  (79, 89, 658, 1524),
  (2, 15, 637, 1529),
  (34, 146, 1017, 1407),
  (41, 145, 742, 1509),
  (32, 32, 768, 1504),
  (8, 153, 982, 1428),
  (72, 112, 690, 1524),
  (73, 77, 1053, 1394),
  (21, 29, 997, 1425),
  (5, 37, 672, 1531),
  (12, 56, 1172, 1318),
  (34, 38, 1024, 1415),
  (41, 64, 1071, 1390),
  (95, 133, 741, 1520),
  (52, 119, 178, 1577),
  (34, 92, 490, 1563),
  (45, 83, 308, 1576),
  (21, 64, 962, 1452),
  (46, 72, 244, 1580),
  (35, 183, 1086, 1389),
  (96, 128, 960, 1456),
  (52, 94, 777, 1520),
  (2, 8, 696, 1540),
  (12, 27, 196, 1586),
  (13, 57, 539, 1567),
  (5, 68, 949, 1467),
  (18, 74, 448, 1578),
  (6, 39, 196, 1590),
  (82, 176, 558, 1568),
  (9, 18, 357, 1587),
  (42, 43, 853, 1508),
  (24, 63, 645, 1559),
  (8, 22, 248, 1594),
  (4, 10, 197, 1596),
  (32, 119, 898, 1497),
  (22, 77, 1259, 1279) ]

private def validWitness31 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses31[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1550+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness31 j) := by
  unfold validWitness31
  infer_instance

private theorem witness_valid31 : ∀ j : Fin 50, 1550+j.val ∉ exceptions → validWitness31 j.val := by
  decide +kernel

private theorem terms_block31 (k : ℕ) (hlo : 1550 ≤ k) (hhi : k < 1600)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1550+(k-1550)=k := by omega
  have h := witness_valid31 ⟨k-1550, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses31[k-1550]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses31[k-1550]!).1, (witnesses31[k-1550]!).2.1,
    (witnesses31[k-1550]!).2.2.1, (witnesses31[k-1550]!).2.2.2, h⟩

private def witnesses32 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (18, 97, 714, 1551),
  (38, 140, 388, 1593),
  (33, 47, 358, 1596),
  (30, 64, 195, 1602),
  (23, 57, 1235, 1309),
  (18, 98, 1149, 1378),
  (26, 76, 730, 1554),
  (32, 98, 559, 1584),
  (42, 54, 1116, 1404),
  (49, 62, 822, 1534),
  (47, 52, 1026, 1457),
  (15, 84, 703, 1565),
  (44, 100, 1008, 1468),
  (77, 104, 1270, 1290),
  (3, 37, 854, 1530),
  (31, 91, 638, 1581),
  (41, 84, 599, 1588),
  (4, 36, 657, 1580),
  (4, 34, 441, 1607),
  (87, 107, 240, 1617),
  (5, 12, 571, 1596),
  (57, 73, 819, 1548),
  (96, 171, 938, 1509),
  (111, 138, 351, 1617),
  (31, 65, 961, 1503),
  (41, 100, 966, 1502),
  (2, 2, 511, 1609),
  (7, 120, 1251, 1329),
  (28, 92, 960, 1508),
  (29, 52, 636, 1596),
  (10, 10, 540, 1610),
  (38, 127, 453, 1619),
  (44, 48, 756, 1576),
  (9, 24, 1219, 1365),
  (14, 34, 720, 1586),
  (2, 41, 1267, 1327),
  (40, 164, 676, 1596),
  (17, 78, 399, 1629),
  (15, 24, 993, 1506),
  (27, 39, 882, 1549),
  (16, 74, 822, 1568),
  (7, 87, 195, 1640),
  (13, 51, 504, 1626),
  (42, 59, 874, 1556),
  (20, 45, 1107, 1456),
  (15, 40, 1075, 1475),
  (3, 18, 525, 1628),
  (36, 57, 621, 1617),
  (6, 28, 201, 1647),
  (30, 110, 1024, 1505) ]

private def validWitness32 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses32[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1600+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness32 j) := by
  unfold validWitness32
  infer_instance

private theorem witness_valid32 : ∀ j : Fin 50, 1600+j.val ∉ exceptions → validWitness32 j.val := by
  decide +kernel

private theorem terms_block32 (k : ℕ) (hlo : 1600 ≤ k) (hhi : k < 1650)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1600+(k-1600)=k := by omega
  have h := witness_valid32 ⟨k-1600, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses32[k-1600]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses32[k-1600]!).1, (witnesses32[k-1600]!).2.1,
    (witnesses32[k-1600]!).2.2.1, (witnesses32[k-1600]!).2.2.2, h⟩

private def witnesses33 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (52, 71, 593, 1624),
  (19, 86, 196, 1650),
  (14, 84, 1001, 1519),
  (28, 53, 884, 1564),
  (2, 52, 385, 1647),
  (51, 63, 845, 1578),
  (4, 44, 1036, 1508),
  (76, 138, 641, 1624),
  (74, 77, 384, 1651),
  (3, 54, 1254, 1374),
  (16, 84, 806, 1594),
  (81, 85, 287, 1658),
  (52, 63, 474, 1649),
  (9, 81, 528, 1645),
  (8, 54, 1076, 1498),
  (7, 65, 404, 1657),
  (34, 34, 816, 1598),
  (2, 74, 619, 1638),
  (43, 60, 1280, 1365),
  (3, 37, 1309, 1340),
  (70, 170, 1200, 1430),
  (5, 26, 1051, 1519),
  (52, 63, 321, 1668),
  (1, 24, 422, 1664),
  (1, 7, 614, 1646),
  (64, 78, 510, 1659),
  (36, 52, 584, 1652),
  (8, 77, 1153, 1471),
  (46, 52, 600, 1652),
  (56, 60, 775, 1622),
  (34, 37, 323, 1676),
  (105, 128, 787, 1621),
  (8, 84, 916, 1586),
  (54, 117, 813, 1617),
  (40, 84, 772, 1628),
  (38, 77, 1003, 1557),
  (52, 80, 644, 1654),
  (32, 39, 1273, 1399),
  (32, 48, 408, 1680),
  (9, 60, 294, 1686),
  (6, 66, 1024, 1554),
  (44, 91, 804, 1628),
  (33, 86, 348, 1687),
  (21, 41, 295, 1690),
  (21, 27, 1002, 1568),
  (21, 37, 1260, 1421),
  (52, 57, 814, 1631),
  (35, 66, 1045, 1553),
  (35, 78, 1333, 1362),
  (79, 117, 1284, 1407) ]

private def validWitness33 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses33[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1650+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness33 j) := by
  unfold validWitness33
  infer_instance

private theorem witness_valid33 : ∀ j : Fin 50, 1650+j.val ∉ exceptions → validWitness33 j.val := by
  decide +kernel

private theorem terms_block33 (k : ℕ) (hlo : 1650 ≤ k) (hhi : k < 1700)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1650+(k-1650)=k := by omega
  have h := witness_valid33 ⟨k-1650, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses33[k-1650]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses33[k-1650]!).1, (witnesses33[k-1650]!).2.1,
    (witnesses33[k-1650]!).2.2.1, (witnesses33[k-1650]!).2.2.2, h⟩

private def witnesses34 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (80, 80, 1080, 1540),
  (4, 13, 482, 1688),
  (33, 91, 1317, 1383),
  (26, 43, 975, 1589),
  (10, 38, 574, 1682),
  (4, 42, 1170, 1497),
  (26, 131, 1108, 1533),
  (9, 52, 1161, 1505),
  (29, 51, 538, 1690),
  (118, 165, 560, 1688),
  (42, 57, 1023, 1578),
  (126, 159, 876, 1630),
  (56, 60, 258, 1710),
  (6, 39, 1125, 1533),
  (54, 98, 592, 1690),
  (5, 37, 260, 1713),
  (22, 69, 204, 1715),
  (11, 61, 429, 1708),
  (5, 68, 259, 1716),
  (63, 84, 1274, 1444),
  (5, 91, 805, 1659),
  (10, 33, 974, 1610),
  (35, 42, 541, 1704),
  (48, 67, 204, 1722),
  (3, 32, 261, 1722),
  (38, 84, 1245, 1474),
  (49, 114, 586, 1703),
  (39, 98, 976, 1616),
  (11, 54, 693, 1690),
  (41, 58, 1038, 1594),
  (30, 35, 845, 1660),
  (76, 119, 611, 1705),
  (71, 154, 832, 1665),
  (14, 85, 950, 1632),
  (35, 46, 432, 1725),
  (34, 63, 810, 1674),
  (8, 16, 416, 1728),
  (9, 36, 208, 1736),
  (40, 91, 354, 1733),
  (11, 24, 1238, 1498),
  (14, 67, 746, 1693),
  (92, 180, 1270, 1477),
  (27, 77, 1113, 1575),
  (15, 36, 948, 1644),
  (30, 43, 726, 1701),
  (33, 72, 791, 1689),
  (36, 48, 546, 1728),
  (10, 65, 331, 1743),
  (33, 63, 1226, 1518),
  (21, 78, 738, 1704) ]

private def validWitness34 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses34[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1700+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness34 j) := by
  unfold validWitness34
  infer_instance

private theorem witness_valid34 : ∀ j : Fin 50, 1700+j.val ∉ exceptions → validWitness34 j.val := by
  decide +kernel

private theorem terms_block34 (k : ℕ) (hlo : 1700 ≤ k) (hhi : k < 1750)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1700+(k-1700)=k := by omega
  have h := witness_valid34 ⟨k-1700, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses34[k-1700]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses34[k-1700]!).1, (witnesses34[k-1700]!).2.1,
    (witnesses34[k-1700]!).2.2.1, (witnesses34[k-1700]!).2.2.2, h⟩

private def witnesses35 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (6, 40, 380, 1744),
  (35, 77, 991, 1638),
  (9, 63, 969, 1647),
  (52, 105, 986, 1642),
  (36, 65, 952, 1655),
  (20, 43, 861, 1683),
  (112, 118, 1292, 1482),
  (35, 79, 950, 1659),
  (28, 52, 401, 1751),
  (22, 66, 1191, 1554),
  (47, 56, 505, 1746),
  (33, 127, 602, 1737),
  (13, 112, 1088, 1611),
  (13, 15, 1295, 1490),
  (36, 36, 864, 1692),
  (21, 50, 1288, 1498),
  (18, 29, 915, 1680),
  (21, 27, 1335, 1464),
  (9, 63, 1032, 1642),
  (6, 58, 1286, 1505),
  (35, 42, 1333, 1470),
  (63, 84, 637, 1743),
  (92, 159, 1064, 1633),
  (57, 65, 1312, 1491),
  (31, 65, 454, 1764),
  (83, 105, 659, 1744),
  (3, 98, 468, 1765),
  (43, 77, 1020, 1657),
  (59, 92, 646, 1749),
  (33, 39, 211, 1778),
  (35, 90, 520, 1765),
  (23, 41, 1062, 1645),
  (73, 98, 1255, 1544),
  (47, 124, 1414, 1416),
  (42, 81, 1343, 1482),
  (19, 37, 1193, 1586),
  (40, 74, 592, 1764),
  (28, 104, 422, 1779),
  (18, 52, 1230, 1568),
  (25, 39, 840, 1725),
  (24, 76, 956, 1694),
  (77, 78, 733, 1749),
  (30, 48, 1378, 1464),
  (11, 11, 594, 1771),
  (2, 30, 672, 1762),
  (21, 58, 1053, 1665),
  (42, 86, 672, 1764),
  (3, 77, 949, 1704),
  (61, 63, 879, 1725),
  (59, 100, 263, 1797) ]

private def validWitness35 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses35[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1750+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness35 j) := by
  unfold validWitness35
  infer_instance

private theorem witness_valid35 : ∀ j : Fin 50, 1750+j.val ∉ exceptions → validWitness35 j.val := by
  decide +kernel

private theorem terms_block35 (k : ℕ) (hlo : 1750 ≤ k) (hhi : k < 1800)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1750+(k-1750)=k := by omega
  have h := witness_valid35 ⟨k-1750, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses35[k-1750]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses35[k-1750]!).1, (witnesses35[k-1750]!).2.1,
    (witnesses35[k-1750]!).2.2.1, (witnesses35[k-1750]!).2.2.2, h⟩

private def witnesses36 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (13, 32, 947, 1708),
  (64, 93, 1013, 1687),
  (38, 74, 1008, 1690),
  (3, 156, 294, 1800),
  (9, 55, 488, 1792),
  (5, 54, 952, 1712),
  (34, 60, 614, 1782),
  (28, 95, 622, 1782),
  (43, 45, 1016, 1694),
  (3, 44, 909, 1729),
  (52, 183, 434, 1801),
  (84, 128, 810, 1755),
  (7, 12, 570, 1793),
  (37, 37, 888, 1739),
  (45, 51, 428, 1806),
  (4, 94, 728, 1775),
  (13, 59, 1002, 1708),
  (1, 56, 608, 1794),
  (28, 136, 458, 1808),
  (19, 108, 364, 1814),
  (6, 8, 920, 1738),
  (53, 111, 954, 1729),
  (36, 76, 540, 1806),
  (12, 86, 1386, 1503),
  (74, 78, 1239, 1609),
  (59, 105, 445, 1816),
  (14, 104, 207, 1825),
  (1, 17, 1066, 1697),
  (33, 63, 694, 1794),
  (99, 208, 659, 1799),
  (14, 41, 772, 1783),
  (46, 87, 478, 1820),
  (18, 59, 493, 1820),
  (4, 10, 854, 1769),
  (15, 16, 216, 1833),
  (14, 120, 203, 1834),
  (36, 58, 392, 1830),
  (22, 52, 413, 1830),
  (62, 100, 564, 1820),
  (29, 70, 829, 1781),
  (28, 100, 209, 1839),
  (73, 77, 1430, 1491),
  (42, 114, 390, 1836),
  (79, 94, 267, 1841),
  (14, 96, 1240, 1634),
  (9, 38, 273, 1843),
  (28, 96, 566, 1828),
  (3, 65, 1440, 1491),
  (16, 16, 755, 1805),
  (40, 93, 749, 1807) ]

private def validWitness36 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses36[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1800+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness36 j) := by
  unfold validWitness36
  infer_instance

private theorem witness_valid36 : ∀ j : Fin 50, 1800+j.val ∉ exceptions → validWitness36 j.val := by
  decide +kernel

private theorem terms_block36 (k : ℕ) (hlo : 1800 ≤ k) (hhi : k < 1850)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1800+(k-1800)=k := by omega
  have h := witness_valid36 ⟨k-1800, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses36[k-1800]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses36[k-1800]!).1, (witnesses36[k-1800]!).2.1,
    (witnesses36[k-1800]!).2.2.1, (witnesses36[k-1800]!).2.2.2, h⟩

private def witnesses37 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (48, 158, 1162, 1682),
  (35, 100, 1412, 1522),
  (21, 78, 214, 1851),
  (80, 81, 1071, 1725),
  (6, 105, 534, 1839),
  (39, 82, 510, 1842),
  (52, 98, 1059, 1733),
  (14, 45, 435, 1849),
  (6, 123, 768, 1813),
  (18, 51, 1242, 1652),
  (5, 35, 988, 1762),
  (13, 28, 218, 1860),
  (38, 38, 912, 1786),
  (58, 119, 482, 1852),
  (21, 26, 499, 1852),
  (24, 65, 525, 1851),
  (74, 118, 266, 1864),
  (68, 139, 1176, 1696),
  (84, 88, 311, 1865),
  (23, 31, 975, 1776),
  (46, 70, 1313, 1623),
  (23, 78, 454, 1862),
  (5, 33, 805, 1821),
  (44, 49, 1422, 1546),
  (14, 34, 692, 1842),
  (36, 66, 315, 1872),
  (26, 28, 1372, 1590),
  (14, 162, 1365, 1596),
  (14, 22, 671, 1849),
  (12, 101, 1267, 1663),
  (42, 44, 276, 1878),
  (9, 84, 1077, 1755),
  (40, 43, 1421, 1560),
  (12, 29, 1009, 1781),
  (54, 102, 1222, 1694),
  (36, 40, 1390, 1589),
  (68, 87, 273, 1884),
  (19, 65, 1052, 1771),
  (16, 96, 1144, 1736),
  (35, 37, 440, 1881),
  (20, 45, 1131, 1744),
  (46, 92, 315, 1888),
  (22, 26, 504, 1880),
  (3, 28, 1137, 1745),
  (75, 158, 940, 1813),
  (20, 20, 750, 1855),
  (66, 92, 903, 1825),
  (32, 43, 1399, 1599),
  (5, 84, 1451, 1558),
  (36, 54, 459, 1890) ]

private def validWitness37 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses37[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1850+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness37 j) := by
  unfold validWitness37
  infer_instance

private theorem witness_valid37 : ∀ j : Fin 50, 1850+j.val ∉ exceptions → validWitness37 j.val := by
  decide +kernel

private theorem terms_block37 (k : ℕ) (hlo : 1850 ≤ k) (hhi : k < 1900)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1850+(k-1850)=k := by omega
  have h := witness_valid37 ⟨k-1850, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses37[k-1850]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses37[k-1850]!).1, (witnesses37[k-1850]!).2.1,
    (witnesses37[k-1850]!).2.2.1, (witnesses37[k-1850]!).2.2.2, h⟩

private def witnesses38 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (25, 110, 780, 1855),
  (50, 77, 775, 1857),
  (14, 58, 278, 1900),
  (68, 175, 688, 1872),
  (23, 33, 1286, 1684),
  (9, 148, 1134, 1760),
  (8, 52, 1320, 1666),
  (59, 62, 1246, 1710),
  (11, 22, 1477, 1550),
  (48, 136, 373, 1904),
  (16, 21, 320, 1907),
  (39, 39, 936, 1833),
  (4, 54, 1050, 1800),
  (33, 99, 896, 1845),
  (21, 96, 1251, 1716),
  (92, 154, 1347, 1660),
  (62, 87, 897, 1848),
  (31, 167, 1383, 1638),
  (7, 21, 1105, 1787),
  (38, 63, 1404, 1626),
  (15, 49, 1076, 1800),
  (21, 22, 1139, 1777),
  (35, 117, 688, 1892),
  (52, 161, 779, 1879),
  (9, 21, 223, 1923),
  (5, 5, 480, 1915),
  (66, 77, 1131, 1786),
  (70, 82, 758, 1887),
  (62, 82, 1470, 1586),
  (62, 121, 1022, 1828),
  (10, 72, 280, 1928),
  (2, 105, 1319, 1699),
  (24, 78, 1236, 1746),
  (72, 196, 1293, 1716),
  (72, 78, 1286, 1722),
  (21, 25, 1028, 1833),
  (112, 112, 560, 1920),
  (49, 92, 405, 1931),
  (7, 28, 224, 1937),
  (31, 43, 282, 1937),
  (28, 68, 774, 1898),
  (5, 78, 1246, 1752),
  (27, 28, 1040, 1837),
  (7, 54, 1430, 1640),
  (12, 83, 322, 1941),
  (17, 84, 1156, 1798),
  (85, 110, 1443, 1634),
  (86, 94, 427, 1940),
  (57, 146, 1498, 1591),
  (13, 14, 1148, 1806) ]

private def validWitness38 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses38[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1900+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness38 j) := by
  unfold validWitness38
  infer_instance

private theorem witness_valid38 : ∀ j : Fin 50, 1900+j.val ∉ exceptions → validWitness38 j.val := by
  decide +kernel

private theorem terms_block38 (k : ℕ) (hlo : 1900 ≤ k) (hhi : k < 1950)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1900+(k-1900)=k := by omega
  have h := witness_valid38 ⟨k-1900, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses38[k-1900]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses38[k-1900]!).1, (witnesses38[k-1900]!).2.1,
    (witnesses38[k-1900]!).2.2.1, (witnesses38[k-1900]!).2.2.2, h⟩

private def witnesses39 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (30, 88, 1244, 1764),
  (77, 132, 511, 1939),
  (42, 67, 1469, 1622),
  (9, 18, 468, 1944),
  (14, 37, 984, 1867),
  (65, 84, 1303, 1739),
  (12, 12, 648, 1932),
  (63, 91, 280, 1955),
  (14, 30, 1482, 1620),
  (31, 40, 1142, 1820),
  (8, 40, 516, 1948),
  (38, 44, 225, 1960),
  (18, 26, 792, 1918),
  (35, 54, 556, 1948),
  (98, 108, 319, 1961),
  (8, 62, 973, 1882),
  (4, 12, 1484, 1630),
  (23, 54, 1170, 1818),
  (16, 21, 1010, 1875),
  (7, 69, 557, 1954),
  (10, 95, 1050, 1865),
  (18, 131, 1120, 1842),
  (28, 108, 486, 1962),
  (75, 77, 221, 1972),
  (4, 5, 1403, 1702),
  (23, 52, 226, 1974),
  (14, 68, 225, 1975),
  (12, 33, 1554, 1584),
  (46, 77, 856, 1923),
  (14, 187, 306, 1976),
  (24, 53, 1099, 1860),
  (27, 29, 1270, 1789),
  (30, 98, 1076, 1870),
  (25, 56, 747, 1947),
  (3, 44, 328, 1981),
  (65, 190, 812, 1938),
  (34, 48, 774, 1946),
  (24, 78, 1078, 1875),
  (9, 33, 1259, 1803),
  (14, 76, 1397, 1726),
  (3, 28, 228, 1989),
  (7, 75, 596, 1973),
  (25, 53, 1573, 1589),
  (94, 138, 774, 1953),
  (47, 49, 1376, 1746),
  (20, 75, 1320, 1780),
  (57, 75, 1141, 1863),
  (12, 44, 1128, 1869),
  (3, 3, 715, 1967),
  (3, 16, 973, 1919) ]

private def validWitness39 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses39[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (1950+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness39 j) := by
  unfold validWitness39
  infer_instance

private theorem witness_valid39 : ∀ j : Fin 50, 1950+j.val ∉ exceptions → validWitness39 j.val := by
  decide +kernel

private theorem terms_block39 (k : ℕ) (hlo : 1950 ≤ k) (hhi : k < 2000)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 1950+(k-1950)=k := by omega
  have h := witness_valid39 ⟨k-1950, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses39[k-1950]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses39[k-1950]!).1, (witnesses39[k-1950]!).2.1,
    (witnesses39[k-1950]!).2.2.1, (witnesses39[k-1950]!).2.2.2, h⟩

private def witnesses40 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (35, 42, 1445, 1708) ]

private def validWitness40 (j : ℕ) : Prop :=
  let (w,x,y,z) := witnesses40[j]!
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ (2000+j)^3 = w^3+x^3+y^3+z^3

private instance (j : ℕ) : Decidable (validWitness40 j) := by
  unfold validWitness40
  infer_instance

private theorem witness_valid40 : ∀ j : Fin 1, 2000+j.val ∉ exceptions → validWitness40 j.val := by
  decide +kernel

private theorem terms_block40 (k : ℕ) (hlo : 2000 ≤ k) (hhi : k < 2001)
    (he : k ∉ exceptions) : IsTerm k := by
  have hk : 2000+(k-2000)=k := by omega
  have h := witness_valid40 ⟨k-2000, by omega⟩ (by simpa only [hk] using he)
  change 0 < (witnesses40[k-2000]!).1 ∧ _ at h
  rw [hk] at h
  exact ⟨(witnesses40[k-2000]!).1, (witnesses40[k-2000]!).2.1,
    (witnesses40[k-2000]!).2.2.1, (witnesses40[k-2000]!).2.2.2, h⟩

theorem terms_through_2000 (k : ℕ) (hk : k ≤ 2000) (he : k ∉ exceptions) : IsTerm k := by
  by_cases h0 : k < 50
  · exact terms_block0 k (by omega) h0 he
  by_cases h1 : k < 100
  · exact terms_block1 k (by omega) h1 he
  by_cases h2 : k < 150
  · exact terms_block2 k (by omega) h2 he
  by_cases h3 : k < 200
  · exact terms_block3 k (by omega) h3 he
  by_cases h4 : k < 250
  · exact terms_block4 k (by omega) h4 he
  by_cases h5 : k < 300
  · exact terms_block5 k (by omega) h5 he
  by_cases h6 : k < 350
  · exact terms_block6 k (by omega) h6 he
  by_cases h7 : k < 400
  · exact terms_block7 k (by omega) h7 he
  by_cases h8 : k < 450
  · exact terms_block8 k (by omega) h8 he
  by_cases h9 : k < 500
  · exact terms_block9 k (by omega) h9 he
  by_cases h10 : k < 550
  · exact terms_block10 k (by omega) h10 he
  by_cases h11 : k < 600
  · exact terms_block11 k (by omega) h11 he
  by_cases h12 : k < 650
  · exact terms_block12 k (by omega) h12 he
  by_cases h13 : k < 700
  · exact terms_block13 k (by omega) h13 he
  by_cases h14 : k < 750
  · exact terms_block14 k (by omega) h14 he
  by_cases h15 : k < 800
  · exact terms_block15 k (by omega) h15 he
  by_cases h16 : k < 850
  · exact terms_block16 k (by omega) h16 he
  by_cases h17 : k < 900
  · exact terms_block17 k (by omega) h17 he
  by_cases h18 : k < 950
  · exact terms_block18 k (by omega) h18 he
  by_cases h19 : k < 1000
  · exact terms_block19 k (by omega) h19 he
  by_cases h20 : k < 1050
  · exact terms_block20 k (by omega) h20 he
  by_cases h21 : k < 1100
  · exact terms_block21 k (by omega) h21 he
  by_cases h22 : k < 1150
  · exact terms_block22 k (by omega) h22 he
  by_cases h23 : k < 1200
  · exact terms_block23 k (by omega) h23 he
  by_cases h24 : k < 1250
  · exact terms_block24 k (by omega) h24 he
  by_cases h25 : k < 1300
  · exact terms_block25 k (by omega) h25 he
  by_cases h26 : k < 1350
  · exact terms_block26 k (by omega) h26 he
  by_cases h27 : k < 1400
  · exact terms_block27 k (by omega) h27 he
  by_cases h28 : k < 1450
  · exact terms_block28 k (by omega) h28 he
  by_cases h29 : k < 1500
  · exact terms_block29 k (by omega) h29 he
  by_cases h30 : k < 1550
  · exact terms_block30 k (by omega) h30 he
  by_cases h31 : k < 1600
  · exact terms_block31 k (by omega) h31 he
  by_cases h32 : k < 1650
  · exact terms_block32 k (by omega) h32 he
  by_cases h33 : k < 1700
  · exact terms_block33 k (by omega) h33 he
  by_cases h34 : k < 1750
  · exact terms_block34 k (by omega) h34 he
  by_cases h35 : k < 1800
  · exact terms_block35 k (by omega) h35 he
  by_cases h36 : k < 1850
  · exact terms_block36 k (by omega) h36 he
  by_cases h37 : k < 1900
  · exact terms_block37 k (by omega) h37 he
  by_cases h38 : k < 1950
  · exact terms_block38 k (by omega) h38 he
  by_cases h39 : k < 2000
  · exact terms_block39 k (by omega) h39 he
  exact terms_block40 k (by omega) (by omega) he

theorem terms_iff_through_2000 (k : ℕ) (hk : k ≤ 2000) :
    IsTerm k ↔ k ∉ exceptions :=
  ⟨fun h he => exceptions_not_terms k he h, terms_through_2000 k hk⟩

end FourPositiveCubes


namespace FourPositiveCubes
open scoped Classical

theorem count_through_2000 (k : ℕ) (hk : 72 ≤ k) (hK : k ≤ 2001) :
    Nat.count IsTerm k = k - 22 := by
  classical
  have hf : (Finset.range k).filter IsTerm = Finset.range k \ exceptions := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    constructor
    · rintro ⟨hj, ht⟩
      exact ⟨hj, fun he => exceptions_not_terms j he ht⟩
    · rintro ⟨hj, he⟩
      exact ⟨hj, terms_through_2000 j (by omega) he⟩
  have he : exceptions ⊆ Finset.range k := by
    intro j hj
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_range]
    omega
  rw [Nat.count_eq_card_filter_range, hf, Finset.card_sdiff_of_subset he,
    Finset.card_range]
  have hec : exceptions.card = 22 := by decide
  rw [hec]

theorem enumeration_through_1979 (n : ℕ) (hn : 50 < n) (hN : n ≤ 1979) :
    a n = n + 21 := by
  have he : n + 21 ∉ exceptions := by
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have ht := terms_through_2000 (n + 21) (by omega) he
  have h := Nat.nth_count (p := IsTerm) ht
  rw [count_through_2000 (n+21) (by omega) (by omega)] at h
  have hn' : n+21-22=n-1 := by omega
  rw [hn'] at h
  exact h

end FourPositiveCubes


set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FourPositiveCubes

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H2.lean (via LTS Wiki)
private def extraWitnesses : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (2059, 1, 1, 294, 2057),
  (2209, 146, 151, 373, 2205),
  (2726, 145, 812, 1247, 2610),
  (2867, 99, 104, 1086, 2814),
  (3337, 35, 73, 669, 3328),
  (3364, 609, 1392, 1740, 3103),
  (3538, 783, 841, 2726, 2842),
  (3721, 30, 153, 2823, 3073),
  (4118, 203, 464, 1914, 3973),
  (4331, 125, 189, 1000, 4313),
  (5041, 59, 165, 3025, 4648) ]

private def extra (k : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (extraWitnesses.find? (fun v => v.1 == k)).getD (0,0,0,0,0)

private def extraValid (k : ℕ) : Prop :=
  let (_,w,x,y,z) := extra k
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ k^3=w^3+x^3+y^3+z^3

private instance (k : ℕ) : Decidable (extraValid k) := by
  unfold extraValid
  infer_instance

private theorem extra_valid :
    ∀ a ∈ exceptions, ∀ b ∈ exceptions, 2000 < a*b → extraValid (a*b) := by
  decide +kernel

theorem exceptional_products (a b : ℕ) (ha : a ∈ exceptions)
    (hb : b ∈ exceptions) (hab : 72 ≤ a*b) : IsTerm (a*b) := by
  by_cases hs : a*b ≤ 2000
  · apply terms_through_2000 (a*b) hs
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  · have h := extra_valid a ha b hb (by omega)
    exact ⟨(extra (a*b)).2.1, (extra (a*b)).2.2.1,
      (extra (a*b)).2.2.2.1, (extra (a*b)).2.2.2.2, h⟩

def LargePrimeCase : Prop := ∀ p : ℕ, p.Prime → 2000 < p → IsTerm p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a274334.R1.lean#L45-L63 (via LTS Wiki)
theorem all_terms_of_large_primes (H : LargePrimeCase) : ∀ k : ℕ, 72 ≤ k → IsTerm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hs : k ≤ 2000
    · apply terms_through_2000 k hs
      simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    by_cases hp : k.Prime
    · exact H k hp (by omega)
    have hk2 : 2 ≤ k := by omega
    have hkp : k ≠ 1 := by omega
    let p := k.minFac
    let b := k / k.minFac
    have hpp : p.Prime := Nat.minFac_prime hkp
    have he : k = p*b := (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm
    have hpb : p ≤ b := Nat.minFac_le_div (by omega) hp
    have hbk : b < k := Nat.div_lt_self (by omega) hpp.one_lt
    have hp2 := hpp.two_le
    by_cases hb72 : 72 ≤ b
    · rw [he, mul_comm]
      exact isTerm_mul (ih b hbk hb72) hpp.pos
    by_cases hbE : b ∈ exceptions
    · by_cases hpE : p ∈ exceptions
      · rw [he]
        exact exceptional_products p b hpE hbE (by omega)
      · rw [he]
        exact isTerm_mul (terms_through_2000 p (by omega) hpE) (by omega)
    · rw [he, mul_comm]
      exact isTerm_mul (terms_through_2000 b (by omega) hbE) hpp.pos

-- The counting argument follows the proved reduction, with its finite hypotheses discharged.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a274334.R1.lean#L65-L84 (via LTS Wiki)
theorem enumeration_of_large_primes (H : LargePrimeCase) :
    ∀ n : ℕ, 50 < n → a n = n + 21 := by
  intro n hn
  classical
  have hall := all_terms_of_large_primes H
  have h72 : Nat.count IsTerm 72 = 50 := by
    simpa using count_through_2000 72 (by decide) (by decide)
  have hcount : ∀ j : ℕ, Nat.count IsTerm (72 + j) = 50 + j := by
    intro j
    induction j with
    | zero => simpa using h72
    | succ j ih =>
      rw [← add_assoc, Nat.count_succ, ih, if_pos (hall _ (by omega)), add_assoc]
  have key := Nat.nth_count (p := IsTerm) (hall (72 + (n - 51)) (by omega))
  rw [hcount] at key
  rw [a, show n - 1 = 50 + (n - 51) by omega, key]
  omega

theorem enumeration_iff_large_prime_case :
    (∀ n : ℕ, 50 < n → a n = n + 21) ↔ LargePrimeCase := by
  constructor
  · intro h p hp hbound
    exact enumeration_implies_all_terms h p (by omega)
  · exact enumeration_of_large_primes

end FourPositiveCubes


open scoped BigOperators

namespace FourPositiveCubes

theorem sum_affine_cube {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (t : ℝ) :
    (∑ i, (u i*t+v i)^3) = t^3 * (∑ i, u i^3) +
      3*t^2 * (∑ i, u i^2*v i) + 3*t * (∑ i, u i*v i^2) +
      (∑ i, v i^3) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem affine_moments {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (m r : ℝ)
    (h : ∀ t : ℝ, (m*t+r)^3 = ∑ i, (u i*t+v i)^3) :
    (∑ i, u i^3) = m^3 ∧ (∑ i, u i^2*v i) = m^2*r ∧
      (∑ i, u i*v i^2) = m*r^2 ∧ (∑ i, v i^3) = r^3 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h (-1)
  simp only [sum_affine_cube] at h0 h1 h2 h3
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem affine_nonnegative_rigidity {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (m r : ℝ) (hm : 0 < m)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i = 0 → 0 ≤ v i)
    (h : ∀ t : ℝ, (m*t+r)^3 = ∑ i, (u i*t+v i)^3) :
    ∀ i, m*v i = r*u i := by
  obtain ⟨h0,h1,h2,h3⟩ := affine_moments u v m r h
  have hz : ∑ i, u i * (m * v i - r * u i) ^ 2 = 0 := by
    calc
      _ = m ^ 2 * (∑ i, u i * v i ^ 2) -
          2 * m * r * (∑ i, u i ^ 2 * v i) + r ^ 2 * (∑ i, u i ^ 3) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [h0, h1, h2]; ring
  have hn : ∀ i ∈ Finset.univ, 0 ≤ u i * (m * v i - r * u i) ^ 2 := by
    intro i _
    exact mul_nonneg (hu i) (sq_nonneg _)
  have heq (i : ι) (hp : 0 < u i) : m*v i = r*u i := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i)
    have hs : (m*v i-r*u i)^2=0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt hp)
    nlinarith [sq_nonneg (m*v i-r*u i)]
  have hn' : ∀ i ∈ Finset.univ, 0 ≤ (m*v i)^3-(r*u i)^3 := by
    intro i _
    rcases (hu i).eq_or_lt with hi | hi
    · have vi := hv i hi.symm
      simp only [← hi, mul_zero, zero_pow (by decide : 3 ≠ 0), sub_zero]
      positivity
    · rw [heq i hi]; simp
  have hz' : ∑ i, ((m*v i)^3-(r*u i)^3) = 0 := by
    simp_rw [mul_pow]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h0]
    ring
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn').mp hz' i (Finset.mem_univ i)
  exact (Odd.pow_inj (by decide : Odd 3)).mp (sub_eq_zero.mp hi)

theorem no_primitive_affine_family (u v : Fin 4 → ℕ) (m r : ℕ)
    (hm : 0 < m) (hcop : m.Coprime r) (hu : ∀ i, 0 < u i) :
    ¬ (∀ t : ℝ, ((m : ℝ)*t+r)^3 = ∑ i, ((u i : ℝ)*t+v i)^3) := by
  intro h
  obtain ⟨h0,h1,h2,_⟩ := affine_moments (fun i => (u i : ℝ))
    (fun i => (v i : ℝ)) (m : ℝ) (r : ℝ) h
  have heq := affine_rigidity (fun i => (u i : ℝ)) (fun i => (v i : ℝ))
    (m : ℝ) (r : ℝ) (fun i => by exact_mod_cast hu i) h0 h1 h2
  have hd (i : Fin 4) : m ∣ u i := by
    have hi : m*v i=r*u i := by exact_mod_cast heq i
    apply hcop.dvd_of_dvd_mul_left
    rw [← hi]
    exact dvd_mul_right m (v i)
  have hl (i : Fin 4) : m^3 ≤ u i^3 := Nat.pow_le_pow_left (Nat.le_of_dvd (hu i) (hd i)) 3
  have hs : ∑ i, u i^3=m^3 := by exact_mod_cast h0
  simp only [Fin.sum_univ_four] at hs
  have hm3 : 0 < m^3 := pow_pos hm _
  have hzero := hl 0
  have hone := hl 1
  omega


theorem no_primitive_nonnegative_affine (u v : Fin 4 → ℕ) (m r : ℕ)
    (hm : 0 < m) (hcop : m.Coprime r) (T : ℝ)
    (hpos : ∀ i, 0<(u i : ℝ)*T+v i) :
    ¬ (∀ t : ℝ, ((m : ℝ)*t+r)^3 = ∑ i, ((u i : ℝ)*t+v i)^3) := by
  intro h
  have he := affine_nonnegative_rigidity (fun i => (u i : ℝ))
    (fun i => (v i : ℝ)) m r (by exact_mod_cast hm)
    (fun i => by positivity) (fun i _ => by positivity) h
  have hu : ∀ i, 0<u i := by
    intro i
    by_contra hn
    have hz : u i=0 := by omega
    have hv : v i=0 := by
      have hh := he i
      simp only [hz, Nat.cast_zero, mul_zero] at hh
      have hm' : (m : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hm)
      have hh' := (mul_eq_zero.mp hh).resolve_left hm'
      exact_mod_cast hh'
    have hh := hpos i
    simp [hz,hv] at hh
  exact no_primitive_affine_family u v m r hm hcop hu h

end FourPositiveCubes


namespace FourPositiveCubes

theorem cube_injective_mod_prime {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x^3) := by
  let : Fact p.Prime := ⟨hp⟩
  have inv (x : ZMod p) : (x^3)^(2*(p/3)+1) = x := by
    rw [← pow_mul, show 3*(2*(p/3)+1) = (p-1)*2+1 by omega, pow_succ,
      pow_mul]
    by_cases hx : x=0
    · simp [hx]
    · rw [show x^(p-1)=1 from ZMod.pow_card_sub_one_eq_one hx]
      simp
  intro x y h
  change x^3=y^3 at h
  calc
    x = (x^3)^(2*(p/3)+1) := (inv x).symm
    _ = (y^3)^(2*(p/3)+1) := by rw [h]
    _ = y := inv y

theorem divides_sum_of_divides_sum_cubes {p x y : ℕ} (hp : p.Prime)
    (h3 : p % 3 = 2) (h : p ∣ x^3+y^3) : p ∣ x+y := by
  have h' : (x : ZMod p)^3+(y : ZMod p)^3=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (x^3+y^3) p).mpr h
  have hxy : (x : ZMod p) = -(y : ZMod p) :=
    cube_injective_mod_prime hp h3 (by linear_combination h')
  apply (ZMod.natCast_eq_zero_iff (x+y) p).mp
  push_cast
  rw [hxy]
  simp

theorem no_complementary_pair {p w x y z : ℕ} (hp : p.Prime)
    (h3 : p % 3 = 2) (hw : 0 < w) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : p^3=w^3+x^3+y^3+z^3) : w+z ≠ p := by
  intro hwz
  have hw3 : 0 < w^3 := pow_pos hw _
  have hx3 : 0 < x^3 := pow_pos hx _
  have hy3 : 0 < y^3 := pow_pos hy _
  have hz3 : 0 < z^3 := pow_pos hz _
  have hxp : x < p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hyp : y < p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hxycube : x^3+y^3=3*p*w*z := by
    rw [← hwz] at hc ⊢
    nlinarith [hc]
  have hpdvd : p ∣ x^3+y^3 := by
    rw [hxycube]
    exact ⟨3*w*z, by ring⟩
  obtain ⟨d, hd⟩ := divides_sum_of_divides_sum_cubes hp h3 hpdvd
  have hd0 : 0 < d := by
    by_contra h
    have : d=0 := by omega
    simp only [this, mul_zero] at hd
    omega
  have hd2 : d < 2 := by nlinarith [hp.pos]
  have hd1 : d=1 := by omega
  have hxy : x+y=p := by simpa only [hd1, mul_one] using hd
  have he1 : x^3+y^3+3*x*y*p=p^3 := by rw [← hxy]; ring
  have he2 : w^3+z^3+3*w*z*p=p^3 := by rw [← hwz]; ring
  have he : p*p^2=p*(3*(x*y+w*z)) := by nlinarith [he1,he2,hc]
  have hs : p^2=3*(x*y+w*z) := Nat.eq_of_mul_eq_mul_left hp.pos he
  have hdiv : 3 ∣ p^2 := ⟨x*y+w*z, hs⟩
  have hdiv' : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hdiv
  have := Nat.mod_eq_zero_of_dvd hdiv'
  omega

end FourPositiveCubes


namespace FourPositiveCubes

theorem quadratic_terms (b t : ℕ) (hb : 0 < b)
    (ht : 12*b*t+t^2 < 6*b^2) : IsTerm (t^2+36*b*t+294*b^2) := by
  refine ⟨t^2+12*b*t+6*b^2, t^2+36*b*t+282*b^2,
    6*b^2-(12*b*t+t^2), 144*b^2+12*b*t,
    by positivity, by positivity, by omega, by positivity, ?_⟩
  zify
  rw [Nat.cast_sub (by omega : 12*b*t+t^2 ≤ 6*b^2)]
  push_cast
  ring

end FourPositiveCubes


namespace FourPositiveCubes

theorem no_equal_pair_sums {p w x y z : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hw : 0 < w) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : p^3=w^3+x^3+y^3+z^3) : w+x ≠ y+z := by
  intro heq
  have hw3 : 0 < w^3 := pow_pos hw _
  have hx3 : 0 < x^3 := pow_pos hx _
  have hy3 : 0 < y^3 := pow_pos hy _
  have hz3 : 0 < z^3 := pow_pos hz _
  have hwp : w < p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hxp : x < p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hsdiv : w+x ∣ p^3 := by
    apply Int.natCast_dvd_natCast.mp
    have hc' : (p : ℤ)^3=(w : ℤ)^3+(x : ℤ)^3+(y : ℤ)^3+(z : ℤ)^3 := by
      exact_mod_cast hc
    have heq' : (w : ℤ)+x=(y : ℤ)+z := by exact_mod_cast heq
    refine ⟨(w : ℤ)^2-w*x+x^2+y^2-y*z+z^2, ?_⟩
    push_cast
    calc
      (p : ℤ)^3 = w^3+x^3+y^3+z^3 := hc'
      _ = ((w : ℤ)+x)*(w^2-w*x+x^2)+((y : ℤ)+z)*(y^2-y*z+z^2) := by ring
      _ = _ := by rw [← heq']; ring
  obtain ⟨e, he, hs⟩ := (Nat.dvd_prime_pow hp).mp hsdiv
  have hsum : w+x=p := by
    interval_cases e
    · norm_num at hs
      omega
    · simpa using hs
    · nlinarith
    · nlinarith [sq_nonneg (p-2 : ℤ)]
  have hsum' : y+z=p := by omega
  have he1 : w^3+x^3+3*w*x*p=p^3 := by rw [← hsum]; ring
  have he2 : y^3+z^3+3*y*z*p=p^3 := by rw [← hsum']; ring
  have he : p*p^2=p*(3*(w*x+y*z)) := by nlinarith [he1,he2,hc]
  have hs : p^2=3*(w*x+y*z) := Nat.eq_of_mul_eq_mul_left hp.pos he
  have hd : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^2 from ⟨_,hs⟩)
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

end FourPositiveCubes


namespace FourPositiveCubes

open scoped Classical

-- Bounded version of the strong-induction reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a274334.R1.lean#L45-L63 (via LTS Wiki)
theorem all_terms_up_to (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000 < p → p ≤ B → IsTerm p) :
    ∀ k : ℕ, 72 ≤ k → k ≤ B → IsTerm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hB
    by_cases hs : k ≤ 2000
    · apply terms_through_2000 k hs
      simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    by_cases hp : k.Prime
    · exact H k hp (by omega) hB
    let p := k.minFac
    let b := k / k.minFac
    have hpp : p.Prime := Nat.minFac_prime (by omega)
    have he : k = p*b := (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm
    have hpb : p ≤ b := Nat.minFac_le_div (by omega) hp
    have hbk : b < k := Nat.div_lt_self (by omega) hpp.one_lt
    have hp2 := hpp.two_le
    by_cases hb72 : 72 ≤ b
    · rw [he, mul_comm]
      exact isTerm_mul (ih b hbk hb72 (by omega)) hpp.pos
    by_cases hbE : b ∈ exceptions
    · by_cases hpE : p ∈ exceptions
      · rw [he]
        exact exceptional_products p b hpE hbE (by omega)
      · rw [he]
        exact isTerm_mul (terms_through_2000 p (by omega) hpE) (by omega)
    · rw [he, mul_comm]
      exact isTerm_mul (terms_through_2000 b (by omega) hbE) hpp.pos

theorem classification_up_to (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000 < p → p ≤ B → IsTerm p)
    (k : ℕ) (hk : k ≤ B) : IsTerm k ↔ k ∉ exceptions := by
  constructor
  · exact fun ht he => exceptions_not_terms k he ht
  · intro he
    by_cases h : k ≤ 2000
    · exact terms_through_2000 k h he
    · exact all_terms_up_to B H k (by omega) hk

theorem count_up_to (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000 < p → p ≤ B → IsTerm p)
    (k : ℕ) (hk : 72 ≤ k) (hB : k ≤ B+1) : Nat.count IsTerm k = k-22 := by
  have hf : (Finset.range k).filter IsTerm = Finset.range k \ exceptions := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    constructor
    · rintro ⟨hj, ht⟩
      exact ⟨hj, fun he => exceptions_not_terms j he ht⟩
    · rintro ⟨hj, he⟩
      exact ⟨hj, (classification_up_to B H j (by omega)).mpr he⟩
  have he : exceptions ⊆ Finset.range k := by
    intro j hj
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_range]
    omega
  rw [Nat.count_eq_card_filter_range, hf, Finset.card_sdiff_of_subset he,
    Finset.card_range]
  have hec : exceptions.card = 22 := by decide
  rw [hec]

theorem enumeration_up_to (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000 < p → p ≤ B → IsTerm p)
    (n : ℕ) (hn : 50 < n) (hB : n+21 ≤ B) : a n = n+21 := by
  have ht := all_terms_up_to B H (n+21) (by omega) hB
  have h := Nat.nth_count (p := IsTerm) ht
  rw [count_up_to B H (n+21) (by omega) (by omega)] at h
  have hn' : n+21-22=n-1 := by omega
  rw [hn'] at h
  exact h

theorem enumeration_iff_primes_above (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000 < p → p ≤ B → IsTerm p) :
    (∀ n : ℕ, 50 < n → a n = n+21) ↔
      (∀ p : ℕ, p.Prime → 2000 < p → B < p → IsTerm p) := by
  constructor
  · intro h p hp h2000 _
    exact enumeration_implies_all_terms h p (by omega)
  · intro h
    apply enumeration_of_large_primes
    intro p hp h2000
    by_cases hB : p ≤ B
    · exact H p hp h2000 hB
    · exact h p hp h2000 (by omega)


theorem nonterm_has_prime_at_most (k : ℕ) (hk : 72≤k) (hn : ¬IsTerm k) :
    ∃ p : ℕ, p.Prime ∧ 2000<p ∧ p≤k ∧ ¬IsTerm p := by
  classical
  by_contra h
  push Not at h
  exact hn (all_terms_up_to k h k hk le_rfl)

theorem minimal_nonterm_is_prime (k : ℕ) (hk : 72≤k) (hn : ¬IsTerm k)
    (hsmall : ∀ j : ℕ, 72≤j → j<k → IsTerm j) : k.Prime := by
  obtain ⟨p,hp,h2000,hpk,hbad⟩ := nonterm_has_prime_at_most k hk hn
  by_cases he : p=k
  · simpa [he] using hp
  · exact False.elim (hbad (hsmall p (by omega) (by omega)))

theorem nonterm_has_prime_above (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000<p → p≤B → IsTerm p)
    (k : ℕ) (hk : 72≤k) (hn : ¬IsTerm k) :
    ∃ p : ℕ, p.Prime ∧ B<p ∧ p≤k ∧ ¬IsTerm p := by
  obtain ⟨p,hp,h2000,hpk,hbad⟩ := nonterm_has_prime_at_most k hk hn
  refine ⟨p,hp,?_,hpk,hbad⟩
  by_contra h
  exact hbad (H p hp h2000 (by omega))

end FourPositiveCubes


set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace FourPositiveCubes

def planeCheck (k w x z : ℕ) : Bool :=
  if (k-z)%w=0 then
    let r := k^3-(w^3+x^3+z^3)
    let y := icb r k 0 k
    decide (¬ (0<y ∧ w^3+x^3+y^3+z^3=k^3 ∧ (x+y)%w=0))
  else true

def planeRow (k w : ℕ) : Bool :=
  (List.range' 1 (k-1)).all fun z =>
    (List.range' 1 (k-1)).all fun x => planeCheck k w x z

theorem plane_exclusion (k : ℕ)
    (H : ∀ w, 0<w → w<k → planeRow k w=true)
    (w x y z : ℕ) (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : k^3=w^3+x^3+y^3+z^3) : ¬ (w ∣ k-z ∧ w ∣ x+y) := by
  rintro ⟨hd1,hd2⟩
  have hw3 : 0<w^3 := pow_pos hw _
  have hx3 : 0<x^3 := pow_pos hx _
  have hy3 : 0<y^3 := pow_pos hy _
  have hz3 : 0<z^3 := pow_pos hz _
  have hwk : w<k := lt_of_cube_lt (by omega)
  have hxk : x<k := lt_of_cube_lt (by omega)
  have hyk : y<k := lt_of_cube_lt (by omega)
  have hzk : z<k := lt_of_cube_lt (by omega)
  have h := H w hw hwk
  simp only [planeRow, List.all_eq_true, List.mem_range'_1] at h
  have h := h z ⟨hz,by omega⟩ x ⟨hx,by omega⟩
  have hr : k^3-(w^3+x^3+z^3)=y^3 := by omega
  simp only [planeCheck, Nat.mod_eq_zero_of_dvd hd1, ite_true, hr,
    icb_spec y k 0 k (Nat.zero_le _) hyk (by omega), decide_eq_true_eq] at h
  exact h ⟨hy, hc.symm, Nat.mod_eq_zero_of_dvd hd2⟩

private theorem plane101_1 : ∀ w, 1≤w → w<11 → planeRow 101 w=true := by decide +kernel
private theorem plane101_11 : ∀ w, 11≤w → w<31 → planeRow 101 w=true := by decide +kernel
private theorem plane101_31 : ∀ w, 31≤w → w<101 → planeRow 101 w=true := by decide +kernel

theorem no_integer_plane_101 (w x y z : ℕ)
    (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : 101^3=w^3+x^3+y^3+z^3) : ¬ (w ∣ 101-z ∧ w ∣ x+y) := by
  apply plane_exclusion 101 _ w x y z hw hx hy hz hc
  intro w hw hk
  by_cases h : w<11
  · exact plane101_1 w hw h
  by_cases h' : w<31
  · exact plane101_11 w (by omega) h'
  · exact plane101_31 w (by omega) hk

end FourPositiveCubes


namespace FourPositiveCubes

theorem plane_discriminant_square {K : Type*} [Field K]
    (a b w x y z : K) (hw : w≠0)
    (hc : w^3+x^3+y^3+z^3=0)
    (hxy : x+y=b*w) (hzw : z+a*w=0) :
    ∃ t : K, t^2=3*b*(4*a^3-b^3-4) := by
  have hz : z= -a*w := by linear_combination hzw
  have hy : y=b*w-x := by linear_combination hxy
  have he : w*(3*b*(x-y)^2-(4*a^3-b^3-4)*w^2)=0 := by
    rw [hz, hy] at hc
    rw [hy]
    linear_combination 4*hc
  have he' : 3*b*(x-y)^2=(4*a^3-b^3-4)*w^2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hw)
  refine ⟨3*b*(x-y)/w, ?_⟩
  field_simp
  linear_combination 3*b*he'

theorem integer_plane_discriminant {p w x y z a b : ℕ} (hp : p.Prime)
    (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : p^3=w^3+x^3+y^3+z^3) (hxy : x+y=b*w) (hzw : z+a*w=p) :
    ∃ t : ZMod p, t^2=3*(b : ZMod p)*(4*(a : ZMod p)^3-(b : ZMod p)^3-4) := by
  let : Fact p.Prime := ⟨hp⟩
  have hw3 : 0<w^3 := pow_pos hw _
  have hx3 : 0<x^3 := pow_pos hx _
  have hy3 : 0<y^3 := pow_pos hy _
  have hz3 : 0<z^3 := pow_pos hz _
  have hwp : w<p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hn : (w : ZMod p)≠0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff w p).mp h
    have hh := Nat.le_of_dvd hw hd
    omega
  apply plane_discriminant_square (a : ZMod p) b w x y z hn
  · have h := congrArg (fun n : ℕ => (n : ZMod p)) hc
    push_cast at h
    simpa using h.symm
  · have h := congrArg (fun n : ℕ => (n : ZMod p)) hxy
    push_cast at h
    exact h
  · have h := congrArg (fun n : ℕ => (n : ZMod p)) hzw
    push_cast at h
    simpa using h

end FourPositiveCubes


set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FourPositiveCubes

theorem quadratic_mod_obstruction (A B C m r k u v : ℕ) (hm : 0 < m)
    (H : ∀ x y : Fin m, (A*x.val^2+B*x.val*y.val+C*y.val^2)%m ≠ r)
    (hk : k%m=r) : k ≠ A*u^2+B*u*v+C*v^2 := by
  intro he
  have h := H ⟨u%m, Nat.mod_lt _ hm⟩ ⟨v%m, Nat.mod_lt _ hm⟩
  apply h
  simp only at ⊢
  rw [he] at hk
  simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using hk

theorem six_families_miss_progression (k u v : ℕ) (hk : k%5640=4261) :
    k ≠ 73*u^2+730*u*v+1831*v^2 ∧
    k ≠ 41*u^2+775*u*v+3710*v^2 ∧
    k ≠ u^2+36*u*v+294*v^2 ∧
    k ≠ 7*u^2+5*v^2 ∧
    k ≠ 25*u^2+7*v^2 ∧
    k ≠ 49*u^2+47*v^2 := by
  have h8 : k%8=5 := by omega
  have h3 : k%3=1 := by omega
  have h5 : k%5=1 := by omega
  have h47 : k%47=31 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact quadratic_mod_obstruction 73 730 1831 8 5 k u v (by decide) (by decide +kernel) h8
  · exact quadratic_mod_obstruction 41 775 3710 3 1 k u v (by decide) (by decide +kernel) h3
  · simpa using quadratic_mod_obstruction 1 36 294 8 5 k u v (by decide) (by decide +kernel) h8
  · simpa using quadratic_mod_obstruction 7 0 5 5 1 k u v (by decide) (by decide +kernel) h5
  · simpa using quadratic_mod_obstruction 25 0 7 5 1 k u v (by decide) (by decide +kernel) h5
  · simpa using quadratic_mod_obstruction 49 0 47 47 31 k u v (by decide) (by decide +kernel) h47


theorem sector_two_mod521 (k u v : ℕ) (hk : k%521=97) :
    k ≠ 41*u^2+775*u*v+3710*v^2 := by
  intro he
  have hid : (82*u+775*v)^2+7815*v^2=164*k := by rw [he]; ring
  have hm := congrArg (fun n : ℕ => n%521) hid
  have hv : (7815*v^2)%521=0 := by omega
  rw [Nat.add_mod, hv, add_zero, Nat.mod_mod, Nat.mul_mod, hk] at hm
  norm_num at hm
  have table : ∀ x : Fin 521, x.val^2%521 ≠ 278 := by decide +kernel
  have h := table ⟨(82*u+775*v)%521, Nat.mod_lt _ (by decide)⟩
  apply h
  simpa only [Nat.pow_mod, Nat.mod_mod] using hm

theorem seven_families_miss_progression (k u v : ℕ) (hk : k%367305=204329) :
    k ≠ 73*u^2+730*u*v+1831*v^2 ∧
    k ≠ 41*u^2+775*u*v+3710*v^2 ∧
    k ≠ u^2+36*u*v+294*v^2 ∧
    k ≠ 7*u^2+5*v^2 ∧
    k ≠ 25*u^2+7*v^2 ∧
    k ≠ 49*u^2+47*v^2 ∧
    k ≠ u^2+3*v^2 := by
  have h3 : k%3=2 := by omega
  have h5 : k%5=4 := by omega
  have h47 : k%47=20 := by omega
  have h521 : k%521=97 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact quadratic_mod_obstruction 73 730 1831 3 2 k u v (by decide) (by decide +kernel) h3
  · exact sector_two_mod521 k u v h521
  · simpa using quadratic_mod_obstruction 1 36 294 3 2 k u v (by decide) (by decide +kernel) h3
  · simpa using quadratic_mod_obstruction 7 0 5 5 4 k u v (by decide) (by decide +kernel) h5
  · simpa using quadratic_mod_obstruction 25 0 7 5 4 k u v (by decide) (by decide +kernel) h5
  · simpa using quadratic_mod_obstruction 49 0 47 47 20 k u v (by decide) (by decide +kernel) h47
  · simpa using quadratic_mod_obstruction 1 0 3 3 2 k u v (by decide) (by decide +kernel) h3


def InSevenFamilies (k : ℕ) : Prop := ∃ u v : ℕ,
    k = 73*u^2+730*u*v+1831*v^2 ∨
    k = 41*u^2+775*u*v+3710*v^2 ∨
    k = u^2+36*u*v+294*v^2 ∨
    k = 7*u^2+5*v^2 ∨ k = 25*u^2+7*v^2 ∨
    k = 49*u^2+47*v^2 ∨ k = u^2+3*v^2

theorem not_in_seven_families (k : ℕ) (hk : k%367305=204329) :
    ¬ InSevenFamilies k := by
  rintro ⟨u,v,h⟩
  have hn := seven_families_miss_progression k u v hk
  tauto

theorem seven_coverage_counterexample : ∃ p : ℕ,
    p.Prime ∧ 200000<p ∧ IsTerm p ∧ ¬ InSevenFamilies p := by
  refine ⟨204329, by norm_num, by decide, ?_, ?_⟩
  · refine ⟨803,1521,4949,204328, ?_⟩
    norm_num
  · exact not_in_seven_families 204329 (by decide)


theorem arbitrarily_large_primes_outside_seven (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ ¬InSevenFamilies p := by
  obtain ⟨p,hB,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (q := 367305) (a := 204329) (by decide) (by decide)
  have hres : p%367305=204329 := by
    simpa only [Nat.ModEq, show 204329%367305=204329 by decide] using hr
  exact ⟨p,hB,hp,not_in_seven_families p hres⟩

theorem not_eventually_seven_coverage :
    ¬ ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → InSevenFamilies p := by
  rintro ⟨B,h⟩
  obtain ⟨p,hB,hp,hn⟩ := arbitrarily_large_primes_outside_seven B
  exact hn (h p hp hB)

end FourPositiveCubes


namespace FourPositiveCubes

theorem quadratic_primary_rigidity (u v : Fin 3 → ℝ) (b c D : ℝ)
    (h : ∀ t : ℝ, (t^2+D)^3=(t^2+b*t+c)^3+∑ i, (u i*t+v i)^3) :
    b=0 ∧ c=D := by
  have h0 := h 0
  have h1 := h 1
  have hn1 := h (-1)
  have h2 := h 2
  have hn2 := h (-2)
  have h3 := h 3
  have hn3 := h (-3)
  simp only [sum_affine_cube] at h0 h1 hn1 h2 hn2 h3 hn3
  have hb : b=0 := by
    linear_combination -(h3-hn3-4*(h2-hn2)+5*(h1-hn1))/720
  refine ⟨hb, ?_⟩
  rw [hb] at h0 h1 hn1 h2 hn2
  linear_combination -(h2+hn2-4*(h1+hn1)+6*h0)/72

theorem no_monic_quadratic_with_three_affine (u v : Fin 3 → ℝ) (b c D T : ℝ)
    (hpos : ∀ i, 0<u i*T+v i) :
    ¬ (∀ t : ℝ, (t^2+D)^3=(t^2+b*t+c)^3+∑ i, (u i*t+v i)^3) := by
  intro h
  obtain ⟨rfl,rfl⟩ := quadratic_primary_rigidity u v b c D h
  have hT := h T
  have hs : 0 < ∑ i, (u i*T+v i)^3 := by
    apply Finset.sum_pos
    · intro i _
      exact pow_pos (hpos i) _
    · exact Finset.univ_nonempty
  simp only [zero_mul, add_zero] at hT
  linarith

theorem norm_three_identity (u v : ℤ) :
    (u^2+3*v^2)^3=(u^2-21*v^2)^3+(u^2-12*u*v+39*v^2)^3+
      (-u^2+12*u*v-15*v^2)^3+(12*u*v-36*v^2)^3 := by ring

theorem norm_three_sector (b t : ℕ) (hb : 0<b) (ht : t≤b) :
    IsTerm (t^2+10*t*b+28*b^2) := by
  refine ⟨t^2+10*b*t+4*b^2, t^2+4*b^2-2*b*t,
    20*b^2+2*b*t-t^2, 24*b^2+12*b*t, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · have hb2 : 0<b^2 := pow_pos hb _
    have hbt : b*t≤b*b := Nat.mul_le_mul_left b ht
    have : 2*b*t<t^2+4*b^2 := by nlinarith
    omega
  · have hb2 : 0<b^2 := pow_pos hb _
    have ht2 := Nat.pow_le_pow_left ht 2
    have : t^2<20*b^2+2*b*t := by nlinarith
    omega
  · positivity
  · have hbt : b*t≤b*b := Nat.mul_le_mul_left b ht
    have ht2 := Nat.pow_le_pow_left ht 2
    have hsub1 : 2*b*t≤t^2+4*b^2 := by nlinarith
    have hsub2 : t^2≤20*b^2+2*b*t := by nlinarith
    zify
    rw [Nat.cast_sub hsub1, Nat.cast_sub hsub2]
    push_cast
    ring


theorem constant_coefficient_residual (h j : ℤ) :
    let D := 21*h^2+18*h*j+3*j^2
    (D-6*h^2)^3+(3*(h^2+j^2))^3+(3*(h^2-j^2))^3+(6*h*j)^3-D^3 =
      -216*h^3*(2*j+3*h)^3 := by dsimp; ring

theorem pell_extension_constant_obstruction (h j D : ℤ) (hh : h≠0)
    (hD : D=21*h^2+18*h*j+3*j^2)
    (hc : (D-6*h^2)^3+(3*(h^2+j^2))^3+(3*(h^2-j^2))^3+(6*h*j)^3=D^3) :
    2*j+3*h=0 := by
  have he := constant_coefficient_residual h j
  dsimp only at he
  rw [← hD, hc, sub_self] at he
  have hmul : h^3*(2*j+3*h)^3=0 := by nlinarith [he]
  have hz : (2*j+3*h)^3=0 := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hh)
  exact eq_zero_of_pow_eq_zero hz

end FourPositiveCubes


namespace FourPositiveCubes

theorem identity_7_5 (u v : ℤ) :
    (7*u^2+5*v^2)^3=(5*u^2+7*v^2)^3+(u^2+12*u*v-v^2)^3+
      (u^2-12*u*v-v^2)^3+(6*u^2-6*v^2)^3 := by ring

theorem identity_25_7 (u v : ℤ) :
    (25*u^2+7*v^2)^3=(7*u^2+25*v^2)^3+(9*u^2+32*u*v-9*v^2)^3+
      (9*u^2-32*u*v-9*v^2)^3+(24*u^2-24*v^2)^3 := by ring

theorem identity_49_47 (u v : ℤ) :
    (49*u^2+47*v^2)^3=(24*u^2-24*v^2)^3+(u^2+96*u*v-v^2)^3+
      (u^2-96*u*v-v^2)^3+(47*u^2+49*v^2)^3 := by ring

theorem positive_family_7_5 (b s : ℕ) (hb : 0<b) :
    IsTerm (7*s^2+182*b*s+1188*b^2) := by
  refine ⟨5*s^2+130*b*s+852*b^2, s^2+38*b*s+324*b^2,
    s^2+14*b*s+12*b^2, 6*s^2+156*b*s+1008*b^2,
    by positivity, by positivity, by positivity, by positivity, by ring⟩

theorem positive_family_25_7 (b s : ℕ) (hb : 0<b) :
    IsTerm (25*s^2+200*b*s+407*b^2) := by
  refine ⟨7*s^2+56*b*s+137*b^2, 9*s^2+104*b*s+263*b^2,
    9*s^2+40*b*s+7*b^2, 24*s^2+192*b*s+360*b^2,
    by positivity, by positivity, by positivity, by positivity, by ring⟩

theorem positive_family_49_47 (b s : ℕ) (hb : 0<b) :
    IsTerm (49*s^2+9506*b*s+461088*b^2) := by
  refine ⟨24*s^2+4656*b*s+225792*b^2, s^2+290*b*s+18720*b^2,
    s^2+98*b*s+96*b^2, 47*s^2+9118*b*s+442272*b^2,
    by positivity, by positivity, by positivity, by positivity, by ring⟩

end FourPositiveCubes


set_option maxHeartbeats 0

namespace FourPositiveCubes

-- Source: https://math.colgate.edu/~integers/y26/y26.pdf, identity (6).
-- Substitution t = -1/b and multiplication of the roots by b^6.
theorem sixth_powers (b : ℕ) (hb : 2≤b) : IsTerm (b^6) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨t^6+12*t^5+60*t^4+157*t^3+222*t^2+156*t+43,
    3*t^3+18*t^2+36*t+21,
    2*t^5+20*t^4+80*t^3+157*t^2+148*t+52,
    t^5+10*t^4+40*t^3+80*t^2+80*t+32,
    by positivity, by positivity, by positivity, by positivity, by ring⟩

theorem sixth_power_divisor (b k : ℕ) (hb : 2≤b) (hk : 0<k)
    (hd : b^6 ∣ k) : IsTerm k := by
  obtain ⟨d,rfl⟩ := hd
  apply isTerm_mul (sixth_powers b hb)
  exact Nat.pos_of_mul_pos_left hk

theorem nonterm_sixth_power_free (k : ℕ) (hk : 0<k) (hn : ¬IsTerm k) :
    ∀ b : ℕ, 2≤b → ¬b^6 ∣ k := by
  intro b hb hd
  exact hn (sixth_power_divisor b k hb hk hd)

theorem higher_powers (b e : ℕ) (hb : 2≤b) (he : 6≤e) : IsTerm (b^e) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add]
  apply isTerm_mul (sixth_powers b hb)
  exact pow_pos (by omega) _

end FourPositiveCubes


namespace FourPositiveCubes

private theorem pair_cube_strict (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    a^3+b^3 < (a+b)^3 := by
  nlinarith [mul_pos (mul_pos ha hb) (add_pos ha hb)]

private theorem pair_cube_bound (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (a+b)^3 ≤ 4*(a^3+b^3) := by
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (add_nonneg ha hb)]

theorem roots_total_bounds (n w x y z : ℕ)
    (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : n^3=w^3+x^3+y^3+z^3) :
    n<w+x+y+z ∧ w+x+y+z<3*n := by
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  have hy' : (0:ℝ)<y := by exact_mod_cast hy
  have hz' : (0:ℝ)<z := by exact_mod_cast hz
  have hc' : (n:ℝ)^3=(w:ℝ)^3+(x:ℝ)^3+(y:ℝ)^3+(z:ℝ)^3 := by exact_mod_cast hc
  have h1 := pair_cube_strict w x hw' hx'
  have h2 := pair_cube_strict y z hy' hz'
  have h3 := pair_cube_strict ((w:ℝ)+x) ((y:ℝ)+z) (by positivity) (by positivity)
  have hlt : (n:ℝ)^3 < ((w:ℝ)+x+y+z)^3 := by nlinarith
  have hl : (n:ℝ) < (w:ℝ)+x+y+z := lt_of_pow_lt_pow_left₀ 3 (by positivity) hlt
  have h4 := pair_cube_bound w x (by positivity) (by positivity)
  have h5 := pair_cube_bound y z (by positivity) (by positivity)
  have h6 := pair_cube_bound ((w:ℝ)+x) ((y:ℝ)+z) (by positivity) (by positivity)
  have hu : ((w:ℝ)+x+y+z)^3 ≤ 16*(n:ℝ)^3 := by nlinarith
  have hn : 0<(n:ℝ)^3 := by rw [hc']; positivity
  have hup : (w:ℝ)+x+y+z < 3*(n:ℝ) := by
    by_contra h
    have hh : (3*(n:ℝ))^3 ≤ ((w:ℝ)+x+y+z)^3 := by gcongr; linarith
    nlinarith
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hup⟩

theorem cube_mod_three (n : ℕ) : n^3%3=n%3 := by
  have h : ∀ r : Fin 3, r.val^3%3=r.val := by decide
  rw [Nat.pow_mod]
  exact h ⟨n%3,Nat.mod_lt _ (by decide)⟩

theorem roots_total_mod_three (n w x y z : ℕ)
    (hc : n^3=w^3+x^3+y^3+z^3) :
    (w+x+y+z)%3=n%3 := by
  have h := congrArg (fun t : ℕ => t%3) hc
  simpa only [Nat.add_mod, cube_mod_three, Nat.mod_mod] using h.symm

theorem no_double_total_for_prime (p w x y z : ℕ) (hp : p.Prime) (hp3 : 3<p)
    (hc : p^3=w^3+x^3+y^3+z^3) : w+x+y+z ≠ 2*p := by
  intro hs
  have h := roots_total_mod_three p w x y z hc
  rw [hs] at h
  have hd : 3∣p := Nat.dvd_of_mod_eq_zero (by omega)
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega


theorem positive_sum_cube_strict (w x y z : ℝ)
    (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    w^3+x^3+y^3+z^3 < (w+x+y+z)^3 := by
  have h1 := pair_cube_strict w x hw hx
  have h2 := pair_cube_strict y z hy hz
  have h3 := pair_cube_strict (w+x) (y+z) (by positivity) (by positivity)
  nlinarith

theorem no_positive_decomposition_with_equal_total (n w x y z : ℝ)
    (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hs : w+x+y+z=n) : n^3 ≠ w^3+x^3+y^3+z^3 := by
  have h := positive_sum_cube_strict w x y z hw hx hy hz
  rw [hs] at h
  exact ne_of_gt h

end FourPositiveCubes

namespace FourPositiveCubes

/-- A three-parameter homogeneous identity extending the norm-three family. -/
lemma cubic_target_identity (u v t : ℤ) :
    (u*t^2-9*u^3+12*v^3)^3 =
      (u*t^2-9*u^3-12*v^3)^3 +
      (u*t^2+12*u^2*t+27*u^3+12*v^3)^3 +
      (-u*t^2-12*u^2*t-27*u^3+12*v^3)^3 +
      (-12*u*v*t-36*u^2*v)^3 := by ring

lemma cubic_target_isTerm (u v t : ℤ)
    (hN : 0 ≤ u*t^2-9*u^3+12*v^3)
    (hW : 0 < u*t^2-9*u^3-12*v^3)
    (hX : 0 < u*t^2+12*u^2*t+27*u^3+12*v^3)
    (hY : 0 < -u*t^2-12*u^2*t-27*u^3+12*v^3)
    (hZ : 0 < -12*u*v*t-36*u^2*v) :
    IsTerm (u*t^2-9*u^3+12*v^3).toNat := by
  refine ⟨(u*t^2-9*u^3-12*v^3).toNat,
    (u*t^2+12*u^2*t+27*u^3+12*v^3).toNat,
    (-u*t^2-12*u^2*t-27*u^3+12*v^3).toNat,
    (-12*u*v*t-36*u^2*v).toNat,
    by omega, by omega,
    by omega, by omega, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simp only [Int.toNat_of_nonneg hN, Int.toNat_of_nonneg (le_of_lt hW),
    Int.toNat_of_nonneg (le_of_lt hX), Int.toNat_of_nonneg (le_of_lt hY),
    Int.toNat_of_nonneg (le_of_lt hZ)]
  exact cubic_target_identity u v t

end FourPositiveCubes

namespace FourPositiveCubes

open scoped Classical

theorem primes_through_1000000 (p : ℕ) (hp : p.Prime) (hl : 2000 < p) (hh : p ≤ 1000000) : IsTerm p := by
  change FourCubeCertificates.HasCubes p
  by_cases h0 : p < 7001
  · exact FourCubeCertificates.PrimeRange000.checked p (by omega) h0 hp
  by_cases h1 : p < 12001
  · exact FourCubeCertificates.PrimeRange001.checked p (by omega) h1 hp
  by_cases h2 : p < 17001
  · exact FourCubeCertificates.PrimeRange002.checked p (by omega) h2 hp
  by_cases h3 : p < 22001
  · exact FourCubeCertificates.PrimeRange003.checked p (by omega) h3 hp
  by_cases h4 : p < 27001
  · exact FourCubeCertificates.PrimeRange004.checked p (by omega) h4 hp
  by_cases h5 : p < 32001
  · exact FourCubeCertificates.PrimeRange005.checked p (by omega) h5 hp
  by_cases h6 : p < 37001
  · exact FourCubeCertificates.PrimeRange006.checked p (by omega) h6 hp
  by_cases h7 : p < 42001
  · exact FourCubeCertificates.PrimeRange007.checked p (by omega) h7 hp
  by_cases h8 : p < 47001
  · exact FourCubeCertificates.PrimeRange008.checked p (by omega) h8 hp
  by_cases h9 : p < 52001
  · exact FourCubeCertificates.PrimeRange009.checked p (by omega) h9 hp
  by_cases h10 : p < 57001
  · exact FourCubeCertificates.PrimeRange010.checked p (by omega) h10 hp
  by_cases h11 : p < 62001
  · exact FourCubeCertificates.PrimeRange011.checked p (by omega) h11 hp
  by_cases h12 : p < 67001
  · exact FourCubeCertificates.PrimeRange012.checked p (by omega) h12 hp
  by_cases h13 : p < 72001
  · exact FourCubeCertificates.PrimeRange013.checked p (by omega) h13 hp
  by_cases h14 : p < 77001
  · exact FourCubeCertificates.PrimeRange014.checked p (by omega) h14 hp
  by_cases h15 : p < 82001
  · exact FourCubeCertificates.PrimeRange015.checked p (by omega) h15 hp
  by_cases h16 : p < 87001
  · exact FourCubeCertificates.PrimeRange016.checked p (by omega) h16 hp
  by_cases h17 : p < 92001
  · exact FourCubeCertificates.PrimeRange017.checked p (by omega) h17 hp
  by_cases h18 : p < 97001
  · exact FourCubeCertificates.PrimeRange018.checked p (by omega) h18 hp
  by_cases h19 : p < 102001
  · exact FourCubeCertificates.PrimeRange019.checked p (by omega) h19 hp
  by_cases h20 : p < 107001
  · exact FourCubeCertificates.PrimeRange020.checked p (by omega) h20 hp
  by_cases h21 : p < 112001
  · exact FourCubeCertificates.PrimeRange021.checked p (by omega) h21 hp
  by_cases h22 : p < 117001
  · exact FourCubeCertificates.PrimeRange022.checked p (by omega) h22 hp
  by_cases h23 : p < 122001
  · exact FourCubeCertificates.PrimeRange023.checked p (by omega) h23 hp
  by_cases h24 : p < 127001
  · exact FourCubeCertificates.PrimeRange024.checked p (by omega) h24 hp
  by_cases h25 : p < 132001
  · exact FourCubeCertificates.PrimeRange025.checked p (by omega) h25 hp
  by_cases h26 : p < 137001
  · exact FourCubeCertificates.PrimeRange026.checked p (by omega) h26 hp
  by_cases h27 : p < 142001
  · exact FourCubeCertificates.PrimeRange027.checked p (by omega) h27 hp
  by_cases h28 : p < 147001
  · exact FourCubeCertificates.PrimeRange028.checked p (by omega) h28 hp
  by_cases h29 : p < 152001
  · exact FourCubeCertificates.PrimeRange029.checked p (by omega) h29 hp
  by_cases h30 : p < 157001
  · exact FourCubeCertificates.PrimeRange030.checked p (by omega) h30 hp
  by_cases h31 : p < 162001
  · exact FourCubeCertificates.PrimeRange031.checked p (by omega) h31 hp
  by_cases h32 : p < 167001
  · exact FourCubeCertificates.PrimeRange032.checked p (by omega) h32 hp
  by_cases h33 : p < 172001
  · exact FourCubeCertificates.PrimeRange033.checked p (by omega) h33 hp
  by_cases h34 : p < 177001
  · exact FourCubeCertificates.PrimeRange034.checked p (by omega) h34 hp
  by_cases h35 : p < 182001
  · exact FourCubeCertificates.PrimeRange035.checked p (by omega) h35 hp
  by_cases h36 : p < 187001
  · exact FourCubeCertificates.PrimeRange036.checked p (by omega) h36 hp
  by_cases h37 : p < 192001
  · exact FourCubeCertificates.PrimeRange037.checked p (by omega) h37 hp
  by_cases h38 : p < 197001
  · exact FourCubeCertificates.PrimeRange038.checked p (by omega) h38 hp
  by_cases h39 : p < 200001
  · exact FourCubeCertificates.PrimeRange039.checked p (by omega) h39 hp
  by_cases h40 : p < 205001
  · exact FourCubeCertificates.PrimeExtra000.checked p (by omega) h40 hp
  by_cases h41 : p < 210001
  · exact FourCubeCertificates.PrimeExtra001.checked p (by omega) h41 hp
  by_cases h42 : p < 215001
  · exact FourCubeCertificates.PrimeExtra002.checked p (by omega) h42 hp
  by_cases h43 : p < 220001
  · exact FourCubeCertificates.PrimeExtra003.checked p (by omega) h43 hp
  by_cases h44 : p < 225001
  · exact FourCubeCertificates.PrimeExtra004.checked p (by omega) h44 hp
  by_cases h45 : p < 230001
  · exact FourCubeCertificates.PrimeExtra005.checked p (by omega) h45 hp
  by_cases h46 : p < 235001
  · exact FourCubeCertificates.PrimeExtra006.checked p (by omega) h46 hp
  by_cases h47 : p < 240001
  · exact FourCubeCertificates.PrimeExtra007.checked p (by omega) h47 hp
  by_cases h48 : p < 245001
  · exact FourCubeCertificates.PrimeExtra008.checked p (by omega) h48 hp
  by_cases h49 : p < 250001
  · exact FourCubeCertificates.PrimeExtra009.checked p (by omega) h49 hp
  by_cases h50 : p < 255001
  · exact FourCubeCertificates.PrimeExtra010.checked p (by omega) h50 hp
  by_cases h51 : p < 260001
  · exact FourCubeCertificates.PrimeExtra011.checked p (by omega) h51 hp
  by_cases h52 : p < 265001
  · exact FourCubeCertificates.PrimeExtra012.checked p (by omega) h52 hp
  by_cases h53 : p < 270001
  · exact FourCubeCertificates.PrimeExtra013.checked p (by omega) h53 hp
  by_cases h54 : p < 275001
  · exact FourCubeCertificates.PrimeExtra014.checked p (by omega) h54 hp
  by_cases h55 : p < 280001
  · exact FourCubeCertificates.PrimeExtra015.checked p (by omega) h55 hp
  by_cases h56 : p < 285001
  · exact FourCubeCertificates.PrimeExtra016.checked p (by omega) h56 hp
  by_cases h57 : p < 290001
  · exact FourCubeCertificates.PrimeExtra017.checked p (by omega) h57 hp
  by_cases h58 : p < 295001
  · exact FourCubeCertificates.PrimeExtra018.checked p (by omega) h58 hp
  by_cases h59 : p < 300001
  · exact FourCubeCertificates.PrimeExtra019.checked p (by omega) h59 hp
  by_cases h60 : p < 305001
  · exact FourCubeCertificates.PrimeExtra020.checked p (by omega) h60 hp
  by_cases h61 : p < 310001
  · exact FourCubeCertificates.PrimeExtra021.checked p (by omega) h61 hp
  by_cases h62 : p < 315001
  · exact FourCubeCertificates.PrimeExtra022.checked p (by omega) h62 hp
  by_cases h63 : p < 320001
  · exact FourCubeCertificates.PrimeExtra023.checked p (by omega) h63 hp
  by_cases h64 : p < 325001
  · exact FourCubeCertificates.PrimeExtra024.checked p (by omega) h64 hp
  by_cases h65 : p < 330001
  · exact FourCubeCertificates.PrimeExtra025.checked p (by omega) h65 hp
  by_cases h66 : p < 335001
  · exact FourCubeCertificates.PrimeExtra026.checked p (by omega) h66 hp
  by_cases h67 : p < 340001
  · exact FourCubeCertificates.PrimeExtra027.checked p (by omega) h67 hp
  by_cases h68 : p < 345001
  · exact FourCubeCertificates.PrimeExtra028.checked p (by omega) h68 hp
  by_cases h69 : p < 350001
  · exact FourCubeCertificates.PrimeExtra029.checked p (by omega) h69 hp
  by_cases h70 : p < 355001
  · exact FourCubeCertificates.PrimeExtra030.checked p (by omega) h70 hp
  by_cases h71 : p < 360001
  · exact FourCubeCertificates.PrimeExtra031.checked p (by omega) h71 hp
  by_cases h72 : p < 365001
  · exact FourCubeCertificates.PrimeExtra032.checked p (by omega) h72 hp
  by_cases h73 : p < 370001
  · exact FourCubeCertificates.PrimeExtra033.checked p (by omega) h73 hp
  by_cases h74 : p < 375001
  · exact FourCubeCertificates.PrimeExtra034.checked p (by omega) h74 hp
  by_cases h75 : p < 380001
  · exact FourCubeCertificates.PrimeExtra035.checked p (by omega) h75 hp
  by_cases h76 : p < 385001
  · exact FourCubeCertificates.PrimeExtra036.checked p (by omega) h76 hp
  by_cases h77 : p < 390001
  · exact FourCubeCertificates.PrimeExtra037.checked p (by omega) h77 hp
  by_cases h78 : p < 395001
  · exact FourCubeCertificates.PrimeExtra038.checked p (by omega) h78 hp
  by_cases h79 : p < 400001
  · exact FourCubeCertificates.PrimeExtra039.checked p (by omega) h79 hp
  by_cases h80 : p < 405001
  · exact FourCubeCertificates.PrimeExtra040.checked p (by omega) h80 hp
  by_cases h81 : p < 410001
  · exact FourCubeCertificates.PrimeExtra041.checked p (by omega) h81 hp
  by_cases h82 : p < 415001
  · exact FourCubeCertificates.PrimeExtra042.checked p (by omega) h82 hp
  by_cases h83 : p < 420001
  · exact FourCubeCertificates.PrimeExtra043.checked p (by omega) h83 hp
  by_cases h84 : p < 425001
  · exact FourCubeCertificates.PrimeExtra044.checked p (by omega) h84 hp
  by_cases h85 : p < 430001
  · exact FourCubeCertificates.PrimeExtra045.checked p (by omega) h85 hp
  by_cases h86 : p < 435001
  · exact FourCubeCertificates.PrimeExtra046.checked p (by omega) h86 hp
  by_cases h87 : p < 440001
  · exact FourCubeCertificates.PrimeExtra047.checked p (by omega) h87 hp
  by_cases h88 : p < 445001
  · exact FourCubeCertificates.PrimeExtra048.checked p (by omega) h88 hp
  by_cases h89 : p < 450001
  · exact FourCubeCertificates.PrimeExtra049.checked p (by omega) h89 hp
  by_cases h90 : p < 455001
  · exact FourCubeCertificates.PrimeExtra050.checked p (by omega) h90 hp
  by_cases h91 : p < 460001
  · exact FourCubeCertificates.PrimeExtra051.checked p (by omega) h91 hp
  by_cases h92 : p < 465001
  · exact FourCubeCertificates.PrimeExtra052.checked p (by omega) h92 hp
  by_cases h93 : p < 470001
  · exact FourCubeCertificates.PrimeExtra053.checked p (by omega) h93 hp
  by_cases h94 : p < 475001
  · exact FourCubeCertificates.PrimeExtra054.checked p (by omega) h94 hp
  by_cases h95 : p < 480001
  · exact FourCubeCertificates.PrimeExtra055.checked p (by omega) h95 hp
  by_cases h96 : p < 485001
  · exact FourCubeCertificates.PrimeExtra056.checked p (by omega) h96 hp
  by_cases h97 : p < 490001
  · exact FourCubeCertificates.PrimeExtra057.checked p (by omega) h97 hp
  by_cases h98 : p < 495001
  · exact FourCubeCertificates.PrimeExtra058.checked p (by omega) h98 hp
  by_cases h99 : p < 500001
  · exact FourCubeCertificates.PrimeExtra059.checked p (by omega) h99 hp
  by_cases h100 : p < 505001
  · exact FourCubeCertificates.PrimeExtra060.checked p (by omega) h100 hp
  by_cases h101 : p < 510001
  · exact FourCubeCertificates.PrimeExtra061.checked p (by omega) h101 hp
  by_cases h102 : p < 515001
  · exact FourCubeCertificates.PrimeExtra062.checked p (by omega) h102 hp
  by_cases h103 : p < 520001
  · exact FourCubeCertificates.PrimeExtra063.checked p (by omega) h103 hp
  by_cases h104 : p < 525001
  · exact FourCubeCertificates.PrimeExtra064.checked p (by omega) h104 hp
  by_cases h105 : p < 530001
  · exact FourCubeCertificates.PrimeExtra065.checked p (by omega) h105 hp
  by_cases h106 : p < 535001
  · exact FourCubeCertificates.PrimeExtra066.checked p (by omega) h106 hp
  by_cases h107 : p < 540001
  · exact FourCubeCertificates.PrimeExtra067.checked p (by omega) h107 hp
  by_cases h108 : p < 545001
  · exact FourCubeCertificates.PrimeExtra068.checked p (by omega) h108 hp
  by_cases h109 : p < 550001
  · exact FourCubeCertificates.PrimeExtra069.checked p (by omega) h109 hp
  by_cases h110 : p < 555001
  · exact FourCubeCertificates.PrimeExtra070.checked p (by omega) h110 hp
  by_cases h111 : p < 560001
  · exact FourCubeCertificates.PrimeExtra071.checked p (by omega) h111 hp
  by_cases h112 : p < 565001
  · exact FourCubeCertificates.PrimeExtra072.checked p (by omega) h112 hp
  by_cases h113 : p < 570001
  · exact FourCubeCertificates.PrimeExtra073.checked p (by omega) h113 hp
  by_cases h114 : p < 575001
  · exact FourCubeCertificates.PrimeExtra074.checked p (by omega) h114 hp
  by_cases h115 : p < 580001
  · exact FourCubeCertificates.PrimeExtra075.checked p (by omega) h115 hp
  by_cases h116 : p < 585001
  · exact FourCubeCertificates.PrimeExtra076.checked p (by omega) h116 hp
  by_cases h117 : p < 590001
  · exact FourCubeCertificates.PrimeExtra077.checked p (by omega) h117 hp
  by_cases h118 : p < 595001
  · exact FourCubeCertificates.PrimeExtra078.checked p (by omega) h118 hp
  by_cases h119 : p < 600001
  · exact FourCubeCertificates.PrimeExtra079.checked p (by omega) h119 hp
  by_cases h120 : p < 605001
  · exact FourCubeCertificates.PrimeExtra080.checked p (by omega) h120 hp
  by_cases h121 : p < 610001
  · exact FourCubeCertificates.PrimeExtra081.checked p (by omega) h121 hp
  by_cases h122 : p < 615001
  · exact FourCubeCertificates.PrimeExtra082.checked p (by omega) h122 hp
  by_cases h123 : p < 620001
  · exact FourCubeCertificates.PrimeExtra083.checked p (by omega) h123 hp
  by_cases h124 : p < 625001
  · exact FourCubeCertificates.PrimeExtra084.checked p (by omega) h124 hp
  by_cases h125 : p < 630001
  · exact FourCubeCertificates.PrimeExtra085.checked p (by omega) h125 hp
  by_cases h126 : p < 635001
  · exact FourCubeCertificates.PrimeExtra086.checked p (by omega) h126 hp
  by_cases h127 : p < 640001
  · exact FourCubeCertificates.PrimeExtra087.checked p (by omega) h127 hp
  by_cases h128 : p < 645001
  · exact FourCubeCertificates.PrimeExtra088.checked p (by omega) h128 hp
  by_cases h129 : p < 650001
  · exact FourCubeCertificates.PrimeExtra089.checked p (by omega) h129 hp
  by_cases h130 : p < 655001
  · exact FourCubeCertificates.PrimeExtra090.checked p (by omega) h130 hp
  by_cases h131 : p < 660001
  · exact FourCubeCertificates.PrimeExtra091.checked p (by omega) h131 hp
  by_cases h132 : p < 665001
  · exact FourCubeCertificates.PrimeExtra092.checked p (by omega) h132 hp
  by_cases h133 : p < 670001
  · exact FourCubeCertificates.PrimeExtra093.checked p (by omega) h133 hp
  by_cases h134 : p < 675001
  · exact FourCubeCertificates.PrimeExtra094.checked p (by omega) h134 hp
  by_cases h135 : p < 680001
  · exact FourCubeCertificates.PrimeExtra095.checked p (by omega) h135 hp
  by_cases h136 : p < 685001
  · exact FourCubeCertificates.PrimeExtra096.checked p (by omega) h136 hp
  by_cases h137 : p < 690001
  · exact FourCubeCertificates.PrimeExtra097.checked p (by omega) h137 hp
  by_cases h138 : p < 695001
  · exact FourCubeCertificates.PrimeExtra098.checked p (by omega) h138 hp
  by_cases h139 : p < 700001
  · exact FourCubeCertificates.PrimeExtra099.checked p (by omega) h139 hp
  by_cases h140 : p < 705001
  · exact FourCubeCertificates.PrimeExtra100.checked p (by omega) h140 hp
  by_cases h141 : p < 710001
  · exact FourCubeCertificates.PrimeExtra101.checked p (by omega) h141 hp
  by_cases h142 : p < 715001
  · exact FourCubeCertificates.PrimeExtra102.checked p (by omega) h142 hp
  by_cases h143 : p < 720001
  · exact FourCubeCertificates.PrimeExtra103.checked p (by omega) h143 hp
  by_cases h144 : p < 725001
  · exact FourCubeCertificates.PrimeExtra104.checked p (by omega) h144 hp
  by_cases h145 : p < 730001
  · exact FourCubeCertificates.PrimeExtra105.checked p (by omega) h145 hp
  by_cases h146 : p < 735001
  · exact FourCubeCertificates.PrimeExtra106.checked p (by omega) h146 hp
  by_cases h147 : p < 740001
  · exact FourCubeCertificates.PrimeExtra107.checked p (by omega) h147 hp
  by_cases h148 : p < 745001
  · exact FourCubeCertificates.PrimeExtra108.checked p (by omega) h148 hp
  by_cases h149 : p < 750001
  · exact FourCubeCertificates.PrimeExtra109.checked p (by omega) h149 hp
  by_cases h150 : p < 755001
  · exact FourCubeCertificates.PrimeExtra110.checked p (by omega) h150 hp
  by_cases h151 : p < 760001
  · exact FourCubeCertificates.PrimeExtra111.checked p (by omega) h151 hp
  by_cases h152 : p < 765001
  · exact FourCubeCertificates.PrimeExtra112.checked p (by omega) h152 hp
  by_cases h153 : p < 770001
  · exact FourCubeCertificates.PrimeExtra113.checked p (by omega) h153 hp
  by_cases h154 : p < 775001
  · exact FourCubeCertificates.PrimeExtra114.checked p (by omega) h154 hp
  by_cases h155 : p < 780001
  · exact FourCubeCertificates.PrimeExtra115.checked p (by omega) h155 hp
  by_cases h156 : p < 785001
  · exact FourCubeCertificates.PrimeExtra116.checked p (by omega) h156 hp
  by_cases h157 : p < 790001
  · exact FourCubeCertificates.PrimeExtra117.checked p (by omega) h157 hp
  by_cases h158 : p < 795001
  · exact FourCubeCertificates.PrimeExtra118.checked p (by omega) h158 hp
  by_cases h159 : p < 800001
  · exact FourCubeCertificates.PrimeExtra119.checked p (by omega) h159 hp
  by_cases h160 : p < 805001
  · exact FourCubeCertificates.PrimeExtra120.checked p (by omega) h160 hp
  by_cases h161 : p < 810001
  · exact FourCubeCertificates.PrimeExtra121.checked p (by omega) h161 hp
  by_cases h162 : p < 815001
  · exact FourCubeCertificates.PrimeExtra122.checked p (by omega) h162 hp
  by_cases h163 : p < 820001
  · exact FourCubeCertificates.PrimeExtra123.checked p (by omega) h163 hp
  by_cases h164 : p < 825001
  · exact FourCubeCertificates.PrimeExtra124.checked p (by omega) h164 hp
  by_cases h165 : p < 830001
  · exact FourCubeCertificates.PrimeExtra125.checked p (by omega) h165 hp
  by_cases h166 : p < 835001
  · exact FourCubeCertificates.PrimeExtra126.checked p (by omega) h166 hp
  by_cases h167 : p < 840001
  · exact FourCubeCertificates.PrimeExtra127.checked p (by omega) h167 hp
  by_cases h168 : p < 845001
  · exact FourCubeCertificates.PrimeExtra128.checked p (by omega) h168 hp
  by_cases h169 : p < 850001
  · exact FourCubeCertificates.PrimeExtra129.checked p (by omega) h169 hp
  by_cases h170 : p < 855001
  · exact FourCubeCertificates.PrimeExtra130.checked p (by omega) h170 hp
  by_cases h171 : p < 860001
  · exact FourCubeCertificates.PrimeExtra131.checked p (by omega) h171 hp
  by_cases h172 : p < 865001
  · exact FourCubeCertificates.PrimeExtra132.checked p (by omega) h172 hp
  by_cases h173 : p < 870001
  · exact FourCubeCertificates.PrimeExtra133.checked p (by omega) h173 hp
  by_cases h174 : p < 875001
  · exact FourCubeCertificates.PrimeExtra134.checked p (by omega) h174 hp
  by_cases h175 : p < 880001
  · exact FourCubeCertificates.PrimeExtra135.checked p (by omega) h175 hp
  by_cases h176 : p < 885001
  · exact FourCubeCertificates.PrimeExtra136.checked p (by omega) h176 hp
  by_cases h177 : p < 890001
  · exact FourCubeCertificates.PrimeExtra137.checked p (by omega) h177 hp
  by_cases h178 : p < 895001
  · exact FourCubeCertificates.PrimeExtra138.checked p (by omega) h178 hp
  by_cases h179 : p < 900001
  · exact FourCubeCertificates.PrimeExtra139.checked p (by omega) h179 hp
  by_cases h180 : p < 905001
  · exact FourCubeCertificates.PrimeExtra140.checked p (by omega) h180 hp
  by_cases h181 : p < 910001
  · exact FourCubeCertificates.PrimeExtra141.checked p (by omega) h181 hp
  by_cases h182 : p < 915001
  · exact FourCubeCertificates.PrimeExtra142.checked p (by omega) h182 hp
  by_cases h183 : p < 920001
  · exact FourCubeCertificates.PrimeExtra143.checked p (by omega) h183 hp
  by_cases h184 : p < 925001
  · exact FourCubeCertificates.PrimeExtra144.checked p (by omega) h184 hp
  by_cases h185 : p < 930001
  · exact FourCubeCertificates.PrimeExtra145.checked p (by omega) h185 hp
  by_cases h186 : p < 935001
  · exact FourCubeCertificates.PrimeExtra146.checked p (by omega) h186 hp
  by_cases h187 : p < 940001
  · exact FourCubeCertificates.PrimeExtra147.checked p (by omega) h187 hp
  by_cases h188 : p < 945001
  · exact FourCubeCertificates.PrimeExtra148.checked p (by omega) h188 hp
  by_cases h189 : p < 950001
  · exact FourCubeCertificates.PrimeExtra149.checked p (by omega) h189 hp
  by_cases h190 : p < 955001
  · exact FourCubeCertificates.PrimeExtra150.checked p (by omega) h190 hp
  by_cases h191 : p < 960001
  · exact FourCubeCertificates.PrimeExtra151.checked p (by omega) h191 hp
  by_cases h192 : p < 965001
  · exact FourCubeCertificates.PrimeExtra152.checked p (by omega) h192 hp
  by_cases h193 : p < 970001
  · exact FourCubeCertificates.PrimeExtra153.checked p (by omega) h193 hp
  by_cases h194 : p < 975001
  · exact FourCubeCertificates.PrimeExtra154.checked p (by omega) h194 hp
  by_cases h195 : p < 980001
  · exact FourCubeCertificates.PrimeExtra155.checked p (by omega) h195 hp
  by_cases h196 : p < 985001
  · exact FourCubeCertificates.PrimeExtra156.checked p (by omega) h196 hp
  by_cases h197 : p < 990001
  · exact FourCubeCertificates.PrimeExtra157.checked p (by omega) h197 hp
  by_cases h198 : p < 995001
  · exact FourCubeCertificates.PrimeExtra158.checked p (by omega) h198 hp
  exact FourCubeCertificates.PrimeExtra159.checked p (by omega) (by omega) hp


theorem classification_through_1000000 (k : ℕ) (hk : k≤1000000) :
    IsTerm k ↔ k ∉ exceptions :=
  classification_up_to 1000000 primes_through_1000000 k hk

theorem enumeration_through_999979 (n : ℕ) (hn : 50<n) (hB : n≤999979) :
    a n=n+21 :=
  enumeration_up_to 1000000 primes_through_1000000 n hn (by omega)

theorem enumeration_iff_primes_above_1000000 :
    (∀ n : ℕ, 50<n → a n=n+21) ↔
      (∀ p : ℕ, p.Prime → 1000000<p → IsTerm p) := by
  rw [enumeration_iff_primes_above 1000000 primes_through_1000000]
  constructor
  · intro h p hp hB
    exact h p hp (by omega) hB
  · intro h p hp _ hB
    exact h p hp hB

theorem term_201661 : IsTerm 201661 := by
  refine ⟨609, 1885, 51967, 200504, ?_⟩
  norm_num

theorem prime_201661 : Nat.Prime 201661 := by norm_num

theorem obstruction_residue_201661 : 201661%5640=4261 := by decide

end FourPositiveCubes
