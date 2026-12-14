import Mathlib
namespace OMA.S_oeis_a249280
def revAdd (m : ℕ) : ℕ := m + Nat.ofDigits 10 (Nat.digits 10 m).reverse
def IsPandigital (m : ℕ) : Prop := ∀ d < 10, d ∈ Nat.digits 10 m
end OMA.S_oeis_a249280

open OMA.S_oeis_a249280

namespace ReverseAddInvestigation

lemma ofDigits_eq_zero_iff (L : List ℕ) :
    Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [Nat.ofDigits_cons, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right (fun _ => ih)

lemma reverse_positive (n : ℕ) (hn : 0 < n) :
    0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse := by
  by_contra h
  have hzero : Nat.ofDigits 10 (Nat.digits 10 n).reverse = 0 := by omega
  have hdigits := (ofDigits_eq_zero_iff _).mp hzero
  have horig : Nat.ofDigits 10 (Nat.digits 10 n) = 0 :=
    (ofDigits_eq_zero_iff _).mpr (fun d hd => hdigits d (List.mem_reverse.mpr hd))
  rw [Nat.ofDigits_digits] at horig
  omega

lemma revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n := by
  have h := reverse_positive n hn
  unfold revAdd
  omega

lemma iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hp : 0 < revAdd^[k] n := by omega
    have h := revAdd_gt _ hp
    omega

lemma orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono (fun k => revAdd^[k] n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [Function.iterate_succ_apply']
  apply revAdd_gt
  have h := iterate_lower_bound n k hn
  omega

lemma target_iff_uniform :
    ((∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, IsPandigital (revAdd^[k] n)) ∧
      (∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n))) ↔
      ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n) := by
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨c, hc⟩ := h
    intro n hn
    obtain ⟨k, _, hk⟩ := hc n hn
    exact ⟨k, hk⟩

end ReverseAddInvestigation

namespace ReverseAddCarry

def nextCarry (s c : ℕ) : ℕ := (s + c) / 10
def outputDigit (s c : ℕ) : ℕ := (s + c) % 10

lemma carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : nextCarry s c ≤ 1 := by
  unfold nextCarry
  omega

lemma digit_lt_ten (s c : ℕ) : outputDigit s c < 10 := by
  unfold outputDigit
  omega

lemma column_equation (s c : ℕ) :
    outputDigit s c + 10 * nextCarry s c = s + c := by
  exact Nat.mod_add_div (s+c) 10

lemma carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
    nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1 := by
  unfold nextCarry
  split_ifs <;> omega

lemma mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
    outputDigit s c = outputDigit s d ∨
    outputDigit s c + 1 = outputDigit s d ∨
    outputDigit s d + 1 = outputDigit s c ∨
    (outputDigit s c = 0 ∧ outputDigit s d = 9) ∨
    (outputDigit s c = 9 ∧ outputDigit s d = 0) := by
  unfold outputDigit
  omega

lemma equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18)
    (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) : nextCarry s c = nextCarry s d := by
  rw [carry_cases hs hc, carry_cases hs hd]
  split_ifs <;> rfl

lemma zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
    outputDigit s c = 0 ↔ (s = 0 ∧ c = 0) ∨ (s = 9 ∧ c = 1) ∨ (s = 10 ∧ c = 0) := by
  unfold outputDigit
  omega

end ReverseAddCarry

namespace ReverseAddPairs

def mirrorValue (L : List ℕ) : ℕ := Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse

lemma mirrorValue_outer (a b : ℕ) (L : List ℕ) :
    mirrorValue (a :: (L ++ [b])) = a + b + 10 * mirrorValue L + 10^(L.length+1) * (a+b) := by
  simp [mirrorValue, Nat.ofDigits_append, Nat.ofDigits_cons, pow_succ]

  ring

lemma pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
    ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a+b=s ∧ (0<s → 0<b) := by
  have h : ∀ d : Fin 4, (d.val = 2 ∨ d.val = 3) →
      ∀ s : Fin 19, ∃ a : Fin 10, ∃ b : Fin 10,
        a.val ≠ d.val ∧ b.val ≠ d.val ∧ a.val+b.val=s.val ∧ (0<s.val → 0<b.val) := by
    decide +kernel
  obtain ⟨a,b,ha,hb,hab,hbp⟩ := h ⟨d,by omega⟩ hd ⟨s,by omega⟩
  exact ⟨a.val,a.isLt,b.val,b.isLt,ha,hb,hab,hbp⟩

lemma exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
    ∃ d W, (d = 2 ∨ d = 3) ∧ W.length = L.length ∧
      (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧ mirrorValue W = mirrorValue L ∧
      (∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0) := by
  induction L using List.bidirectionalRecOn with
  | H0 => exact ⟨2,[],Or.inl rfl,rfl,by simp,rfl,by simp⟩
  | H1 a =>
    by_cases ha : a = 2
    · refine ⟨3,[a],Or.inr rfl,rfl,?_,rfl,?_⟩
      · simp only [List.mem_singleton, forall_eq, ne_eq]
        exact ⟨digits a (by simp),by omega⟩
      · simp
    · refine ⟨2,[a],Or.inl rfl,rfl,?_,rfl,?_⟩
      · simpa using And.intro (digits a (by simp)) ha
      · simp
  | Hn a L b ih =>
    have da : a < 10 := digits a (by simp)
    have db : b < 10 := digits b (by simp)
    obtain ⟨d,W,hd,hlen,hW,hval,hlast⟩ := ih (fun x hx => digits x (by simp [hx]))
    obtain ⟨x,hx,y,hy,hxd,hyd,hxy,hyp⟩ := pair_choice d (a+b) hd (by omega)
    refine ⟨d,x :: (W ++ [y]),hd,by simp [hlen],?_,?_,?_⟩
    · intro z hz
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hz | rfl
      · exact ⟨hx,hxd⟩
      · exact hW z hz
      · exact ⟨hy,hyd⟩
    · rw [mirrorValue_outer, mirrorValue_outer, hxy, hlen, hval]
    · intro hL hW h
      simp only [← List.cons_append, List.getLast_concat] at h ⊢
      exact (hyp (by omega)).ne'

lemma exists_missing_seed (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
      revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m) := by
  obtain ⟨d,W,hd,hlen,hW,hval,hlast⟩ := exists_missing_word (Nat.digits 10 n)
    (fun a ha => Nat.digits_lt_base (by decide) ha)
  have hL : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hWne : W ≠ [] := by
    intro h
    have h0 : (Nat.digits 10 n).length = 0 := by simpa [h] using hlen.symm
    exact hL (List.length_eq_zero_iff.mp h0)
  have hdigits : Nat.digits 10 (Nat.ofDigits 10 W) = W := by
    apply Nat.digits_ofDigits _ (by decide) _ (fun a ha => (hW a ha).1)
    intro h
    exact hlast hL h (Nat.getLast_digit_ne_zero 10 hn.ne')
  refine ⟨Nat.ofDigits 10 W,?_,by simpa [hdigits] using hlen,?_,?_⟩
  · apply Nat.pos_of_ne_zero
    apply Nat.digits_ne_nil_iff_ne_zero.mp
    rwa [hdigits]
  · unfold revAdd
    rw [hdigits]
    simpa only [mirrorValue, Nat.ofDigits_digits] using hval
  · rw [hdigits]
    rcases hd with rfl | rfl
    · exact Or.inl (fun h => (hW 2 h).2 rfl)
    · exact Or.inr (fun h => (hW 3 h).2 rfl)

lemma iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n)
    {k : ℕ} (hk : 0 < k) : revAdd^[k] m = revAdd^[k] n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Function.iterate_succ_apply, h]

lemma uniform_iff_missing_two_or_three (c : ℕ) :
    (∀ n : ℕ, 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    (∀ n : ℕ, 0 < n → (2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n) →
      ∃ k < c, IsPandigital (revAdd^[k] n)) := by
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n hn
    obtain ⟨m,hm,_,heq,hmiss⟩ := exists_missing_seed n hn
    obtain ⟨k,hk,hpan⟩ := h m hm hmiss
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst k
      simp only [Function.iterate_zero, id_eq] at hpan
      rcases hmiss with h2 | h3
      · exact h2 (hpan 2 (by decide))
      · exact h3 (hpan 3 (by decide))
    exact ⟨k,hk,by rwa [← iterate_eq_of_first_eq heq hkpos]⟩

end ReverseAddPairs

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

namespace ReverseAddEleven

def mirrorValue (L : List ℕ) : ℕ := Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
lemma mirrorValue_outer (a b : ℕ) (L : List ℕ) :
    mirrorValue (a :: (L ++ [b])) = (a+b)*(1+10^(L.length+1)) + 10*mirrorValue L := by
  simp [mirrorValue, Nat.ofDigits_append, Nat.ofDigits_cons, pow_succ]
  ring

lemma mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ mirrorValue L := by
  induction L using List.bidirectionalRecOn with
  | H0 => simp [mirrorValue]
  | H1 a => simp at h
  | Hn a L b ih =>
    have he : Even L.length := by
      simp only [Nat.even_iff, List.length_cons, List.length_append,
        List.length_nil] at h ⊢
      omega
    obtain ⟨j,hj⟩ := he
    have hp : 10^(L.length+1)%11=10 := by
      rw [hj,← two_mul, pow_succ, pow_mul]
      simp [Nat.mul_mod, Nat.pow_mod]
    have hpdiv : 11 ∣ 1+10^(L.length+1) := by
      apply Nat.dvd_of_mod_eq_zero
      simp [Nat.add_mod,hp]
    rw [mirrorValue_outer]
    exact dvd_add (dvd_mul_of_dvd_right hpdiv _) (dvd_mul_of_dvd_right (ih ⟨j,hj⟩) _)

end ReverseAddEleven

namespace ReverseAddEleven
open OMA.S_oeis_a249280 ReverseAddGrowth

lemma step_length_le (n : ℕ) :
    (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1 := by
  apply (Nat.digits_length_le_iff (by decide : 1<10) _).mpr
  have hn : n < 10^(Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by decide)
  have hr : Nat.ofDigits 10 (Nat.digits 10 n).reverse < 10^(Nat.digits 10 n).length := by
    simpa using Nat.ofDigits_lt_base_pow_length (by decide : 1<10)
      (fun d hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd))
  unfold revAdd
  rw [pow_succ]
  omega

lemma even_length_within_five (n : ℕ) (hn : 0 < n) :
    ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length := by
  by_contra! h
  let len (k : ℕ) := (Nat.digits 10 (revAdd^[k] n)).length
  have hp (k : ℕ) (hk : k ≤ 5) : len k % 2 = 1 := by
    have hh := h k hk
    rw [Nat.even_iff] at hh
    change len k % 2 ≠ 0 at hh
    omega
  have hmono : Monotone len := by
    intro i j hij
    exact Nat.le_length_digits_le 10 _ _ (iterates_mono n hij)
  have hu (k : ℕ) : len (k+1) ≤ len k+1 := by
    dsimp only [len]
    rw [Function.iterate_succ_apply']
    exact step_length_le _
  have same (k : ℕ) (hk : k ≤ 5) : len k = len 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := ih (by omega)
      have hl := hmono (Nat.le_succ k)
      have hh := hu k
      have hpk := hp k (by omega)
      have hps := hp (k+1) hk
      simp only [Nat.succ_eq_add_one] at hl ⊢
      omega
  have hlenpos : 0 < len 0 := by
    change 0 < (Nat.digits 10 n).length
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
  have hlo : 10^(len 0-1) ≤ n := by
    apply (Nat.lt_digits_length_iff (by decide : 1<10) n).mp
    change len 0-1 < len 0
    omega
  have hg := growth_within_five (len 0-1) n hlo
  rw [Nat.sub_add_cancel (by omega : 1 ≤ len 0)] at hg
  have hl := (Nat.lt_digits_length_iff (by decide : 1<10) (revAdd^[5] n)).mpr hg
  change len 0 < len 5 at hl
  have he := same 5 (by decide)
  omega

lemma multiple_eleven_within_six (n : ℕ) (hn : 0 < n) :
    ∃ k ≤ 6, 11 ∣ revAdd^[k] n := by
  obtain ⟨k,hk,he⟩ := even_length_within_five n hn
  refine ⟨k+1,by omega,?_⟩
  rw [Function.iterate_succ_apply']
  simpa only [mirrorValue, revAdd, Nat.ofDigits_digits] using
    mirror_even (Nat.digits 10 (revAdd^[k] n)) he

end ReverseAddEleven

namespace ReverseAddEleven
open OMA.S_oeis_a249280 ReverseAddGrowth

lemma uniform_iff_multiples_of_eleven :
    (∃ c : ℕ, ∀ n : ℕ, 0<n → ∃ k<c, IsPandigital (revAdd^[k] n)) ↔
    (∃ c : ℕ, ∀ n : ℕ, 0<n → 11∣n → ∃ k<c, IsPandigital (revAdd^[k] n)) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,fun n hn _ => hc n hn⟩
  · rintro ⟨c,hc⟩
    refine ⟨c+6,?_⟩
    intro n hn
    obtain ⟨j,hj,hdiv⟩ := multiple_eleven_within_six n hn
    have hpos : 0 < revAdd^[j] n := hn.trans_le (iterates_mono n (Nat.zero_le j))
    obtain ⟨k,hk,hpan⟩ := hc _ hpos hdiv
    refine ⟨k+j,by omega,?_⟩
    simpa only [Function.iterate_add_apply] using hpan

end ReverseAddEleven

namespace ReverseAddEleven
open OMA.S_oeis_a249280

lemma six_steps_sharp :
    (∀ k < 6, ¬ 11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100 := by
  have h : ∀ k : Fin 6, ¬ 11 ∣ revAdd^[k.val] 100 := by decide +kernel
  exact ⟨fun k hk => h ⟨k,hk⟩,by decide +kernel⟩

lemma five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000 := by
  decide +kernel

end ReverseAddEleven

namespace ReverseAddCarryEval

def normalize : List ℕ → ℕ → List ℕ
  | [], c => if c = 0 then [] else [c]
  | s :: ss, c => (s+c)%10 :: normalize ss ((s+c)/10)

lemma normalize_value (L : List ℕ) (c : ℕ) :
    Nat.ofDigits 10 (normalize L c) = Nat.ofDigits 10 L + c := by
  induction L generalizing c with
  | nil => simp only [normalize, Nat.ofDigits_nil]; split_ifs with h <;> simp [h]
  | cons s ss ih =>
    simp only [normalize, Nat.ofDigits_cons, ih]
    have h := Nat.mod_add_div (s+c) 10
    omega

lemma normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) :
    ∀ a ∈ normalize L c, a < 10 := by
  induction L generalizing c with
  | nil =>
    simp only [normalize]
    split_ifs
    · simp
    · simp only [List.mem_singleton, forall_eq]
      omega
  | cons s ss ih =>
    have hs0 : s ≤ 18 := hs s (by simp)
    have hcarry : (s+c)/10 ≤ 1 := by omega
    simp only [normalize, List.mem_cons]
    intro a ha
    rcases ha with rfl | ha
    · omega
    · exact ih _ (fun t ht => hs t (by simp [ht])) hcarry a ha

lemma normalize_mirrored_value (L : List ℕ) :
    Nat.ofDigits 10 (normalize (L.zipWith (·+·) L.reverse) 0) =
      Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse := by
  rw [normalize_value, Nat.add_zero]
  exact (Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp)).symm

end ReverseAddCarryEval

namespace ReverseAddCertificates

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ce0bb038571b8ff573cf09d6765a983ab676c87/reductions/oeis-a249280.R1.lean#L898-L941 (via LTS Wiki)
/-- Verify a complete first-hit certificate for any prescribed collection of decimal digits. -/
private theorem verify_delay (wanted : List ℕ) (d k n : ℕ) :
    let places : ℕ → ℕ → List ℕ := Nat.rec (fun _ => [])
      (fun _ prior z => if z=0 then [] else z%10 :: prior (z/10))
    let allPresent (ds : List ℕ) := wanted.all fun digit => ds.contains digit
    let hit : ℕ → ℕ → Bool := Nat.rec (fun z => decide (z<10^d) && allPresent (places d z))
      (fun _ prior z => decide (z<10^d) && !(allPresent (places d z)) &&
        prior (z + Nat.ofDigits 10 (places d z).reverse))
    hit k n = true →
      (∀ j : ℕ, j < k → ¬ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧
      (∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)) := by
  intro places allPresent hit checked
  have correct (b z : ℕ) (h : z < 10^b) : places b z = Nat.digits 10 z := by
    induction b generalizing z with
    | zero =>
      have : z = 0 := by simpa using h
      simp [places,this]
    | succ b ih =>
      by_cases hz : z=0
      · simp [places,hz]
      · change (if z = 0 then [] else z%10 :: places b (z/10)) = _
        rw [if_neg hz, Nat.digits_eq_cons_digits_div (by decide) hz, ih]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa only [pow_succ] using h)
  have all_iff (ds : List ℕ) : allPresent ds = true ↔ ∀ t ∈ wanted, t ∈ ds := by
    simp [allPresent]
  induction k generalizing n with
  | zero =>
    change (decide (n<10^d) && allPresent (places d n)) = true at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨by omega, (all_iff _).mp (correct d n checked.1 ▸ checked.2)⟩
  | succ k ih =>
    change (decide (n<10^d) && !(allPresent (places d n)) &&
      hit k (n + Nat.ofDigits 10 (places d n).reverse)) = true at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    rw [correct d n checked.1.1] at checked
    have hn := ih (revAdd n) checked.2
    refine ⟨?_, by simpa only [Function.iterate_succ_apply] using hn.2⟩
    intro j hj
    cases j with
    | zero =>
      intro h
      have ht := (all_iff _).mpr h
      simp [checked.1.2] at ht
    | succ j =>
      simpa only [Function.iterate_succ_apply] using hn.1 j (by omega)

theorem first_hit_71_1909530004030 :
    (∀ k : ℕ, k < 71 → ¬ IsPandigital (revAdd^[k] 1909530004030)) ∧
      IsPandigital (revAdd^[71] 1909530004030) := by
  simpa only [IsPandigital, List.mem_range] using
    verify_delay (List.range 10) 64 71 1909530004030 (by decide +kernel)

theorem first_hit_68_19194993409160 :
    (∀ k : ℕ, k < 68 → ¬ IsPandigital (revAdd^[k] 19194993409160)) ∧
      IsPandigital (revAdd^[68] 19194993409160) := by
  simpa only [IsPandigital, List.mem_range] using
    verify_delay (List.range 10) 64 68 19194993409160 (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ce0bb038571b8ff573cf09d6765a983ab676c87/reductions/oeis-a249280.R1.lean#L943-L947 (via LTS Wiki)
theorem first_hit_75_10205893945 :
    (∀ k : ℕ, k < 75 → ¬ IsPandigital (revAdd^[k] 10205893945)) ∧
      IsPandigital (revAdd^[75] 10205893945) := by
  simpa only [IsPandigital, List.mem_range] using
    verify_delay (List.range 10) 64 75 10205893945 (by decide +kernel)

theorem first_hit_67_191889680400170 :
    (∀ k : ℕ, k < 67 → ¬ IsPandigital (revAdd^[k] 191889680400170)) ∧
      IsPandigital (revAdd^[67] 191889680400170) := by
  simpa only [IsPandigital, List.mem_range] using
    verify_delay (List.range 10) 64 67 191889680400170 (by decide +kernel)

theorem first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
    (∀ k : ℕ, k < 73 → ¬ IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
      IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140) := by
  simpa only [IsPandigital, List.mem_range] using
    verify_delay (List.range 10) 128 73 4998140000000000000000000000000000000000000000000000000000004998140 (by decide +kernel)

end ReverseAddCertificates


namespace ReverseAddBoundary
open OMA.S_oeis_a249280

def fixedReverse (r a : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digitsAppend 10 r a).reverse

lemma padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length=r)
    (hd : ∀ d ∈ W, d<10) : Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W := by
  exact (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1<10) r).1 ⟨hl,hd⟩

lemma low_word (r : ℕ) (W : List ℕ) (hr : r≤W.length) (hd : ∀ d∈W, d<10) :
    Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10^r) = W.take r := by
  rw [Nat.ofDigits_mod_pow_eq_ofDigits_take r (by decide) W hd]
  apply padded_of_word
  · simp [List.length_take, Nat.min_eq_left hr]
  · exact fun d h => hd d (List.mem_of_mem_take h)

lemma high_word (r : ℕ) (W : List ℕ) (hr : r≤W.length) (hd : ∀ d∈W, d<10) :
    Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10^(W.length-r)) = W.drop (W.length-r) := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) W hd]
  apply padded_of_word
  · simp [List.length_drop, Nat.sub_sub_self hr]
  · exact fun d h => hd d (List.mem_of_mem_drop h)

lemma reverse_low_high (r : ℕ) (W : List ℕ) (hr : r≤W.length) (hd : ∀ d∈W, d<10) :
    Nat.ofDigits 10 W.reverse % 10^r = fixedReverse r (Nat.ofDigits 10 W / 10^(W.length-r)) ∧
    Nat.ofDigits 10 W.reverse / 10^(W.length-r) = fixedReverse r (Nat.ofDigits 10 W % 10^r) := by
  have hrev : ∀ d∈W.reverse, d<10 := fun d h => hd d (List.mem_reverse.mp h)
  constructor
  · rw [Nat.ofDigits_mod_pow_eq_ofDigits_take r (by decide) W.reverse hrev,
      List.take_reverse, fixedReverse, high_word r W hr hd]
  · rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) W.reverse hrev,
      List.drop_reverse, fixedReverse, low_word r W hr hd]
    simp only [Nat.sub_sub_self hr]

lemma boundary_step (n r : ℕ) (hr : r≤(Nat.digits 10 n).length) :
    let L := (Nat.digits 10 n).length
    let a := n % 10^r
    let b := n / 10^(L-r)
    ∃ c≤1, revAdd n % 10^r = (a+fixedReverse r b)%10^r ∧
      revAdd n / 10^(L-r) = b+fixedReverse r a+c := by
  intro L a b
  have he := reverse_low_high r (Nat.digits 10 n) hr
    (fun d h => Nat.digits_lt_base (by decide) h)
  simp only [Nat.ofDigits_digits] at he
  let q := 10^(L-r)
  let R := Nat.ofDigits 10 (Nat.digits 10 n).reverse
  let c := if q ≤ n%q+R%q then 1 else 0
  refine ⟨c,by dsimp [c]; split_ifs <;> omega,?_,?_⟩
  · unfold revAdd
    rw [Nat.add_mod,he.1]
  · unfold revAdd
    rw [Nat.add_div (by positivity),he.2]

lemma boundary_digits_hit (n r : ℕ) (hr : r≤(Nat.digits 10 n).length)
    (hh : ∀ d<10, d ∈ Nat.digitsAppend 10 r (n%10^r) ∨
      d ∈ Nat.digitsAppend 10 r (n/10^((Nat.digits 10 n).length-r))) : IsPandigital n := by
  have hd : ∀ d∈Nat.digits 10 n, d<10 := fun d h => Nat.digits_lt_base (by decide) h
  have hl := low_word r (Nat.digits 10 n) hr hd
  have hu := high_word r (Nat.digits 10 n) hr hd
  simp only [Nat.ofDigits_digits] at hl hu
  intro d h
  rcases hh d h with ha | hb
  · rw [hl] at ha
    exact List.mem_of_mem_take ha
  · rw [hu] at hb
    exact List.mem_of_mem_drop hb

end ReverseAddBoundary

namespace ReverseAddBoundary
open OMA.S_oeis_a249280

def ends (r n : ℕ) : ℕ × ℕ :=
  (n%10^r, n/10^((Nat.digits 10 n).length-r))

def nextEnds (r c : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ :=
  let v := ab.2+fixedReverse r ab.1+c
  ((ab.1+fixedReverse r ab.2)%10^r, if v<10^r then v else v/10)

lemma boundary_simulation (n r : ℕ) (hr : r≤(Nat.digits 10 n).length) :
    ∃ c≤1, ends r (revAdd n) = nextEnds r c (ends r n) := by
  obtain ⟨c,hc,hlo,hhi⟩ := boundary_step n r hr
  refine ⟨c,hc,?_⟩
  apply Prod.ext
  · exact hlo
  · dsimp only [ends, nextEnds]
    let L := (Nat.digits 10 n).length
    let v := n/10^(L-r)+fixedReverse r (n%10^r)+c
    change revAdd n / 10^((Nat.digits 10 (revAdd n)).length-r) =
      if v<10^r then v else v/10
    change revAdd n / 10^(L-r) = v at hhi
    have hq : 0 < (10:ℕ)^(L-r) := by positivity
    have hprod : 10^r * 10^(L-r) = 10^L := by
      rw [← pow_add, Nat.add_sub_of_le hr]
    have hmono : L ≤ (Nat.digits 10 (revAdd n)).length :=
      Nat.le_length_digits_le 10 _ _ (Nat.le_add_right n _)
    have hup := ReverseAddEleven.step_length_le n
    by_cases hv : v<10^r
    · rw [if_pos hv]
      have hlt : revAdd n < 10^L := by
        rw [← hprod]
        apply (Nat.div_lt_iff_lt_mul hq).mp
        rwa [hhi]
      have hlen : (Nat.digits 10 (revAdd n)).length = L := by
        have hh := (Nat.digits_length_le_iff (by decide : 1<10) (revAdd n)).mpr hlt
        omega
      rwa [hlen]
    · rw [if_neg hv]
      have hge : 10^L ≤ revAdd n := by
        rw [← hprod]
        apply (Nat.le_div_iff_mul_le hq).mp
        rw [hhi]
        omega
      have hlen : (Nat.digits 10 (revAdd n)).length = L+1 := by
        have hh := (Nat.lt_digits_length_iff (by decide : 1<10) (revAdd n)).mpr hge
        change (Nat.digits 10 (revAdd n)).length ≤ L+1 at hup
        omega
      rw [hlen,show L+1-r=(L-r)+1 by omega,pow_succ,
        ← Nat.div_div_eq_div_mul,hhi]

end ReverseAddBoundary

namespace ReverseAddBoundary
open OMA.S_oeis_a249280

def hits (r : ℕ) (ab : ℕ × ℕ) : Bool :=
  (List.range 10).all fun d =>
    (Nat.digitsAppend 10 r ab.1 ++ Nat.digitsAppend 10 r ab.2).contains d

def avoids (r : ℕ) : ℕ → (ℕ × ℕ) → Bool
  | 0, ab => !hits r ab
  | t+1, ab => !hits r ab &&
      (avoids r t (nextEnds r 0 ab) || avoids r t (nextEnds r 1 ab))

lemma hits_implies_pandigital (n r : ℕ) (hr : r≤(Nat.digits 10 n).length)
    (h : hits r (ends r n) = true) : IsPandigital n := by
  apply boundary_digits_hit n r hr
  simpa [hits,ends] using h

lemma avoidance_projects (n r T : ℕ) (hr : r≤(Nat.digits 10 n).length)
    (ha : ∀ k≤T, ¬ IsPandigital (revAdd^[k] n)) : avoids r T (ends r n) = true := by
  have hn : ¬ IsPandigital n := by simpa using ha 0 (by omega)
  have hhit : hits r (ends r n) = false := by
    cases hh : hits r (ends r n) with
    | false => rfl
    | true => exact (hn (hits_implies_pandigital n r hr hh)).elim
  induction T generalizing n with
  | zero => simp [avoids,hhit]
  | succ T ih =>
    have hwidth : r≤(Nat.digits 10 (revAdd n)).length :=
      hr.trans (Nat.le_length_digits_le 10 _ _ (Nat.le_add_right _ _))
    have hnext : ∀ k≤T, ¬ IsPandigital (revAdd^[k] (revAdd n)) := by
      intro k hk
      simpa only [Function.iterate_succ_apply] using ha (k+1) (by omega)
    obtain ⟨c,hc,he⟩ := boundary_simulation n r hr
    have hrec := ih (revAdd n) hwidth hnext
      (by simpa using hnext 0 (by omega))
      (by cases hh : hits r (ends r (revAdd n)) with
          | false => rfl
          | true => exact (hnext 0 (by omega) (hits_implies_pandigital _ _ hwidth hh)).elim)
    rw [he] at hrec
    have hc' : c=0 ∨ c=1 := by omega
    rcases hc' with rfl | rfl <;> simp [avoids,hhit,hrec]

lemma hitting_of_boundary_test (n r T : ℕ) (hr : r≤(Nat.digits 10 n).length)
    (ht : avoids r T (ends r n) = false) : ∃ k≤T, IsPandigital (revAdd^[k] n) := by
  by_contra! h
  have hh := avoidance_projects n r T hr h
  simp [ht] at hh

end ReverseAddBoundary

namespace ReverseAddBoundary
open OMA.S_oeis_a249280

lemma ends_bounds (n r : ℕ) (hr : r≤(Nat.digits 10 n).length) (hp : 0<r) :
    (ends r n).1 < 10^r ∧ (ends r n).2 < 10^r ∧ 10^(r-1) ≤ (ends r n).2 := by
  let L := (Nat.digits 10 n).length
  have hq : 0<(10:ℕ)^(L-r) := by positivity
  have hprod : 10^r * 10^(L-r) = 10^L := by rw [← pow_add,Nat.add_sub_of_le hr]
  have hn : n<10^L := Nat.lt_base_pow_length_digits (by decide)
  have hnlo : 10^(L-1)≤n := by
    apply (Nat.lt_digits_length_iff (by decide : 1<10) n).mp
    change L-1<L
    change r≤L at hr
    omega
  refine ⟨Nat.mod_lt _ (by positivity),?_,?_⟩
  · change n/10^(L-r)<10^r
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rwa [hprod]
  · change 10^(r-1)≤n/10^(L-r)
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [← pow_add,show r-1+(L-r)=L-1 by omega]
    exact hnlo

lemma uniform_of_boundary_tests (r T S : ℕ) (hr : 0<r)
    (large : ∀ a b : Fin (10^r), 10^(r-1)≤b.val → avoids r T (a.val,b.val)=false)
    (small : ∀ n : Fin (10^r), 0<n.val → ∃ k≤S, IsPandigital (revAdd^[k] n.val)) :
    ∃ c : ℕ, ∀ n : ℕ, 0<n → ∃ k<c, IsPandigital (revAdd^[k] n) := by
  refine ⟨max T S+1,?_⟩
  intro n hn
  by_cases hsmall : n<10^r
  · obtain ⟨k,hk,hpan⟩ := small ⟨n,hsmall⟩ hn
    exact ⟨k,by have := le_max_right T S; omega,hpan⟩
  · have hlen : r≤(Nat.digits 10 n).length := by
      have h := (Nat.lt_digits_length_iff (by decide : 1<10) n).mpr (by omega : 10^r≤n)
      omega
    obtain ⟨ha,hb,hblo⟩ := ends_bounds n r hlen hr
    have ht := large ⟨(ends r n).1,ha⟩ ⟨(ends r n).2,hb⟩ hblo
    obtain ⟨k,hk,hpan⟩ := hitting_of_boundary_test n r T hlen ht
    exact ⟨k,by have := le_max_left T S; omega,hpan⟩

end ReverseAddBoundary

namespace ReverseAddCertificates
open OMA.S_oeis_a249280
theorem uniform_bound_ge_76 {c : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
    76 ≤ c := by
  obtain ⟨k,hkc,hpan⟩ := h 10205893945 (by omega)
  have hk : 75 ≤ k := by
    by_contra hh
    exact first_hit_75_10205893945.1 k (by omega) hpan
  omega
end ReverseAddCertificates

namespace ReverseAddBoundary
def cycleState : Fin 8 → ℕ × ℕ := ![(1511934797, 1798330205), (6532273768, 9772721357), (4063546547, 1844644371), (5798011028, 9301097975), (1595912067, 1750220695), (7556132638, 9352416647), (5022275177, 1771473320), (5256016948, 9487195526)]
def cycleCarry : Fin 8 → Bool := ![true, false, false, false, true, false, true, false]
def cycleNext (i : Fin 8) : Fin 8 := ⟨(i.val+1)%8, Nat.mod_lt _ (by decide)⟩

theorem cycle_certificate : ∀ i : Fin 8,
    hits 10 (cycleState i) = false ∧
    nextEnds 10 (if cycleCarry i then 1 else 0) (cycleState i) = cycleState (cycleNext i) := by
  decide +kernel

theorem cycle_avoids (T : ℕ) (i : Fin 8) : avoids 10 T (cycleState i) = true := by
  induction T generalizing i with
  | zero => simp [avoids, (cycle_certificate i).1]
  | succ T ih =>
    have hrec := ih (cycleNext i)
    rw [← (cycle_certificate i).2] at hrec
    cases hc : cycleCarry i <;> simp [hc] at hrec <;>
      simp [avoids, (cycle_certificate i).1, hrec]

theorem no_boundary_test_ten (T : ℕ) :
    ¬ (∀ a b : Fin (10^10), 10^9 ≤ b.val → avoids 10 T (a.val,b.val) = false) := by
  intro h
  have hf := h ⟨1511934797, by decide⟩ ⟨1798330205, by decide⟩ (by decide)
  have ht := cycle_avoids T 0
  change avoids 10 T (1511934797,1798330205) = true at ht
  simp [hf] at ht
end ReverseAddBoundary

namespace ReverseAddEleven
open OMA.S_oeis_a249280
lemma word_eleven_iff (L : List ℕ) :
    11 ∣ Nat.ofDigits 10 L ↔ (11 : ℤ) ∣ (L.map (fun x : ℕ => (x : ℤ))).alternatingSum := by
  rw [← Int.natCast_dvd_natCast, Nat.coe_ofDigits]
  have h := Nat.dvd_ofDigits_sub_ofDigits (by norm_num : (11 : ℤ) ∣ 10 - (-1)) L
  rw [Nat.ofDigits_neg_one] at h
  exact dvd_iff_dvd_of_dvd_sub h

lemma reverse_preserves_eleven (n : ℕ) (hn : 11 ∣ n) :
    11 ∣ Nat.ofDigits 10 (Nat.digits 10 n).reverse := by
  apply (word_eleven_iff _).mpr
  have hh := Nat.eleven_dvd_iff.mp hn
  rw [List.map_reverse,List.alternatingSum_reverse]
  simpa [zsmul_eq_mul] using dvd_mul_of_dvd_right hh ((-1 : ℤ)^((Nat.digits 10 n).length+1))

lemma step_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd n :=
  dvd_add hn (reverse_preserves_eleven n hn)

lemma iterate_preserves_eleven (n k : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_preserves_eleven _ ih

theorem all_after_six_divisible_eleven (n k : ℕ) (hk : 6≤k) : 11 ∣ revAdd^[k] n := by
  by_cases hn : n=0
  · subst n
    have h : revAdd 0=0 := by simp [revAdd]
    simp [Function.iterate_fixed h]
  · obtain ⟨j,hj,hd⟩ := multiple_eleven_within_six n (by omega)
    have he : k=k-j+j := by omega
    rw [he,Function.iterate_add_apply]
    exact iterate_preserves_eleven _ _ hd
end ReverseAddEleven

namespace ReverseAddWidth
open OMA.S_oeis_a249280 ReverseAddBoundary ReverseAddEleven ReverseAddGrowth
def credit (e : ℕ) : ℕ :=
  if e≤3 then 0 else if e≤8 then 1 else if e=9 then 2 else if e≤12 then 1 else if e≤17 then 2 else 3
lemma credit_le (e : ℕ) : credit e ≤ 3 := by
  unfold credit
  split_ifs <;> omega
lemma potential_check : ∀ e : Fin 19, ∀ c : Fin 2, 0<e.val →
    2*(if e.val+c.val<10 then 0 else 1) +
      credit (e.val%10 + if e.val+c.val<10 then e.val+c.val else (e.val+c.val)/10)
      ≤ 1+credit e.val := by
  decide +kernel
lemma fixedReverse_one (a : ℕ) (ha : a<10) : fixedReverse 1 a=a := by
  have hh := padded_of_word 1 [a] (by simp) (by simpa using ha)
  have hp : Nat.digitsAppend 10 1 a=[a] := by simpa only [Nat.ofDigits_singleton] using hh
  unfold fixedReverse
  rw [hp,List.reverse_singleton,Nat.ofDigits_singleton]
def width (n : ℕ) := (Nat.digits 10 n).length
def endpoint (n : ℕ) := (ends 1 n).1+(ends 1 n).2

lemma step_potential (n : ℕ) (hn : 0<n) :
    2*width (revAdd n)+credit (endpoint (revAdd n)) ≤ 2*width n+credit (endpoint n)+1 := by
  have hL : 1≤width n := by
    have hh := (Nat.lt_digits_length_iff (by decide : 1<10) n).mpr (by norm_num; omega : 10^0≤n)
    change 1≤(Nat.digits 10 n).length
    omega
  obtain ⟨ha,hb,hblo⟩ := ends_bounds n 1 hL (by decide)
  norm_num only [pow_one, Nat.sub_self, pow_zero] at ha hb hblo
  have hE : 0<endpoint n ∧ endpoint n<19 := by unfold endpoint; omega
  obtain ⟨c,hc,hlo,hhi⟩ := boundary_step n 1 hL
  have hA : fixedReverse 1 (n%10)=n%10 := fixedReverse_one _ (Nat.mod_lt _ (by decide))
  have hB : fixedReverse 1 (n/10^(width n-1))=n/10^(width n-1) := fixedReverse_one _ hb
  norm_num only [pow_one] at hlo hhi
  change revAdd n%10=(n%10+fixedReverse 1 (n/10^(width n-1)))%10 at hlo
  rw [hB] at hlo
  change revAdd n%10=endpoint n%10 at hlo
  change revAdd n/10^(width n-1)=n/10^(width n-1)+fixedReverse 1 (n%10)+c at hhi
  rw [hA] at hhi
  have hhigh : revAdd n/10^(width n-1)=endpoint n+c := by
    simpa only [endpoint,ends,pow_one,width,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hhi
  have hp : 10^(width n-1)*10=10^(width n) := by
    rw [← pow_succ]; congr 1; omega
  have hq : 0<10^(width n-1) := by positivity
  have hm : width n≤width (revAdd n) := Nat.le_length_digits_le 10 _ _ (Nat.le_add_right _ _)
  have hu : width (revAdd n)≤width n+1 := step_length_le n
  have hlen : width (revAdd n)=width n+(if endpoint n+c<10 then 0 else 1) := by
    split_ifs with h
    · have hv : revAdd n<10^(width n) := by
        rw [← hp]
        simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hq).mp (by rw [hhigh]; exact h)
      have hl := (Nat.digits_length_le_iff (by decide : 1<10) (revAdd n)).mpr hv
      change width (revAdd n)≤width n at hl
      omega
    · have hv : 10^(width n)≤revAdd n := by
        rw [← hp,Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hq).mp (by rw [hhigh]; omega)
      have hl := (Nat.lt_digits_length_iff (by decide : 1<10) (revAdd n)).mpr hv
      change width n<width (revAdd n) at hl
      omega
  have he : endpoint (revAdd n) = endpoint n%10 +
      if endpoint n+c<10 then endpoint n+c else (endpoint n+c)/10 := by
    change revAdd n%10 + revAdd n/10^(width (revAdd n)-1) = _
    rw [hlo,hlen]
    split_ifs with h
    · simp only [Nat.add_zero,hhigh]
    · rw [Nat.add_sub_cancel,← hp,← Nat.div_div_eq_div_mul,hhigh]
  have hpot := potential_check ⟨endpoint n,hE.2⟩ ⟨c,by omega⟩ hE.1
  change 2*(if endpoint n+c<10 then 0 else 1)+credit (endpoint n%10+if endpoint n+c<10 then endpoint n+c else (endpoint n+c)/10) ≤ 1+credit (endpoint n) at hpot
  rw [he,hlen]
  omega
lemma iterate_potential (n k : ℕ) (hn : 0<n) :
    2*width (revAdd^[k] n)+credit (endpoint (revAdd^[k] n)) ≤
      2*width n+credit (endpoint n)+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0<revAdd^[k] n := hn.trans_le (by simpa using iterates_mono n (Nat.zero_le k))
    have hs := step_potential (revAdd^[k] n) hp
    rw [Function.iterate_succ_apply']
    omega

theorem width_upper_bound (n k : ℕ) (hn : 0<n) :
    (Nat.digits 10 (revAdd^[k] n)).length ≤ (Nat.digits 10 n).length+(k+3)/2 := by
  have h := iterate_potential n k hn
  have hc := credit_le (endpoint n)
  change width (revAdd^[k] n)≤width n+(k+3)/2
  omega
end ReverseAddWidth

namespace ReverseAddWidth
open OMA.S_oeis_a249280 ReverseAddGrowth
theorem width_lower_bound (n k : ℕ) (hn : 0<n) :
    (Nat.digits 10 n).length+k/5 ≤ (Nat.digits 10 (revAdd^[k] n)).length := by
  have hL : 0<(Nat.digits 10 n).length :=
    (Nat.lt_digits_length_iff (by decide : 1<10) n).mpr (by norm_num; omega : 10^0≤n)
  have hnlo : 10^((Nat.digits 10 n).length-1)≤n :=
    (Nat.lt_digits_length_iff (by decide : 1<10) n).mp (by omega)
  have hg := growth_blocks ((Nat.digits 10 n).length-1) n (k/5) hnlo
  have hm : revAdd^[5*(k/5)] n≤revAdd^[k] n := iterates_mono n (by omega)
  have hl := (Nat.lt_digits_length_iff (by decide : 1<10) (revAdd^[k] n)).mpr (hg.trans hm)
  omega
end ReverseAddWidth

namespace ReverseAddCopies
open OMA.S_oeis_a249280
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ce0bb038571b8ff573cf09d6765a983ab676c87/reductions/oeis-a249280.R1.lean#L26-L31 (via LTS Wiki)
theorem digits_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
    Nat.digits 10 (n+10^s*n) =
      Nat.digits 10 n ++ List.replicate (s-(Nat.digits 10 n).length) 0 ++ Nat.digits 10 n := by
  have h := Nat.digits_append_zeroes_append_digits (b:=10) (n:=n)
    (k:=s-(Nat.digits 10 n).length) (by decide) hn
  simpa only [Nat.add_sub_of_le hs] using h.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ce0bb038571b8ff573cf09d6765a983ab676c87/reductions/oeis-a249280.R1.lean#L33-L39 (via LTS Wiki)
theorem rev_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
    Nat.ofDigits 10 (Nat.digits 10 (n+10^s*n)).reverse =
      Nat.ofDigits 10 (Nat.digits 10 n).reverse + 10^s * Nat.ofDigits 10 (Nat.digits 10 n).reverse := by
  rw [digits_copy n s hn hs]
  simp only [List.reverse_append,List.reverse_replicate,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,
    List.length_replicate,List.length_reverse,zero_add]
  rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hs]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ce0bb038571b8ff573cf09d6765a983ab676c87/reductions/oeis-a249280.R1.lean#L41-L44 (via LTS Wiki)
theorem revAdd_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
    revAdd (n+10^s*n) = revAdd n+10^s*revAdd n := by
  simp only [revAdd,rev_copy n s hn hs]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ce0bb038571b8ff573cf09d6765a983ab676c87/reductions/oeis-a249280.R1.lean#L46-L51 (via LTS Wiki)
theorem iterate_mono (n i j : ℕ) (h : i≤j) :
    revAdd^[i] n ≤ revAdd^[j] n := by
  apply monotone_nat_of_le_succ (f:=fun k => revAdd^[k] n) _ h
  intro k
  rw [Function.iterate_succ_apply']
  exact Nat.le_add_right _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ce0bb038571b8ff573cf09d6765a983ab676c87/reductions/oeis-a249280.R1.lean#L53-L61 (via LTS Wiki)
theorem iterate_copy (n s t k : ℕ) (hn : 0 < n) (hk : k≤t)
    (hs : (Nat.digits 10 (revAdd^[t] n)).length ≤ s) :
    revAdd^[k] (n+10^s*n) = revAdd^[k] n+10^s*(revAdd^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply',revAdd_copy]
    · exact hn.trans_le (iterate_mono n 0 k (by omega))
    · exact (Nat.le_length_digits_le 10 _ _ (iterate_mono n k t (by omega))).trans hs

lemma pandigital_copy (n s : ℕ) (hn : 0<n) (hs : (Nat.digits 10 n).length ≤ s)
    (h : IsPandigital n) : IsPandigital (n+10^s*n) := by
  unfold IsPandigital at *
  rw [digits_copy n s hn hs]
  intro d hd
  simp only [List.mem_append]
  exact Or.inl (Or.inl (h d hd))

lemma power_step (s : ℕ) : revAdd (10^s)=1+10^s := by
  have h1 : Nat.digits 10 1=[1] := by decide
  have hd := Nat.digits_base_pow_mul (b:=10) (k:=s) (m:=1) (by decide) (by decide)
  simp only [Nat.mul_one,h1] at hd
  rw [revAdd,hd,List.reverse_append,List.reverse_replicate,List.reverse_singleton,
    Nat.ofDigits_append,Nat.ofDigits_singleton,Nat.ofDigits_replicate_zero]
  simp [Nat.add_comm]

lemma one_at_thirty_eight : IsPandigital (revAdd^[38] 1) ∧
    (Nat.digits 10 (revAdd^[38] 1)).length ≤ 17 := by
  simp only [IsPandigital, ← List.mem_range]
  decide +kernel

lemma large_power_hit (s : ℕ) (hs : 17 ≤ s) : IsPandigital (revAdd^[39] (10^s)) := by
  have hlen := one_at_thirty_eight.2.trans hs
  have he := iterate_copy 1 s 38 38 (by decide) (by decide) hlen
  simp only [Nat.mul_one] at he
  rw [show 39=38+1 by rfl,Function.iterate_succ_apply,power_step,he]
  exact pandigital_copy _ _ ((by decide : 0<1).trans_le (iterate_mono 1 0 38 (by omega)))
    hlen one_at_thirty_eight.1

def smallPowerHit : Fin 17 → ℕ := ![38,53,48,47,48,32,29,36,42,43,39,38,39,39,39,39,39]
lemma small_power_certificate : ∀ s : Fin 17,
    smallPowerHit s<54 ∧ IsPandigital (revAdd^[smallPowerHit s] (10^s.val)) := by
  simp only [IsPandigital, ← List.mem_range]
  decide +kernel

theorem powers_of_ten_hit_before_54 (s : ℕ) :
    ∃ k<54, IsPandigital (revAdd^[k] (10^s)) := by
  by_cases hs : s<17
  · exact ⟨smallPowerHit ⟨s,hs⟩,(small_power_certificate ⟨s,hs⟩).1,(small_power_certificate ⟨s,hs⟩).2⟩
  · exact ⟨39,by decide,large_power_hit s (by omega)⟩
end ReverseAddCopies

namespace ReverseAddCertificates
open OMA.S_oeis_a249280
theorem first_hit_65_1514996950730000 :
    (∀ k : ℕ, k<65 → ¬IsPandigital (revAdd^[k] 1514996950730000)) ∧
    IsPandigital (revAdd^[65] 1514996950730000) := by
  simpa only [IsPandigital,List.mem_range] using
    verify_delay (List.range 10) 64 65 1514996950730000 (by decide +kernel)
theorem first_hit_53_10 :
    (∀ k : ℕ, k<53 → ¬IsPandigital (revAdd^[k] 10)) ∧
    IsPandigital (revAdd^[53] 10) := by
  simpa only [IsPandigital,List.mem_range] using
    verify_delay (List.range 10) 64 53 10 (by decide +kernel)
end ReverseAddCertificates

namespace ReverseAddBoundary
def outerTen (ab : ℕ × ℕ) : ℕ × ℕ := (ab.1%10^10,ab.2/10)
def extendedCycleState (i : Fin 8) (a b : ℕ) : ℕ × ℕ :=
  ((cycleState i).1+10^10*a,10*(cycleState i).2+b)
def followsCycle : ℕ → Fin 8 → (ℕ × ℕ) → Bool
  | 0,i,ab => decide (outerTen ab=cycleState i) && !hits 11 ab
  | t+1,i,ab => decide (outerTen ab=cycleState i) && !hits 11 ab &&
      (followsCycle t (cycleNext i) (nextEnds 11 0 ab) ||
       followsCycle t (cycleNext i) (nextEnds 11 1 ab))
theorem cycle_cannot_extend_one_column : ∀ a b : Fin 10,
    followsCycle 5 0 (extendedCycleState 0 a.val b.val) = false := by
  decide +kernel
end ReverseAddBoundary
