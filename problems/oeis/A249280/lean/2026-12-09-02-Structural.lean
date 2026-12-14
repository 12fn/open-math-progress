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
