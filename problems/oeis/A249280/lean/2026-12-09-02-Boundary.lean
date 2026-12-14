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
