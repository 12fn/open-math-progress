import Mathlib

/-!
# OEIS A225538: reverse-and-add-one process, least n with no palindrome

Source: https://oeis.org/A225538
Credit: @max-otc

Claim (Peter J. C. Moses): the least n with a(n) = 0 are 1895, 1985, 2894, 2984, 3893, 3983.
Stated as: for every n ≤ 3983, a(n) = 0 holds iff n is one of these six numbers.
Conventions: offset 0; n_1 = f(n), n_m = f(n_{m-1}) with f(k) = k+1 + rev(k+1); a(n) is the least m ≥ 1
with n_m a palindrome in base 10, or 0 if there is none.
-/

namespace OMA.S_oeis_a225538

/-- Decimal reversal of a natural number. -/
def rev (k : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 k).reverse

/-- One step: k ↦ (k+1) + rev(k+1). -/
def step (k : ℕ) : ℕ := (k + 1) + rev (k + 1)

/-- Base-10 palindrome predicate. -/
def IsPal (k : ℕ) : Prop := (Nat.digits 10 k).reverse = Nat.digits 10 k

/-- A225538: least m ≥ 1 with step^[m] n a palindrome, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] n) then Nat.find h else 0

end OMA.S_oeis_a225538

open OMA.S_oeis_a225538

namespace Investigation

theorem first_image : step 1895 = 8877 := by decide +kernel

theorem zero_iff_no_pal (n : ℕ) :
    a n = 0 ↔ ∀ m, 0 < m → ¬ IsPal (step^[m] n) := by
  classical
  unfold a
  split_ifs with h
  · obtain ⟨hm, hp⟩ := Nat.find_spec h
    constructor
    · intro he
      omega
    · intro hh
      exact False.elim (hh _ hm hp)
  · simp only [true_iff]
    intro m hm hp
    exact h ⟨m, hm, hp⟩

theorem conjecture_requires_infinite_orbit
    (h : ∀ n : ℕ, n ≤ 3983 →
      (a n = 0 ↔ n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983)) :
    ∀ k : ℕ, ¬ IsPal (step^[k] 8877) := by
  have hz : a 1895 = 0 := (h 1895 (by omega)).2 (Or.inl rfl)
  intro k hp
  have hh := (zero_iff_no_pal 1895).1 hz (k+1) (by omega)
  apply hh
  simpa only [Function.iterate_succ_apply, first_image] using hp


def jump (u : ℕ) := u + rev u + 1

theorem shifted_step (n : ℕ) : step n + 1 = jump (n+1) := rfl

theorem shifted_iterate (k n : ℕ) : step^[k] n + 1 = jump^[k] (n+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', shifted_step, ih]

theorem step_gt (n : ℕ) : n < step n := by
  unfold step
  omega

theorem orbit_lower_bound (k n : ℕ) : n+k ≤ step^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := step_gt (step^[k] n)
    omega


-- The existence of a carry alone is not an inductive invariant.
def CarryFree (n : ℕ) : Prop :=
  ∀ s ∈ (Nat.digits 10 n).zipWith (· + ·) (Nat.digits 10 n).reverse, s < 10

theorem carry_can_disappear : ¬ CarryFree 10501 ∧ CarryFree (jump 10501) := by
  unfold CarryFree
  decide +kernel


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem delayed_palindrome : IsPal (step^[84] 74999299) := by
  unfold IsPal
  decide +kernel


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem delayed_no_earlier : ∀ k : Fin 83, ¬ IsPal (step^[k.val+1] 74999299) := by
  unfold IsPal
  decide +kernel


theorem delayed_value : a 74999299 = 84 := by
  classical
  have h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] 74999299) :=
    ⟨84, by omega, delayed_palindrome⟩
  rw [a, dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by omega, delayed_palindrome⟩, ?_⟩
  intro m hm hpal
  have hp := delayed_no_earlier ⟨m-1, by omega⟩
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hp
  exact hp hpal.2

theorem rev_mod_nine (n : ℕ) : rev n % 9 = n % 9 := by
  unfold rev
  rw [Nat.ofDigits_mod]
  norm_num only at *
  rw [Nat.ofDigits_one, List.sum_reverse]
  exact (Nat.modEq_nine_digits_sum n).symm

theorem step_mod_nine (n : ℕ) : (step n + 2) % 9 = (2 * (n+2)) % 9 := by
  have h := rev_mod_nine (n+1)
  unfold step
  omega

theorem orbit_mod_nine (k n : ℕ) :
    (step^[k] n + 2) % 9 = (2^k * (n+2)) % 9 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', step_mod_nine, Nat.mul_mod, ih]
    rw [← Nat.mul_mod, pow_succ]
    congr 1
    ring


def carryDigits : ℕ → List ℕ → List ℕ × ℕ
  | c, [] => ([], c)
  | c, s :: ss =>
    let t := carryDigits ((s+c)/10) ss
    ((s+c)%10 :: t.1, t.2)

def boundaryNext (s : List ℕ) (r : ℕ) : List ℕ :=
  let lo := (carryDigits 1 s).1
  let hi := carryDigits r s.reverse
  lo.zipWith (· + ·) (if hi.2 = 0 then hi.1.reverse else 1 :: hi.1.reverse)

def boundaryInitial : List ℕ := [6, 4, 18, 18, 7, 15, 10, 12, 10, 5, 4, 0, 2, 8, 6, 1, 1, 7, 8, 3, 6, 8, 9, 7]

def boundaryPath : List ℕ := [1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem boundaryInitial_eq : boundaryInitial =
    ((Nat.digits 10 (jump^[101] 8878)).zipWith (· + ·)
      (Nat.digits 10 (jump^[101] 8878)).reverse).take 24 := by
  decide +kernel

theorem boundaryPath_bits : ∀ r ∈ boundaryPath, r = 0 ∨ r = 1 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem boundaryPath_small :
    ∀ s ∈ boundaryPath.foldl boundaryNext boundaryInitial, s < 10 := by decide +kernel

theorem no_closed_boundary_invariant :
    ¬ ∃ I : Set (List ℕ), boundaryInitial ∈ I ∧
      (∀ s ∈ I, ∀ r, (r = 0 ∨ r = 1) → boundaryNext s r ∈ I) ∧
      (∀ s ∈ I, ∃ d ∈ s, 10 ≤ d) := by
  rintro ⟨I, hinit, hnext, hcarry⟩
  have closed : ∀ (rs : List ℕ), (∀ r ∈ rs, r = 0 ∨ r = 1) →
      ∀ s ∈ I, rs.foldl boundaryNext s ∈ I := by
    intro rs
    induction rs with
    | nil => intro _ s hs; exact hs
    | cons r rs ih =>
      intro hr s hs
      apply ih (fun b hb => hr b (by simp [hb]))
      exact hnext s hs r (hr r (by simp))
  obtain ⟨d, hd, hlarge⟩ := hcarry _ (closed boundaryPath boundaryPath_bits _ hinit)
  have hsmall := boundaryPath_small d hd
  omega



set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem long_delayed_palindrome : IsPal (step^[119] 9444467000005) := by
  unfold IsPal
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem long_delayed_no_earlier : ∀ k : Fin 118, ¬ IsPal (step^[k.val+1] 9444467000005) := by
  unfold IsPal
  decide +kernel

theorem long_delayed_value : a 9444467000005 = 119 := by
  classical
  have h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] 9444467000005) :=
    ⟨119, by omega, long_delayed_palindrome⟩
  rw [a, dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by omega, long_delayed_palindrome⟩, ?_⟩
  intro m hm hpal
  have hp := long_delayed_no_earlier ⟨m-1, by omega⟩
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hp
  exact hp hpal.2



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R1.H1.lean (via LTS Wiki)
def decimalDigits : ℕ → ℕ → List ℕ
  | 0, n => Nat.digits 10 n
  | k + 1, n => if n = 0 then [] else n % 10 :: decimalDigits k (n / 10)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R1.H1.lean (via LTS Wiki)
theorem decimalDigits_eq (k n : ℕ) : decimalDigits k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n = 0
    · simp [decimalDigits, h]
    · rw [decimalDigits, if_neg h, ih, ← Nat.digits_eq_cons_digits_div (by decide) h]

def prefixNonpal : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n =>
    let ds := decimalDigits 8192 n
    if ds.reverse == ds then false else
      prefixNonpal k (n+1+Nat.ofDigits 10 (decimalDigits 8192 (n+1)).reverse)

theorem prefixNonpal_sound (k n : ℕ) (h : prefixNonpal k n = true) :
    ∀ j < k, ¬ IsPal (step^[j] n) := by
  induction k generalizing n with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [prefixNonpal, decimalDigits_eq, beq_iff_eq] at h
    split_ifs at h with hp
    have ht : prefixNonpal k (step n) = true := h
    intro j hj
    cases j with
    | zero => simpa only [Function.iterate_zero_apply, IsPal] using hp
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact ih (step n) ht j (by omega)

end Investigation

namespace Segments
open Investigation
def segment : ℕ → ℕ → ℕ × Bool
  | 0, n => (n, true)
  | k+1, n =>
    let ds := decimalDigits 8192 n
    let ns := n+1+Nat.ofDigits 10 (decimalDigits 8192 (n+1)).reverse
    let t := segment k ns
    (t.1, (ds.reverse != ds) && t.2)

theorem segment_sound (k n t : ℕ) (h : segment k n = (t, true)) :
    step^[k] n = t ∧ ∀ j < k, ¬ IsPal (step^[j] n) := by
  induction k generalizing n with
  | zero => simpa [segment] using h
  | succ k ih =>
    simp only [segment, decimalDigits_eq, Prod.mk.injEq, Bool.and_eq_true,
      bne_iff_ne] at h
    have hn : segment k (step n) = (t,true) := Prod.ext h.1 h.2.2
    obtain ⟨ht, hp⟩ := ih (step n) hn
    refine ⟨?_, ?_⟩
    · simpa only [Function.iterate_succ_apply] using ht
    · intro j hj
      cases j with
      | zero => exact h.2.1
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact hp j (by omega)

def Segment (k n t : ℕ) : Prop :=
  step^[k] n = t ∧ ∀ j < k, ¬ IsPal (step^[j] n)

theorem chain {k l n t u : ℕ} (h : Segment k n t) (g : Segment l t u) :
    Segment (k+l) n u := by
  constructor
  · rw [Nat.add_comm k l, Function.iterate_add_apply, h.1]
    exact g.1
  · intro j hj
    by_cases hjk : j < k
    · exact h.2 j hjk
    · have he : j = (j-k)+k := by omega
      rw [he, Function.iterate_add_apply, h.1]
      exact g.2 (j-k) (by omega)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
def state0 : ℕ := 8877
def state1 : ℕ := 704984240700630548116231122710855035996151390496
def state2 : ℕ := 175351437673058345865523443102993765195467801345409875459255839030024541457855276136584405357
def state3 : ℕ := 4110001394842663831086251492458278965415481580330493862660238611059010601059420562692840439860746245688817552852515911273662485041000103
def state4 : ℕ := 10883305156973997877776935096519477451363480152524195903014904028412012465482614135712148999512065414261745643202137313984104086024241619852532647739256895495677788004796505133879
def state5 : ℕ := 11653597175909173705512505064059580269394283283606403097165657396645853753658232982988653094532215158068607485665956958718504122355012468902803317563573585467037555618013045953932824038729858614595152154963819085826864560
def state6 : ℕ := 6795154433073835825711958938538443300381286816771696306020062242231892150670031242507360682231893968906208212265028922636899594020329204069975462288206622029016109584091322859537151530211760512971411422601305936961767187721840033338467299582175186473793443426965
def state7 : ℕ := 8980452083248097332793254078606482458021922913612333033808101905297517100009009781917329713562113431699867853712598626634307035156782013537541430477262222616741341358452101886415417023377257952282487689962442022563079347181978999100006157925091127973413222273191202198533946057814413983327017432713440798
def state8 : ℕ := 950308303749985916421416111534569511036892656220209961747939178276172183022359942742394079407165323579760333547125910816467188672889625016182303180470905008780750814549316798897603055408146196810499065071413181619426989276791664718109621735432967876422471713881383248339063220281181681781840738259002012657289631114875346111505223618590057303793148
def state9 : ℕ := 1492769957090719674995846488619377875785386624517050331032305318499344835382136425559988251491935639129395643333677624244746176320390644294702222201752135081957653800224341779186647810021658384748836582857220008747572077243313108257649290432257091321307582546093023571547453316787332355504911036530294141998965425532174539343905713502241122051705536583488677684817785538599486927089759076204
def state10 : ℕ := 22196958749209998142732145454689942839141549391104283608971194393293765563729412918218522953872208998640200376130935783416692566181188059061437494964356147766949238603967481976680866780370502629895854347482156844065377247044765228574345749903620497397766907668017477039594185075784055446048484415995979208266518672427763913058400204689979127935031492271031382846555739329340206991627251108405503203724998645454123834080001184786068122
theorem part0 : Segment 100 state0 state1 := segment_sound _ _ _ (by decide +kernel)
theorem part1 : Segment 100 state1 state2 := segment_sound _ _ _ (by decide +kernel)
theorem part2 : Segment 100 state2 state3 := segment_sound _ _ _ (by decide +kernel)
theorem part3 : Segment 100 state3 state4 := segment_sound _ _ _ (by decide +kernel)
theorem part4 : Segment 100 state4 state5 := segment_sound _ _ _ (by decide +kernel)
theorem part5 : Segment 100 state5 state6 := segment_sound _ _ _ (by decide +kernel)
theorem part6 : Segment 100 state6 state7 := segment_sound _ _ _ (by decide +kernel)
theorem part7 : Segment 100 state7 state8 := segment_sound _ _ _ (by decide +kernel)
theorem part8 : Segment 100 state8 state9 := segment_sound _ _ _ (by decide +kernel)
theorem part9 : Segment 100 state9 state10 := segment_sound _ _ _ (by decide +kernel)
theorem orbit_first_thousand : ∀ k < 1000, ¬ IsPal (step^[k] 8877) := by
  have h := chain (chain (chain (chain (chain (chain (chain (chain (chain (part0) part1) part2) part3) part4) part5) part6) part7) part8) part9
  exact h.2
end Segments

namespace Investigation
theorem orbit_first_thousand : ∀ k < 1000, ¬ IsPal (step^[k] 8877) := Segments.orbit_first_thousand
end Investigation

namespace ModularInvestigation

def separatedWord (d : ℕ) (t : List ℕ) : List ℕ :=
  (d :: t) ++ List.replicate (t.length+1) 0 ++ [1]

def mirrorWord (d : ℕ) (t : List ℕ) : List ℕ :=
  (d+1) :: (t ++ [0] ++ t.reverse ++ [d+1])

theorem separated_digits (d : ℕ) (t : List ℕ) (hd : d < 9)
    (ht : ∀ x ∈ t, x < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (separatedWord d t)) = separatedWord d t := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro x hx
    simp only [separatedWord, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_replicate] at hx
    rcases hx with ((rfl | hx) | ⟨_, rfl⟩) | rfl
    · omega
    · exact ht x hx
    · omega
    · omega
  · intro h
    simp [separatedWord, List.append_assoc]

theorem separated_value (d : ℕ) (t : List ℕ) :
    Nat.ofDigits 10 (separatedWord d t) =
      10^(2*(t.length+1)) + d + 10*Nat.ofDigits 10 t := by
  simp [separatedWord, Nat.ofDigits_append, Nat.ofDigits_cons,
    Nat.ofDigits_replicate_zero, two_mul, pow_add, pow_succ]
  ring

theorem separated_palindrome (d : ℕ) (t : List ℕ) (hd : d < 9)
    (ht : ∀ x ∈ t, x < 10) :
    IsPal (Nat.ofDigits 10 (separatedWord d t) + rev (Nat.ofDigits 10 (separatedWord d t))) := by
  have hv : Nat.ofDigits 10 (separatedWord d t) +
      rev (Nat.ofDigits 10 (separatedWord d t)) = Nat.ofDigits 10 (mirrorWord d t) := by
    unfold rev
    rw [separated_digits d t hd ht]
    simp [separatedWord, mirrorWord, List.reverse_append, List.reverse_cons,
      Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_replicate_zero,
      pow_succ]
    ring
  have hp : Nat.digits 10 (Nat.ofDigits 10 (mirrorWord d t)) = mirrorWord d t := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro x hx
      simp only [mirrorWord, List.mem_cons, List.mem_append,
        List.mem_reverse, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | ((hx | rfl) | hx) | rfl
      · omega
      · exact ht x hx
      · omega
      · exact ht x hx
      · omega
    · intro h
      simp [mirrorWord, List.append_assoc]
  unfold IsPal
  rw [hv, hp]
  simp [mirrorWord, List.reverse_append, List.reverse_cons, List.append_assoc]


theorem separated_numeric (k a : ℕ) (ha : a < 10^(k+1)) (hd : a % 10 < 9) :
    IsPal ((10^(2*(k+1)) + a) + rev (10^(2*(k+1)) + a)) := by
  let t := Nat.digitsAppend 10 k (a/10)
  have hdiv : a/10 < 10^k := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
    simpa only [pow_succ] using ha
  have hlen : t.length = k := Nat.length_digitsAppend (by decide) k hdiv
  have ht : ∀ x ∈ t, x < 10 := fun x hx => Nat.lt_of_mem_digitsAppend (by decide) k x hx
  have hv : Nat.ofDigits 10 t = a/10 := by
    simp [t, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hw : Nat.ofDigits 10 (separatedWord (a%10) t) = 10^(2*(k+1)) + a := by
    rw [separated_value, hlen, hv]
    have hh := Nat.mod_add_div a 10
    omega
  have hp := separated_palindrome (a%10) t hd ht
  rwa [hw] at hp

theorem residue_adjustment (m B : ℕ) (hm : 0 < m) (hB : B % 10 = 0) :
    ∃ a, a < 2*m ∧ a % 10 < 9 ∧ (B+a) % m = 8878 % m := by
  let r := (8878+m-B%m)%m
  have hb := Nat.mod_lt B hm
  have hr : r < m := Nat.mod_lt _ hm
  have hc : (B+r)%m = 8878%m := by
    calc
      (B+r)%m = (B%m+(8878+m-B%m))%m := by
        simp only [r, Nat.add_mod, Nat.mod_mod]
      _ = (8878+m)%m := by congr 1; omega
      _ = 8878%m := by simp
  by_cases hlast : r%10 = 9
  · have hmn : m%10 ≠ 0 := by
      intro he
      have hdvd : 10 ∣ m := Nat.dvd_of_mod_eq_zero he
      have hh : (B+r)%10 = 8878%10 := by
        calc
          (B+r)%10 = ((B+r)%m)%10 := (Nat.mod_mod_of_dvd _ hdvd).symm
          _ = (8878%m)%10 := by rw [hc]
          _ = 8878%10 := Nat.mod_mod_of_dvd _ hdvd
      norm_num [Nat.add_mod, hB, hlast] at hh
    refine ⟨r+m, by omega, ?_, ?_⟩
    · rw [Nat.add_mod, hlast]
      have hmlt := Nat.mod_lt m (by decide : 0 < 10)
      omega
    · simpa [← Nat.add_assoc] using hc
  · exact ⟨r, by omega, by have hh := Nat.mod_lt r (by decide : 0 < 10); omega, hc⟩



theorem first_pal_value (n : ℕ) (hp : IsPal (step n)) : a n = 1 := by
  classical
  have h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] n) := ⟨1, by omega, by simpa using hp⟩
  rw [a, dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by omega, by simpa using hp⟩, ?_⟩
  intro j hj hh
  omega

theorem arbitrarily_large_first_pal_in_residue (m N : ℕ) (hm : 0 < m) :
    ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1 := by
  let k := 2*m+N
  let B := 10^(2*(k+1))
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hBmod : B % 10 = 0 := by
    dsimp [B]
    rw [show 2*(k+1) = (2*k+1)+1 by omega, pow_succ, Nat.mul_mod]
    simp
  obtain ⟨c, hc, hlast, hmod⟩ := residue_adjustment m B hm hBmod
  have hpow : 2*m < 10^(k+1) := by
    have h := Nat.lt_pow_self (n := k+1) (a := 10) (by decide)
    dsimp [k] at *
    omega
  have hp := separated_numeric k c (lt_trans hc hpow) hlast
  change IsPal ((B+c) + rev (B+c)) at hp
  let n := B+c-1
  have hn : n+1 = B+c := by dsimp [n]; omega
  have hstep : step n = (B+c)+rev (B+c) := by unfold step; rw [hn]
  have hnN : N ≤ n := by
    have h := Nat.lt_pow_self (n := 2*(k+1)) (a := 10) (by decide)
    change 2*(k+1) < B at h
    dsimp [k, n] at *
    omega
  refine ⟨n, hnN, ?_, first_pal_value n (hstep ▸ hp)⟩
  have hh : Nat.ModEq m (n+1) (8877+1) := by
    change (n+1)%m = 8878%m
    rw [hn]
    exact hmod
  exact Nat.ModEq.add_right_cancel' 1 hh

theorem every_modulus_has_first_pal (m : ℕ) (hm : 0 < m) :
    ∃ n, n % m = 8877 % m ∧ a n = 1 := by
  obtain ⟨n, _, hmod, ha⟩ := arbitrarily_large_first_pal_in_residue m 0 hm
  exact ⟨n, hmod, ha⟩


end ModularInvestigation

namespace LengthInvestigation
open ModularInvestigation

def paddedWord (d : ℕ) (t : List ℕ) (r : ℕ) : List ℕ :=
  (d :: t) ++ List.replicate (t.length+1+r) 0 ++ [1]

def reflectedWord (d : ℕ) (t : List ℕ) (r : ℕ) : List ℕ :=
  (d+1) :: (t ++ List.replicate (r+1) 0 ++ t.reverse ++ [d+1])

theorem padded_digits (d : ℕ) (t : List ℕ) (r : ℕ) (hd : d < 9)
    (ht : ∀ x ∈ t, x < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (paddedWord d t r)) = paddedWord d t r := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro x hx
    simp only [paddedWord, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_replicate] at hx
    rcases hx with ((rfl | hx) | ⟨_, rfl⟩) | rfl
    · omega
    · exact ht x hx
    · omega
    · omega
  · intro h
    simp [paddedWord, List.append_assoc]

theorem padded_value (d : ℕ) (t : List ℕ) (r : ℕ) :
    Nat.ofDigits 10 (paddedWord d t r) =
      10^(2*(t.length+1)+r) + d + 10*Nat.ofDigits 10 t := by
  simp [paddedWord, Nat.ofDigits_append, Nat.ofDigits_cons,
    Nat.ofDigits_replicate_zero, two_mul, pow_add, pow_succ]
  ring

theorem padded_palindrome (d : ℕ) (t : List ℕ) (r : ℕ) (hd : d < 9)
    (ht : ∀ x ∈ t, x < 10) :
    IsPal (Nat.ofDigits 10 (paddedWord d t r) + rev (Nat.ofDigits 10 (paddedWord d t r))) := by
  have hv : Nat.ofDigits 10 (paddedWord d t r) +
      rev (Nat.ofDigits 10 (paddedWord d t r)) = Nat.ofDigits 10 (reflectedWord d t r) := by
    unfold rev
    rw [padded_digits d t r hd ht]
    simp [paddedWord, reflectedWord, List.reverse_append, List.reverse_cons,
      Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_replicate_zero,
      pow_succ, pow_add]
    ring
  have hp : Nat.digits 10 (Nat.ofDigits 10 (reflectedWord d t r)) = reflectedWord d t r := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro x hx
      simp only [reflectedWord, List.mem_cons, List.mem_append,
        List.mem_reverse, List.not_mem_nil, or_false, List.mem_replicate] at hx
      rcases hx with rfl | ((hx | ⟨_, rfl⟩) | hx) | rfl
      · omega
      · exact ht x hx
      · omega
      · exact ht x hx
      · omega
    · intro h
      simp [reflectedWord, List.append_assoc]
  unfold IsPal
  rw [hv, hp]
  simp [reflectedWord, List.reverse_append, List.reverse_cons, List.append_assoc]

theorem padded_numeric (k a r : ℕ) (ha : a < 10^(k+1)) (hd : a % 10 < 9) :
    IsPal ((10^(2*(k+1)+r) + a) + rev (10^(2*(k+1)+r) + a)) ∧
      (Nat.digits 10 (10^(2*(k+1)+r)+a)).length = 2*(k+1)+r+1 := by
  let t := Nat.digitsAppend 10 k (a/10)
  have hdiv : a/10 < 10^k := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
    simpa only [pow_succ] using ha
  have hlen : t.length = k := Nat.length_digitsAppend (by decide) k hdiv
  have ht : ∀ x ∈ t, x < 10 := fun x hx => Nat.lt_of_mem_digitsAppend (by decide) k x hx
  have hv : Nat.ofDigits 10 t = a/10 := by
    simp [t, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hw : Nat.ofDigits 10 (paddedWord (a%10) t r) = 10^(2*(k+1)+r) + a := by
    rw [padded_value, hlen, hv]
    have hh := Nat.mod_add_div a 10
    omega
  constructor
  · have hp := padded_palindrome (a%10) t r hd ht
    rwa [hw] at hp
  · rw [← hw, padded_digits (a%10) t r hd ht]
    simp [paddedWord, hlen]
    omega


theorem arbitrarily_large_first_pal_in_residue_and_length
    (m N q s : ℕ) (hm : 0 < m) (hq : 0 < q) :
    ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1 ∧
      (Nat.digits 10 (n+1)).length % q = s % q := by
  let k := 2*m+N
  let base := 2*(k+1)+1
  let r := (s+q-base%q)%q
  have hphase : (base+r)%q = s%q := by
    have hbase := Nat.mod_lt base hq
    calc
      (base+r)%q = (base%q+(s+q-base%q))%q := by
        simp only [r, Nat.add_mod, Nat.mod_mod]
      _ = (s+q)%q := by congr 1; omega
      _ = s%q := by simp
  let B := 10^(2*(k+1)+r)
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hBmod : B % 10 = 0 := by
    dsimp [B]
    rw [show 2*(k+1)+r = (2*k+1+r)+1 by omega, pow_succ, Nat.mul_mod]
    simp
  obtain ⟨c, hc, hlast, hmod⟩ := residue_adjustment m B hm hBmod
  have hpow : 2*m < 10^(k+1) := by
    have h := Nat.lt_pow_self (n := k+1) (a := 10) (by decide)
    dsimp [k] at *
    omega
  obtain ⟨hp, hlen⟩ := padded_numeric k c r (lt_trans hc hpow) hlast
  change IsPal ((B+c) + rev (B+c)) at hp
  change (Nat.digits 10 (B+c)).length = 2*(k+1)+r+1 at hlen
  let n := B+c-1
  have hn : n+1 = B+c := by dsimp [n]; omega
  have hstep : step n = (B+c)+rev (B+c) := by unfold step; rw [hn]
  have hnN : N ≤ n := by
    have h := Nat.lt_pow_self (n := 2*(k+1)+r) (a := 10) (by decide)
    change 2*(k+1)+r < B at h
    dsimp [k, n] at *
    omega
  refine ⟨n, hnN, ?_, first_pal_value n (hstep ▸ hp), ?_⟩
  · have hh : Nat.ModEq m (n+1) (8877+1) := by
      change (n+1)%m = 8878%m
      rw [hn]
      exact hmod
    exact Nat.ModEq.add_right_cancel' 1 hh
  · rw [hn, hlen]
    have he : 2*(k+1)+r+1 = base+r := by dsimp [base]; omega
    rw [he]
    exact hphase


theorem no_eventual_residue_length_certificate (m q N : ℕ) (hm : 0 < m) (hq : 0 < q) :
    ¬ ∃ P : ℕ → ℕ → Prop, P (8877%m) (4%q) ∧
      ∀ n, N ≤ n → P (n%m) ((Nat.digits 10 (n+1)).length%q) → a n = 0 := by
  rintro ⟨P, hP, hs⟩
  obtain ⟨n, hn, hr, ha, hl⟩ :=
    arbitrarily_large_first_pal_in_residue_and_length m N q 4 hm hq
  have hp : P (n%m) ((Nat.digits 10 (n+1)).length%q) := by rwa [hr, hl]
  have hz := hs n hn hp
  omega

end LengthInvestigation

namespace AutomatonCertificate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
abbrev Word := List Nat
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def small (w : Word) := ∀ d ∈ w, d < 10
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def cols (w : Word) := w.zipWith (· + ·) w.reverse
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def wrap (a : Nat) (w : Word) (b : Nat) := a :: (w ++ [b])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem cols_wrap (a b : Nat) (w : Word) :
    cols (wrap a w b) = wrap (a+b) (cols w) (a+b) := by
  simp [cols, wrap, List.zipWith_append, Nat.add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem cols_bound {w : Word} (hw : small w) : ∀ s ∈ cols w, s ≤ 18 := by
  intro s hs
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hs
  simp only [cols, List.length_zipWith, List.length_reverse, min_self] at hi
  have hr : i < w.reverse.length := by simpa using hi
  have h₁ := hw _ (List.getElem_mem hi)
  have h₂ := hw _ (List.mem_reverse.mp (List.getElem_mem hr))
  simp only [cols, List.getElem_zipWith] at eq
  omega

-- Carry the initial unit through a list of uncarried column sums.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def addCols (p : Nat) : Word → Word × Nat
  | [] => ([], p)
  | s :: ss =>
    let z := addCols ((s+p)/10) ss
    ((s+p)%10 :: z.1, z.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem add_length (p : Nat) (ss : Word) :
    (addCols p ss).1.length = ss.length := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => simp [addCols, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem add_small (p : Nat) (ss : Word) : small (addCols p ss).1 := by
  induction ss generalizing p with
  | nil => simp [small, addCols]
  | cons s ss ih =>
    intro d hd
    rcases List.mem_cons.mp hd with h | h
    · subst d; exact Nat.mod_lt _ (by decide)
    · exact ih _ _ h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem carry_bound {p : Nat} (hp : p ≤ 1) (ss : Word)
    (hs : ∀ s ∈ ss, s ≤ 18) : (addCols p ss).2 ≤ 1 := by
  induction ss generalizing p with
  | nil => exact hp
  | cons s ss ih =>
    have h := hs s (by simp)
    exact ih (by omega) (fun d hd => hs d (by simp [hd]))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem add_append (p : Nat) (ss ts : Word) :
    addCols p (ss ++ ts) =
      let z := addCols p ss
      let u := addCols z.2 ts
      (z.1 ++ u.1, u.2) := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => simp [addCols, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem add_value (p : Nat) (ss : Word) :
    Nat.ofDigits 10 (addCols p ss).1 + 10 ^ ss.length * (addCols p ss).2 =
      Nat.ofDigits 10 ss + p := by
  induction ss generalizing p with
  | nil => simp [addCols]
  | cons s ss ih =>
    have h := congrArg (10 * ·) (ih ((s+p)/10))
    simp only [addCols, Nat.ofDigits_cons, List.length_cons, pow_succ]
    simp only [Nat.mul_add] at h
    have hm := Nat.mod_add_div (s+p) 10
    nlinarith only [h, hm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
structure Frame where
  lo : Nat
  hi : Nat
  extra : Option Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def initial (q : Nat) : Frame := ⟨1, q, if q = 0 then none else some q⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def jump (u : Nat) := u + Nat.ofDigits 10 (Nat.digits 10 u).reverse + 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem decimal_jump (u : Nat) :
    let w := Nat.digits 10 u
    let z := addCols 1 (cols w)
    z.2 ≤ 1 ∧ Nat.digits 10 (jump u) = z.1 ++ (initial z.2).extra.toList := by
  let w := Nat.digits 10 u
  let z := addCols 1 (cols w)
  have hw : small w := fun _ hd => Nat.digits_lt_base (by decide) hd
  have hc : z.2 ≤ 1 := carry_bound (by decide) _ (cols_bound hw)
  refine ⟨hc, ?_⟩
  change Nat.digits 10 (jump u) = z.1 ++ (initial z.2).extra.toList
  have hz : small z.1 := add_small _ _
  have hlen : z.1.length = w.length := by
    simp [z, add_length, cols]
  have hval : Nat.ofDigits 10 z.1 + 10^w.length*z.2 = jump u := by
    have hv := add_value 1 (cols w)
    have hcols := Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq
      (b := 10) (l1 := w) (l2 := w.reverse) (by simp)
    change _ = Nat.ofDigits 10 (cols w) at hcols
    rw [← hcols] at hv
    simpa only [cols, List.length_zipWith, List.length_reverse, min_self,
      z, w, jump, Nat.ofDigits_digits] using hv
  by_cases hq : z.2 = 0
  · simp [initial, hq]
    simp [hq] at hval
    refine Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) ?_ (fun _ h => Nat.digits_lt_base (by decide) h) hz ?_
    · apply Nat.le_antisymm
      · apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
        rw [← hval]
        exact Nat.ofDigits_lt_base_pow_length (by decide) hz
      · rw [hlen]
        exact Nat.le_length_digits_le 10 u (jump u) (by unfold jump; omega)
    · rw [Nat.ofDigits_digits, hval]
  · have hq' : z.2 = 1 := by omega
    simp only [initial, hq', one_ne_zero, if_false, Option.toList_some]
    have hv : Nat.ofDigits 10 (z.1 ++ [1]) = jump u := by
      simpa [Nat.ofDigits_append, hlen, hq'] using hval
    rw [← hv]
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hz d hd
      · simp at hd; omega
    · simp

structure Machine (Q : Type*) where
  next : Q → Nat → Q
  even : Q → Prop
  odd : Q → Nat → Prop

def recognizes {Q : Type*} (M : Machine Q) (q : Q) (w : Word) : Prop :=
  List.bidirectionalRec (motive := fun _ => Q → Prop) M.even
    (fun d q => M.odd q d)
    (fun a _ b ih q => ih (M.next q (a+b))) w q

@[simp] theorem recognizes_nil {Q : Type*} (M : Machine Q) (q : Q) :
    recognizes M q [] = M.even q := by simp [recognizes]

@[simp] theorem recognizes_singleton {Q : Type*} (M : Machine Q) (q : Q) (d : Nat) :
    recognizes M q [d] = M.odd q d := by simp [recognizes]

@[simp] theorem recognizes_wrap {Q : Type*} (M : Machine Q) (q : Q)
    (a b : Nat) (w : Word) :
    recognizes M q (wrap a w b) = recognizes M (M.next q (a+b)) w := by
  simp [recognizes, wrap]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def innerFrame (f : Frame) (s r : Nat) : Frame :=
  ⟨(s+f.lo)/10, r, f.extra.map fun _ => (s+r)%10⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def outerSum (f : Frame) (s r : Nat) : Nat :=
  (s+f.lo)%10 + f.extra.getD ((s+r)%10)

structure ProductCertificate {Q : Type*} (M : Machine Q) (R : Q → Frame → Q → Prop) : Prop where
  empty : ∀ qi f qo, R qi f qo → f.lo = f.hi →
    M.even qi → recognizes M qo f.extra.toList
  center : ∀ qi f qo d, R qi f qo → d < 10 → (2*d+f.lo)/10 = f.hi →
    M.odd qi d → recognizes M qo ([(2*d+f.lo)%10] ++ f.extra.toList)
  edge : ∀ qi f qo s r, R qi f qo → s ≤ 18 → r ≤ 1 → (s+r)/10 = f.hi →
    R (M.next qi s) (innerFrame f s r) (M.next qo (outerSum f s r))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem product_sound {Q : Type*} (M : Machine Q) (R : Q → Frame → Q → Prop)
    (H : ProductCertificate M R) (w : Word) (hw : small w)
    (qi qo : Q) (f : Frame) (hf : f.lo ≤ 1) (hr : R qi f qo)
    (hc : (addCols f.lo (cols w)).2 = f.hi) (ha : recognizes M qi w) :
    recognizes M qo ((addCols f.lo (cols w)).1 ++ f.extra.toList) := by
  induction w using List.bidirectionalRecOn generalizing qi qo f with
  | H0 =>
    simp only [cols, List.reverse_nil, List.zipWith_nil_right, addCols] at hc ⊢
    simp only [List.nil_append]
    exact H.empty qi f qo hr hc (by simpa using ha)
  | H1 d =>
    have hd := hw d (by simp)
    have he : cols [d] = [2*d] := by simp [cols]; omega
    rw [he] at hc ⊢
    simp only [addCols] at hc ⊢
    exact H.center qi f qo d hr hd hc (by simpa using ha)
  | Hn a w b ih =>
    change small (wrap a w b) at hw
    change recognizes M qi (wrap a w b) at ha
    change (addCols f.lo (cols (wrap a w b))).2 = f.hi at hc
    change recognizes M qo ((addCols f.lo (cols (wrap a w b))).1 ++ f.extra.toList)
    let s := a+b
    let z := addCols ((s+f.lo)/10) (cols w)
    let r := z.2
    have hw' : small w := fun d hd => hw d (by simp [wrap, hd])
    have hab : s ≤ 18 := by
      have h₁ := hw a (by simp [wrap])
      have h₂ := hw b (by simp [wrap])
      dsimp [s]; omega
    have hp' : (s+f.lo)/10 ≤ 1 := by omega
    have hr' : r ≤ 1 := carry_bound hp' _ (cols_bound hw')
    have hv : addCols f.lo (cols (wrap a w b)) =
        (wrap ((s+f.lo)%10) z.1 ((s+r)%10), (s+r)/10) := by
      rw [cols_wrap]
      simp [wrap, addCols, add_append, z, r, s]
    rw [hv] at hc ⊢
    have hrel := H.edge qi f qo s r hr hab hr' hc
    have hacc : recognizes M (M.next qi s) w := by simpa [s] using ha
    have hi := ih hw' (M.next qi s) (M.next qo (outerSum f s r))
      (innerFrame f s r) hp' hrel rfl hacc
    have he : wrap ((s+f.lo)%10) z.1 ((s+r)%10) ++ f.extra.toList =
        wrap ((s+f.lo)%10) (z.1 ++ (innerFrame f s r).extra.toList)
          (f.extra.getD ((s+r)%10)) := by
      cases hh : f.extra <;> simp [wrap, innerFrame, hh]
    change recognizes M qo (wrap ((s+f.lo)%10) z.1 ((s+r)%10) ++ f.extra.toList)
    rw [he, recognizes_wrap]
    exact hi


theorem jump_recognizes {Q : Type*} (M : Machine Q) (R : Q → Frame → Q → Prop)
    (H : ProductCertificate M R) (start : Q)
    (hi : ∀ q ≤ 1, R start (initial q) start) (u : Nat)
    (ha : recognizes M start (Nat.digits 10 u)) :
    recognizes M start (Nat.digits 10 (jump u)) := by
  obtain ⟨hq, he⟩ := decimal_jump u
  rw [he]
  exact product_sound M R H _ (fun _ hd => Nat.digits_lt_base (by decide) hd)
    start start _ (by rfl) (hi _ hq) rfl ha

structure SafetyCertificate {Q : Type*} (M : Machine Q) (S : Q → Prop) : Prop where
  next : ∀ q s, S q → s < 10 → S (M.next q s)
  even : ∀ q, S q → ¬ M.even q
  odd : ∀ q d, S q → d < 5 → ¬ M.odd q d

theorem safety_sound {Q : Type*} (M : Machine Q) (S : Q → Prop)
    (H : SafetyCertificate M S) (w : Word)
    (hw : ∀ s ∈ cols w, s < 10) (q : Q) (hq : S q) : ¬ recognizes M q w := by
  induction w using List.bidirectionalRecOn generalizing q with
  | H0 => simpa using H.even q hq
  | H1 d =>
    have hd : 2*d < 10 := by simpa [cols, two_mul] using hw (d+d) (by simp [cols])
    simpa using H.odd q d hq (by omega)
  | Hn a w b ih =>
    change ∀ s ∈ cols (wrap a w b), s < 10 at hw
    rw [cols_wrap] at hw
    have hab : a+b < 10 := hw _ (by simp [wrap])
    have hm : ∀ s ∈ cols w, s < 10 := fun s hs => hw s (by simp [wrap, hs])
    change ¬ recognizes M q (wrap a w b)
    rw [recognizes_wrap]
    exact ih hm _ (H.next q _ hq hab)

theorem all_iterates_have_large_pair {Q : Type*} (M : Machine Q)
    (R : Q → Frame → Q → Prop) (S : Q → Prop)
    (H : ProductCertificate M R) (HS : SafetyCertificate M S)
    (start : Q) (hstart : S start) (hi : ∀ q ≤ 1, R start (initial q) start)
    (u : Nat) (hu : recognizes M start (Nat.digits 10 u)) :
    ∀ k, ∃ s ∈ cols (Nat.digits 10 (jump^[k] u)), 10 ≤ s := by
  have hacc : ∀ k, recognizes M start (Nat.digits 10 (jump^[k] u)) := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact jump_recognizes M R H start hi _ ihk
  intro k
  by_contra hn
  push Not at hn
  exact safety_sound M S HS _ hn start hstart (hacc k)


theorem local_weighted_law_vanishes {K : Type*} [CommRing K]
    (w : Nat → K) (lam : Frame → K) (zeta : K) (phi : Frame → K)
    (hlow : ∀ s < 10, w s = 0)
    (H : ∀ f s r, f.lo ≤ 1 → f.hi ≤ 1 → s ≤ 18 → r ≤ 1 → (s+r)/10 = f.hi →
      w (outerSum f s r) - lam f * w s = phi f - zeta * phi (innerFrame f s r)) :
    w 15 = 0 ∧ w 16 = 0 := by
  have h3 := H (initial 0) 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 := H (initial 0) 7 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := H (initial 0) 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 := H (initial 0) 7 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [initial, outerSum, innerFrame, hlow 1 (by omega), hlow 3 (by omega),
    hlow 4 (by omega), hlow 7 (by omega)] at h3 h4 h15 h16
  constructor
  · linear_combination h15 - h3
  · linear_combination h16 - h4

end AutomatonCertificate

namespace HistogramInvestigation

def pairHistogram (u : Nat) : Multiset Nat :=
  ((Nat.digits 10 u).zipWith (· + ·) (Nat.digits 10 u).reverse : List Nat)

theorem same_pair_histogram : pairHistogram 8878 = pairHistogram 7798 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem swapped_first_pal : IsPal (step^[15] 7797) := by
  unfold IsPal
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem swapped_no_earlier : ∀ k : Fin 14, ¬ IsPal (step^[k.val+1] 7797) := by
  unfold IsPal
  decide +kernel

theorem swapped_value : a 7797 = 15 := by
  classical
  have h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] 7797) :=
    ⟨15, by omega, swapped_first_pal⟩
  rw [a, dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by omega, swapped_first_pal⟩, ?_⟩
  intro m hm hpal
  have hp := swapped_no_earlier ⟨m-1, by omega⟩
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hp
  exact hp hpal.2

theorem no_pair_histogram_certificate :
    ¬ ∃ P : Multiset Nat → Prop, P (pairHistogram 8878) ∧
      ∀ n, P (pairHistogram (n+1)) → a n = 0 := by
  rintro ⟨P, hP, hz⟩
  rw [same_pair_histogram] at hP
  have hzero : a 7797 = 0 := hz 7797 hP
  have hvalue := swapped_value
  omega

end HistogramInvestigation

namespace AutomatonCertificate.Finite

deriving instance DecidableEq for Frame

def frame (i : Fin 44) : Frame :=
  ⟨i.val/22, (i.val/11)%2, if i.val%11=0 then none else some (i.val%11-1)⟩

def relation {Q : Type*} (allowed : Q → Fin 44 → Q → Prop)
    (qi : Q) (f : Frame) (qo : Q) : Prop :=
  ∃ i, frame i = f ∧ allowed qi i qo

instance relationDecidable {Q : Type*} (allowed : Q → Fin 44 → Q → Prop)
    [∀ qi i qo, Decidable (allowed qi i qo)] (qi : Q) (f : Frame) (qo : Q) :
    Decidable (relation allowed qi f qo) := by unfold relation; infer_instance

def end0 {Q : Type*} (M : Machine Q) (q : Q) (e : Option Nat) : Prop :=
  match e with
  | none => M.even q
  | some d => M.odd q d

def end1 {Q : Type*} (M : Machine Q) (q : Q) (v : Nat) (e : Option Nat) : Prop :=
  match e with
  | none => M.odd q v
  | some d => M.even (M.next q (v+d))

instance end0Decidable {Q : Type*} (M : Machine Q)
    [∀ q, Decidable (M.even q)] [∀ q d, Decidable (M.odd q d)]
    (q : Q) (e : Option Nat) : Decidable (end0 M q e) :=
  match e with
  | none => inferInstanceAs (Decidable (M.even q))
  | some d => inferInstanceAs (Decidable (M.odd q d))

instance end1Decidable {Q : Type*} (M : Machine Q)
    [∀ q, Decidable (M.even q)] [∀ q d, Decidable (M.odd q d)]
    (q : Q) (v : Nat) (e : Option Nat) : Decidable (end1 M q v e) :=
  match e with
  | none => inferInstanceAs (Decidable (M.odd q v))
  | some d => inferInstanceAs (Decidable (M.even (M.next q (v+d))))

theorem end0_sound {Q : Type*} (M : Machine Q) (q : Q) (e : Option Nat) :
    end0 M q e ↔ recognizes M q e.toList := by cases e <;> simp [end0]

theorem end1_sound {Q : Type*} (M : Machine Q) (q : Q) (v : Nat) (e : Option Nat) :
    end1 M q v e ↔ recognizes M q ([v] ++ e.toList) := by
  cases e with
  | none => simp [end1]
  | some d =>
    change M.even (M.next q (v+d)) ↔ recognizes M q (wrap v [] d)
    rw [recognizes_wrap, recognizes_nil]

def Conditions {Q : Type*} (M : Machine Q) (allowed : Q → Fin 44 → Q → Prop) : Prop :=
  (∀ qi i qo, allowed qi i qo → (frame i).lo = (frame i).hi →
    M.even qi → end0 M qo (frame i).extra) ∧
  (∀ qi i qo (d : Fin 10), allowed qi i qo →
    (2*d.val+(frame i).lo)/10 = (frame i).hi → M.odd qi d.val →
    end1 M qo ((2*d.val+(frame i).lo)%10) (frame i).extra) ∧
  (∀ qi i qo (s : Fin 19) (r : Fin 2), allowed qi i qo →
    (s.val+r.val)/10 = (frame i).hi →
    relation allowed (M.next qi s.val) (innerFrame (frame i) s.val r.val)
      (M.next qo (outerSum (frame i) s.val r.val)))

theorem conditions_sound {Q : Type*} (M : Machine Q) (allowed : Q → Fin 44 → Q → Prop)
    (H : Conditions M allowed) : ProductCertificate M (relation allowed) := by
  constructor
  · intro qi f qo hr hc ha
    obtain ⟨i, rfl, hi⟩ := hr
    exact (end0_sound M qo _).mp (H.1 qi i qo hi hc ha)
  · intro qi f qo d hr hd hc ha
    obtain ⟨i, rfl, hi⟩ := hr
    exact (end1_sound M qo _ _).mp (H.2.1 qi i qo ⟨d, hd⟩ hi hc ha)
  · intro qi f qo s r hr hs hrr hc
    obtain ⟨i, rfl, hi⟩ := hr
    exact H.2.2 qi i qo ⟨s, by omega⟩ ⟨r, by omega⟩ hi hc

end AutomatonCertificate.Finite
#print axioms Investigation.conjecture_requires_infinite_orbit
#print axioms Investigation.orbit_first_thousand
#print axioms Investigation.long_delayed_value
#print axioms Investigation.no_closed_boundary_invariant
#print axioms LengthInvestigation.arbitrarily_large_first_pal_in_residue_and_length
#print axioms LengthInvestigation.no_eventual_residue_length_certificate
#print axioms AutomatonCertificate.all_iterates_have_large_pair
#print axioms AutomatonCertificate.local_weighted_law_vanishes
#print axioms HistogramInvestigation.no_pair_histogram_certificate
#print axioms AutomatonCertificate.Finite.conditions_sound
