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

namespace Segments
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
#print axioms orbit_first_thousand
end Segments
