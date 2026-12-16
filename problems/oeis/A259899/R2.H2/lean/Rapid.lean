import Base
namespace HeightSwitch.Rapid
open Real Finset OMA.S_oeis_a259899

class Data where
  S : ℤ
  N : ℕ
  A : ℕ
  exponent : ℕ
  sl : ℤ
  su : ℤ
  ql : ℤ
  qu : ℤ
open Data

section
variable [Data]

class Precision : Prop where
  posS : 0 < S
  posN : 0 < N
  minA : 20 ≤ A
  fac : ((N:ℤ)+1)*S ≤ (Nat.factorial N:ℤ)*N*((10:ℤ)^21)^N
  small : 3*exponent ≤ (A+1)^2
  tail : 1000*((A:ℤ)+1)^10*S ≤ 2900^exponent

lemma S_pos [Precision] : (0:ℝ) < S := by exact_mod_cast Precision.posS
noncomputable section
structure Box where
  lo : ℤ
  hi : ℤ
  deriving Repr

def Fits (b : Box) (u : ℝ) : Prop := b.lo ≤ u*(S:ℝ) ∧ u*(S:ℝ) ≤ b.hi

def whole (a : ℕ) : Box := ⟨a*S,a*S⟩

lemma Fits.whole (a : ℕ) : Fits (Rapid.whole a) a := by simp [Fits, Rapid.whole]

scoped instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
scoped instance : Neg Box := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
scoped instance : Sub Box := ⟨fun a b => a + (-b)⟩

def down (a b : ℤ) := a/b
def up (a b : ℤ) := -((-a)/b)
def shrink (a : Box) (b : ℕ) : Box := ⟨down a.lo b, up a.hi b⟩

def times (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lr := a.lo*b.hi
  let rl := a.hi*b.lo
  let rr := a.hi*b.hi
  ⟨down (min (min ll lr) (min rl rr)) S, up (max (max ll lr) (max rl rr)) S⟩

scoped instance : Mul Box := ⟨times⟩

variable {a b : Box} {x y : ℝ}

lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y) := by
  change Fits ⟨a.lo+b.lo,a.hi+b.hi⟩ _
  simp only [Fits, Int.cast_add, add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x) := by
  change Fits ⟨-a.hi,-a.lo⟩ _
  simp only [Fits, Int.cast_neg, neg_mul, neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y) := ha.add hb.neg

omit [Data] in
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a := by
  have h : 0 < b := by exact_mod_cast hb
  exact_mod_cast Int.ediv_mul_le a h.ne'

omit [Data] in
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b := by
  unfold up
  have h := down_le (-a) b hb
  unfold down at h
  push_cast at *
  linarith

lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n) := by
  have hh : (0:ℝ) < (n:ℤ) := by exact_mod_cast hn
  have he := down_le a.lo n hh
  have hf := le_up a.hi n hh
  rw [Int.cast_natCast] at he hf
  unfold Fits shrink
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact ⟨he.trans ha.1,ha.2.trans hf⟩

omit [Data] in
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v)) := by
  have H (t : ℝ) : min (t*u) (t*v) ≤ t*y ∧ t*y ≤ max (t*u) (t*v) := by
    rcases le_total 0 t with ht|ht
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hu ht),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hv ht)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hv ht),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hu ht)⟩
  rcases le_total 0 y with hy|hy
  · exact ⟨min_le_of_left_le ((H p).1.trans (mul_le_mul_of_nonneg_right hp hy)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hq hy).trans (H q).2)⟩
  · exact ⟨min_le_of_right_le ((H q).1.trans (mul_le_mul_of_nonpos_right hq hy)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right hp hy).trans (H p).2)⟩

lemma Fits.mul [Precision] (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y) := by
  have hh := mul_corners ha.1 ha.2 hb.1 hb.2
  change Fits (times a b) _
  unfold Fits times
  dsimp only
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    refine (down_le _ _ S_pos).trans ?_
    push_cast
    rw [show x*y*(S:ℝ)*S=x*S*(y*S) by ring]
    exact hh.1
  · apply le_of_mul_le_mul_right _ S_pos
    refine le_trans ?_ (le_up _ _ S_pos)
    push_cast
    rw [show x*y*(S:ℝ)*S=x*S*(y*S) by ring]
    exact hh.2

def powers (x : Box) : ℕ → Box
  | 0 => whole 1
  | n+1 => powers x n * x

lemma powers_ok [Precision] {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n) := by
  induction n with
  | zero => simpa [powers] using Fits.whole 1
  | succ n ih => rw [powers,pow_succ]; exact ih.mul hx

def seriesBox (x : Box) : ℕ → Box × Box
  | 0 => (whole 0, whole 1)
  | n+1 =>
    let b := seriesBox x n
    (b.1+b.2,shrink (b.2*x) (n+1))

lemma series_ok [Precision] {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial) := by
  induction n with
  | zero =>
    constructor
    · simpa [seriesBox] using Fits.whole 0
    · simpa [seriesBox] using Fits.whole 1
  | succ n ih =>
    rw [seriesBox,sum_range_succ]
    refine ⟨ih.1.add ih.2,?_⟩
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,mul_comm ((n+1:ℕ):ℝ),← div_div,
      ← div_mul_eq_mul_div]
    exact (ih.2.mul hx).div (n+1) (by omega)

def ladder (x : Box) : ℕ → ℕ → Box
  | 0,n => powers x n
  | k+1,n =>
    let y := ladder x k (n/2)
    if n%2 = 0 then y*y else y*y*x

lemma ladder_ok [Precision] {x : Box} {v : ℝ} (hx : Fits x v) (k n : ℕ) :
    Fits (ladder x k n) (v^n) := by
  induction k generalizing n with
  | zero => exact powers_ok hx n
  | succ k ih =>
    have hh := (ih (n/2)).mul (ih (n/2))
    rw [ladder]
    split
    · rw [← pow_add,show n/2+n/2 = n by omega] at hh
      exact hh
    · have hh' := hh.mul hx
      rw [← pow_add,← pow_succ,show n/2+n/2+1=n by omega] at hh'
      exact hh'

def evBox (b : Box) := ladder ((seriesBox (shrink (-b) (2^72)) N).1 + ⟨-1,1⟩) 72 (2^72)

lemma series_accuracy [Precision] {v : ℝ} (hv : |v| ≤ 1/10^21) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range N, v^k/k.factorial) := by
  have hn := Precision.posN
  have he := Real.exp_bound (hv.trans (by norm_num : (1:ℝ)/10^21 ≤ 1)) (Precision.posN : 0 < N)
  have h : ((N:ℤ)+1)*S ≤ ((Nat.factorial N:ℤ)*N*((10:ℤ)^21)^N) := Precision.fac
  have hh : (((N:ℤ)+1):ℝ)*S ≤ (Nat.factorial N:ℝ)*N*((10:ℝ)^21)^N := by exact_mod_cast h
  have hi : |exp v - ∑ k ∈ range N, v^k/k.factorial| * S ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right he S_pos.le) ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg v) hv N
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity)) S_pos.le) ?_
    push_cast at hh
    rw [one_div_pow]
    field_simp
    rw [Nat.cast_succ]
    linarith only [hh]
  rw [← abs_of_pos S_pos,← abs_mul,abs_le] at hi
  simpa [Fits] using hi

lemma ev_ok [Precision] {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s)) := by
  have hv : |-s/(↑(2^72:ℕ):ℝ)| ≤ 1/10^21 := by
    push_cast; rw [abs_le]; constructor <;> linarith
  have ht := (series_ok (hb.neg.div (2^72) (by positivity)) N).1
  have he := ladder_ok (ht.add (series_accuracy hv)) 72 (2^72)
  rw [add_sub_cancel,← exp_nat_mul,mul_div_cancel₀ _ (by positivity)] at he
  exact he
def baseB (x : Box) (a : ℕ) :=
  let z := powers (whole a) 2 * x
  powers (whole a) 2 * (whole 4*powers z 2-whole 12*z+whole 3) *
    ladder (evBox x) 15 (a^2)

def testB (x y : Box) (a : ℕ) :=
  let A := powers (whole a)
  let u := shrink (whole 5*x) 2 - y
  (shrink (whole 7) 2*A 2 +
    (-whole 15*u+x+shrink (whole 5) 2)*A 4 +
    (whole 20*x*u-(shrink (whole 19*powers x 2) 2+whole 15*x))*A 6 +
    (-whole 4*powers x 2*u-(shrink (whole 2*powers x 3) 3-whole 10*powers x 2))*A 8 +
    shrink (whole 2*powers x 4-whole 4*powers x 3) 3*A 10) *
    ladder (evBox x) 15 (a^2)

lemma ev_power [Precision] {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (ladder (evBox b) 15 (a^2)) (exp (-((a:ℝ)^2*s))) := by
  have he := ladder_ok (ev_ok hb hs hs') 15 (a^2)
  rwa [← exp_nat_mul,Nat.cast_pow,mul_neg] at he

lemma baseB_ok [Precision] {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a) := by
  have ha := powers_ok (Fits.whole a) 2
  have hz := ha.mul hx
  have hp := (((Fits.whole 4).mul (powers_ok hz 2)).sub ((Fits.whole 12).mul hz)).add
    (Fits.whole 3)
  have ht := (ha.mul hp).mul (ev_power hx hs hs' a)
  rw [baseTerm,leading,mul_comm (exp _),← mul_assoc]
  simpa only [Nat.cast_ofNat,pol,baseB] using ht

lemma testB_ok [Precision] {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a) := by
  have ha := powers_ok (Fits.whole a)
  have hz := powers_ok hx
  have hu := (((Fits.whole 5).mul hx).div 2 (by decide)).sub hy
  have h1 := ((Fits.whole 7).div 2 (by decide)).mul (ha 2)
  have h2 := (((((Fits.whole 15).neg.mul hu).add hx).add
    ((Fits.whole 5).div 2 (by decide)))).mul (ha 4)
  have h3 := ((((Fits.whole 20).mul hx).mul hu).sub
    ((((Fits.whole 19).mul (hz 2)).div 2 (by decide)).add ((Fits.whole 15).mul hx))).mul (ha 6)
  have h4 := ((((Fits.whole 4).neg.mul (hz 2)).mul hu).sub
    ((((Fits.whole 2).mul (hz 3)).div 3 (by decide)).sub
      ((Fits.whole 10).mul (hz 2)))).mul (ha 8)
  have h5 := ((((Fits.whole 2).mul (hz 4)).sub
    ((Fits.whole 4).mul (hz 3))).div 3 (by decide)).mul (ha 10)
  have ht := ((((h1.add h2).add h3).add h4).add h5).mul (ev_power hx hs hs' a)
  rw [test_eq]
  simpa only [Nat.cast_ofNat,polyTest,testB] using ht

def firstBoxes (f : ℕ → Box) : ℕ → Box
  | 0 => whole 0
  | n+1 => firstBoxes f n + f (n+1)

lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1)) := by
  induction n with
  | zero => simpa [firstBoxes] using Fits.whole 0
  | succ n ih =>
    rw [firstBoxes,sum_range_succ]
    exact ih.add (by simpa only [Nat.cast_succ] using hf (n+1))


def leftS : Box := ⟨sl,sl⟩
def rightS : Box := ⟨su,su⟩
def betweenS : Box := ⟨sl,su⟩
def leftQ : Box := ⟨ql,ql⟩
def rightQ : Box := ⟨qu,qu⟩

def Valid : Prop :=
  (8*S ≤ 3*sl ∧ 4*sl ≤ 11*S) ∧ (8*S ≤ 3*su ∧ 4*su ≤ 11*S) ∧
  (3*S ≤ ql ∧ ql ≤ 4*S) ∧ (3*S ≤ qu ∧ qu ≤ 4*S) ∧
  (firstBoxes (baseB leftS) A).hi < -(10^15) ∧
  10^15 < (firstBoxes (baseB rightS) A).lo ∧
  10^15 < (firstBoxes (testB betweenS leftQ) A).lo ∧
  (firstBoxes (testB betweenS rightQ) A).hi < -(10^15)

instance : Decidable Valid := by unfold Valid; infer_instance

variable [Precision]

end
end
end HeightSwitch.Rapid
