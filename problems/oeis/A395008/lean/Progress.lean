import Mathlib

/-!
# OEIS A395008: records for the minimum spread of three squares

Source: https://oeis.org/A395008, conjecture of Nenad Micic.
Credit: @gblacher2
-/

namespace OMA.S_oeis_a395008

/-- The least `x - z` among representations as `x² + y² + z²` with `x ≥ y ≥ z`. -/
def spread (n : ℕ) : Option ℕ := Id.run do
  let mut best := none
  for z in [0:n.sqrt + 1] do
    let remaining := n - z ^ 2
    for y in [z:(remaining / 2).sqrt + 1] do
      let last := remaining - y ^ 2
      let x := last.sqrt
      if y ≤ x ∧ x ^ 2 = last then
        best := some (min (best.getD (x - z)) (x - z))
  return best

/-- The positive record locations up to `bound`, in increasing order. -/
def recordsThrough (bound : ℕ) : Array ℕ := Id.run do
  let mut largest := 0
  let mut records := #[]
  for k in [1:bound + 1] do
    if let some s := spread k then
      if largest < s then
        largest := s
        records := records.push k
  return records

noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun k => k ∈ recordsThrough k) (n - 1)

end OMA.S_oeis_a395008

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.H2.R1.lean (via LTS Wiki)
namespace ThreeSquareSpread
open OMA.S_oeis_a395008

private def zs (n : ℕ) := List.range' 0 (n.sqrt+1)
private def ys (n z : ℕ) := List.range' z (((n-z^2)/2).sqrt+1-z)
private def root (n z y : ℕ) := (n-z^2-y^2).sqrt
private def Good (n z y : ℕ) : Prop := y ≤ root n z y ∧ (root n z y)^2 = n-z^2-y^2
private instance (n z y : ℕ) : Decidable (Good n z y) := inferInstanceAs (Decidable (_ ∧ _))
private def cell (n z : ℕ) (s : Option ℕ) (y : ℕ) : Option ℕ :=
  if Good n z y then some (min (s.getD (root n z y-z)) (root n z y-z)) else s
private def row (n : ℕ) (s : Option ℕ) (z : ℕ) : Option ℕ := (ys n z).foldl (cell n z) s

private theorem inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
    (forIn (m:=Id) L init fun y s =>
      if Good n z y then pure (.yield (some (min (s.getD (root n z y-z)) (root n z y-z))))
      else pure (.yield s)).run = L.foldl (cell n z) init := by
  induction L generalizing init with
  | nil => rfl
  | cons y L ih =>
    by_cases h : Good n z y <;> simp [List.forIn_cons, cell,h,Id.run] at * <;> apply ih

theorem spread_eq (n : ℕ) : spread n = (zs n).foldl (row n) none := by
  unfold spread
  simp
  change (List.foldlM (m:=Id) (fun s z => forIn (ys n z) s (fun y a =>
    if Good n z y then pure (.yield (some (min (a.getD (root n z y-z)) (root n z y-z))))
    else pure (.yield a))) none (zs n)).run = _
  generalize zs n = L
  generalize (none : Option ℕ) = init
  induction L generalizing init with
  | nil => rfl
  | cons z L ih =>
    change (List.foldlM (m:=Id) _ _ L : Option ℕ) = L.foldl _ _
    refine (ih _).trans ?_
    exact congrArg (fun a => L.foldl (row n) a) (inner_loop n z (ys n z) init)

private def Attains (s : Option ℕ) (w : ℕ) : Prop := ∃ t, s = some t ∧ t ≤ w

private theorem cell_attains (n z y w : ℕ) (s : Option ℕ) :
    Attains (cell n z s y) w ↔ Attains s w ∨ Good n z y ∧ root n z y-z ≤ w := by
  by_cases hg : Good n z y
  · cases s <;> simp [Attains,cell,hg]
  · simp [cell,hg]

private theorem row_attains (n z w : ℕ) (s : Option ℕ) : Attains (row n s z) w ↔
    Attains s w ∨ ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w := by
  unfold row
  generalize ys n z = L
  induction L generalizing s with
  | nil => simp
  | cons y L ih => simp only [List.foldl_cons,ih,cell_attains,List.mem_cons]; aesop

theorem scan_attains (n w : ℕ) : Attains (spread n) w ↔
    ∃ z ∈ zs n, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w := by
  rw [spread_eq]
  suffices h : ∀ (L : List ℕ) (s : Option ℕ), Attains (L.foldl (row n) s) w ↔
      Attains s w ∨ ∃ z ∈ L, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w by
    simpa [Attains] using h (zs n) none
  intro L
  induction L with
  | nil => simp
  | cons z L ih =>
    intro s
    simp only [List.foldl_cons,ih,row_attains,List.mem_cons]; aesop

private def Rep (n x y z : ℕ) : Prop := z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2

theorem spread_attains (n w : ℕ) :
    Attains (spread n) w ↔ ∃ x y z, Rep n x y z ∧ x-z ≤ w := by
  rw [scan_attains]
  constructor
  · rintro ⟨z,hz,y,hy,⟨hyx,hx⟩,hwd⟩
    have hz' : z ≤ n.sqrt := by simpa [zs,List.mem_range'_1] using hz
    have hzy : z ≤ y := (List.mem_range'_1.mp hy).1
    have hy' : y ≤ ((n-z^2)/2).sqrt := by
      have := (List.mem_range'_1.mp hy).2
      omega
    have hs := Nat.le_sqrt.mp hy'
    have h₂ := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hs
    have h₃ := Nat.le_sqrt.mp hz'
    rw [← pow_two] at h₂ h₃
    exact ⟨root n z y, y, z, ⟨hzy,hyx,by omega⟩, hwd⟩
  · rintro ⟨x,y,z,⟨hzy,hyx,hn⟩,hwd⟩
    have hzz : z ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith only [hn])
    have hy' : y ≤ ((n-z^2)/2).sqrt := by
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      have h := Nat.pow_le_pow_left hyx 2
      rw [hn,Nat.add_sub_cancel]
      nlinarith only [h]
    have he : n-z^2-y^2 = x^2 := by omega
    have hx : root n z y = x := by simp [root,he,Nat.sqrt_eq']
    refine ⟨z, ?_, y, ?_, ⟨by rwa [hx],by rw [hx,he]⟩,by rwa [hx]⟩
    · simpa [zs,List.mem_range'_1] using hzz
    · apply List.mem_range'_1.mpr
      omega
end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

private theorem even_of_rep {n x y z : ℕ} (h : Rep (4*n) x y z) :
    x = 2*(x/2) ∧ y = 2*(y/2) ∧ z = 2*(z/2) := by
  have ht : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=0 →
      a.val%2=0 ∧ b.val%2=0 ∧ c.val%2=0 := by decide
  have hm := (((Nat.mod_modEq x 4).pow 2).add ((Nat.mod_modEq y 4).pow 2)).add
    ((Nat.mod_modEq z 4).pow 2)
  have h0 : ((x%4)^2+(y%4)^2+(z%4)^2)%4=0 := by
    rw [show ((x%4)^2+(y%4)^2+(z%4)^2)%4=(x^2+y^2+z^2)%4 from hm,← h.2.2]
    omega
  have := ht ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ ⟨z%4,by omega⟩ h0
  change (x%4)%2=0 ∧ (y%4)%2=0 ∧ (z%4)%2=0 at this
  omega

theorem four_attains (n w : ℕ) :
    Attains (spread (4*n)) w ↔ Attains (spread n) (w/2) := by
  rw [spread_attains,spread_attains]
  constructor
  · rintro ⟨x,y,z,hr,hw⟩
    obtain ⟨hx,hy,hz⟩ := even_of_rep hr
    obtain ⟨hzy,hyx,hn⟩ := hr
    refine ⟨x/2,y/2,z/2,⟨by omega,by omega,?_⟩,by omega⟩
    calc
      n = (x^2+y^2+z^2)/4 := by omega
      _ = ((2*(x/2))^2+(2*(y/2))^2+(2*(z/2))^2)/4 := by
        conv_lhs => rw [hx,hy,hz]
      _ = _ := by
        rw [show (2*(x/2))^2+(2*(y/2))^2+(2*(z/2))^2 =
          4*((x/2)^2+(y/2)^2+(z/2)^2) by ring]
        omega
  · rintro ⟨x,y,z,⟨hzy,hyx,hn⟩,hw⟩
    exact ⟨2*x,2*y,2*z,⟨by omega,by omega,by rw [hn]; ring⟩,by omega⟩

theorem spread_four (n : ℕ) : spread (4*n) = (spread n).map (2*·) := by
  have h := four_attains n
  cases ha : spread (4*n) with
  | none =>
    cases hb : spread n with
    | none => rfl
    | some b => simpa [ha,hb,Attains] using h (2*b)
  | some a =>
    cases hb : spread n with
    | none => simpa [ha,hb,Attains] using h a
    | some b =>
      have h₁ := h a
      have h₂ := h (2*b)
      simp [ha,hb,Attains] at h₁ h₂
      simp
      omega

end ThreeSquareSpread


/-! Strict records for the numerical spread. The record-loop specifications up to le_of_mem_F are adapted from the accepted proof of A395008.R1.H1. -/

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

/-- One pass of the record loop. -/
private def stp (st : ℕ × Array ℕ) (k : ℕ) : ℕ × Array ℕ :=
  match spread k with
  | some s => if st.1 < s then (s, st.2.push k) else st
  | none => st

/-- The loop state after processing `1, ..., b`. -/
private def F (b : ℕ) : ℕ × Array ℕ := (List.range' 1 b).foldl stp (0, #[])

theorem records_eq (b : ℕ) : recordsThrough b = (F b).2 := by
  unfold recordsThrough
  simp
  show _ = (List.foldl stp (0, #[]) (List.range' 1 b)).2
  generalize List.range' 1 b = L
  generalize ((0 : ℕ), (#[] : Array ℕ)) = init
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    rw [List.forIn_cons, List.foldl_cons]
    cases hs : spread a with
    | none => simpa [stp, hs] using ih init
    | some s =>
      by_cases hlt : init.1 < s
      · simpa [stp, hs, hlt] using ih (s, init.2.push a)
      · simpa [stp, hs, hlt] using ih init

theorem F_succ (b : ℕ) : F (b + 1) = stp (F b) (b + 1) := by
  unfold F
  rw [List.range'_1_concat, List.foldl_append]
  simp [Nat.add_comm]

theorem mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (stp st k).2) : x ∈ st.2 ∨ x = k := by
  unfold stp at h
  split at h
  · split at h
    · simpa using h
    · exact Or.inl h
  · exact Or.inl h

theorem mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (stp st k).2 := by
  unfold stp
  split
  · split
    · simp [h]
    · exact h
  · exact h

theorem le_of_mem_F (b : ℕ) : ∀ x ∈ (F b).2, x ≤ b := by
  induction b with
  | zero => intro x hx; simp [F] at hx
  | succ b ih =>
    intro x hx
    rw [F_succ] at hx
    rcases mem_stp hx with h | h
    · exact Nat.le_succ_of_le (ih x h)
    · omega


private def width (n : ℕ) : ℕ := (spread n).getD 0

theorem step_peak (s : ℕ × Array ℕ) (k : ℕ) :
    (stp s k).1 = max s.1 (width k) := by
  cases hs : spread k with
  | none => simp [stp,width,hs]
  | some v =>
    by_cases h : s.1 < v
    · simp [stp,width,hs,h,max_eq_right h.le]
    · simp [stp,width,hs,h,max_eq_left (le_of_not_gt h)]

theorem peak_lt (b r : ℕ) :
    (F b).1 < r ↔ 0 < r ∧ ∀ i, 0 < i → i ≤ b → width i < r := by
  induction b with
  | zero => simp [F]; omega
  | succ b ih =>
    rw [F_succ,step_peak,max_lt_iff,ih]
    constructor
    · rintro ⟨⟨hr,hi⟩,hs⟩
      refine ⟨hr,fun i hp hb => ?_⟩
      rcases Nat.le_or_eq_of_le_succ hb with h | rfl
      · exact hi i hp h
      · exact hs
    · rintro ⟨hr,h⟩
      exact ⟨⟨hr,fun i hp hi => h i hp (by omega)⟩,h _ (by omega) (by omega)⟩

private def Record (k : ℕ) : Prop := k ∈ recordsThrough k

theorem record_iff {k : ℕ} (hk : 0 < k) :
    Record k ↔ 0 < width k ∧ ∀ i, 0 < i → i < k → width i < width k := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hprev : b+1 ∉ (F b).2 := fun hm => (by have := le_of_mem_F b _ hm; omega)
  have h : Record (b+1) ↔ (F b).1 < width (b+1) := by
    rw [Record,records_eq,F_succ]
    cases hs : spread (b+1) with
    | none => simp [stp,width,hs,hprev]
    | some v =>
      by_cases hp : (F b).1 < v <;> simp [stp,width,hs,hp,hprev]
  rw [h,peak_lt]
  simp only [Nat.lt_succ_iff]

theorem width_four (n : ℕ) : width (4*n) = 2*width n := by
  unfold width
  rw [spread_four]
  cases spread n <;> simp

theorem width_scale (b t : ℕ) : width (4^t*b) = 2^t * width b := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ',Nat.mul_assoc,width_four,ih,pow_succ',Nat.mul_assoc]


end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem width_sq_le (n : ℕ) : (width n)^2 ≤ n := by
  cases hs : spread n with
  | none => simp [width, hs]
  | some w =>
    obtain ⟨x,y,z,hr,hxz⟩ := (spread_attains n w).mp ⟨w,hs,le_rfl⟩
    have hl : w ≤ x-z := by
      obtain ⟨v,hv,hvle⟩ := (spread_attains n (x-z)).mpr ⟨x,y,z,hr,le_rfl⟩
      rw [hs] at hv
      cases hv
      exact hvle
    have hle : w ≤ x := le_trans hl (Nat.sub_le x z)
    have hh := Nat.pow_le_pow_left hle 2
    simp only [width,hs,Option.getD_some]
    have he := hr.2.2
    omega

theorem width_power_four (t : ℕ) : width (4^t) = 2^t := by
  have h1 : width 1 = 1 := by decide +kernel
  simpa [h1] using width_scale 1 t

theorem power_four_record (t : ℕ) : 4^t ∈ recordsThrough (4^t) := by
  apply (record_iff (by positivity : 0 < 4^t)).mpr
  rw [width_power_four]
  refine ⟨by positivity, fun i hi hit => ?_⟩
  have hs := width_sq_le i
  have he : (2^t)^2 = (4:ℕ)^t := by rw [← pow_mul, Nat.mul_comm t 2, pow_mul]; norm_num
  by_contra! h
  have := Nat.pow_le_pow_left h 2
  omega

theorem infinitely_many_records : Set.Infinite {k : ℕ | k ∈ recordsThrough k} := by
  have hi : Function.Injective (fun t : ℕ => 4^t) := by
    intro a b h
    exact (Nat.pow_right_inj (by decide : 1 < (4:ℕ))).mp h
  exact (Set.infinite_range_of_injective hi).mono (by
    rintro k ⟨t,rfl⟩
    exact power_four_record t)

theorem record_does_not_always_scale :
    10 ∈ recordsThrough 10 ∧ 40 ∉ recordsThrough 40 := by decide +kernel

theorem record_four_imp_record (n : ℕ) (hn : 0 < n)
    (hr : 4*n ∈ recordsThrough (4*n)) : n ∈ recordsThrough n := by
  obtain ⟨hp,hh⟩ := (record_iff (by omega : 0 < 4*n)).mp hr
  rw [width_four] at hp
  apply (record_iff hn).mpr
  refine ⟨by omega, fun i hi hin => ?_⟩
  have h := hh (4*i) (by omega) (by omega)
  rw [width_four, width_four] at h
  omega

theorem sequence_upper_bound (n : ℕ) : a n ≤ 4^(n-1) := by
  apply Nat.nth_le_of_strictMonoOn_of_mapsTo (fun t : ℕ => 4^t)
  · intro t ht
    exact power_four_record t
  · exact (pow_right_strictMono₀ (by decide : 1 < (4:ℕ))).strictMonoOn _

theorem sequence_strictMono : StrictMono (fun i => a (i+1)) := by
  simpa [a] using Nat.nth_strictMono infinitely_many_records

end ThreeSquareSpread
set_option linter.unusedVariables false
set_option pp.proofs false

namespace ModThreeSpread

def span (x y z : ℤ) : ℤ := max |x| (max |y| |z|) - min |x| (min |y| |z|)
def Balanced (n : ℤ) : Prop := ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ 2*(span x y z)^2 ≤ n

theorem span_nonneg (x y z : ℤ) : 0 ≤ span x y z := by
  dsimp [span]
  have h₁ : min |x| (min |y| |z|) ≤ |x| := min_le_left _ _
  have h₂ : |x| ≤ max |x| (max |y| |z|) := le_max_left _ _
  omega

theorem span_ordered {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    span x y z = x-z := by
  simp [span, abs_of_nonneg hz, abs_of_nonneg (by omega : 0 ≤ y),
    abs_of_nonneg (by omega : 0 ≤ x), max_eq_left hyx, max_eq_left hzy,
    min_eq_right hzy, min_eq_right (by omega : z ≤ x)]

theorem geometric_plus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hgap : y+2*z < x) :
    2*span (-x-2*y+2*z) (2*x+y+2*z) (2*x-2*y-z) ≤ 3*(x+y) := by
  have ha : -x-2*y+2*z ≤ 0 := by omega
  have hb : 0 ≤ 2*x+y+2*z := by omega
  have hc : 0 ≤ 2*x-2*y-z := by omega
  rw [span, abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonneg hc]
  rw [max_eq_left (show 2*x-2*y-z ≤ 2*x+y+2*z by omega)]
  rw [max_eq_right (show -(-x-2*y+2*z) ≤ 2*x+y+2*z by omega)]
  rw [min_eq_right (show 2*x-2*y-z ≤ 2*x+y+2*z by omega)]
  rcases le_total (-(-x-2*y+2*z)) (2*x-2*y-z) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

theorem geometric_minus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hgap : y+2*z < x) :
    2*span (-x-2*y-2*z) (2*x+y-2*z) (2*x-2*y+z) ≤ 3*(x+y) := by
  have ha : -x-2*y-2*z ≤ 0 := by omega
  have hb : 0 ≤ 2*x+y-2*z := by omega
  have hc : 0 ≤ 2*x-2*y+z := by omega
  rw [span, abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonneg hc]
  rw [max_eq_left (show 2*x-2*y+z ≤ 2*x+y-2*z by omega)]
  rw [min_eq_right (show 2*x-2*y+z ≤ 2*x+y-2*z by omega)]
  rcases le_total (-(-x-2*y-2*z)) (2*x+y-2*z) with hab | hba
  · rw [max_eq_right hab]
    rcases le_total (-(-x-2*y-2*z)) (2*x-2*y+z) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  · rw [max_eq_left hba]
    rw [min_eq_right (show 2*x-2*y+z ≤ -(-x-2*y-2*z) by omega)]
    omega



theorem reflection_norm (x y z : ℤ) :
    (-x + 2*y + 2*z)^2 + (2*x - y + 2*z)^2 + (2*x + 2*y - z)^2 =
      9 * (x^2 + y^2 + z^2) := by ring

theorem reflection_integral (x y z : ℤ) (h : 3 ∣ x+y+z) :
    3 ∣ -x+2*y+2*z ∧ 3 ∣ 2*x-y+2*z ∧ 3 ∣ 2*x+2*y-z := by
  obtain ⟨k,hk⟩ := h
  refine ⟨⟨2*k-x, ?_⟩, ⟨2*k-y, ?_⟩, ⟨2*k-z, ?_⟩⟩ <;> omega

theorem reflection_rep (x y z : ℤ) (h : 3 ∣ x+y+z) :
    ((-x+2*y+2*z)/3)^2 + ((2*x-y+2*z)/3)^2 + ((2*x+2*y-z)/3)^2 =
      x^2+y^2+z^2 := by
  obtain ⟨hx,hy,hz⟩ := reflection_integral x y z h
  have ha := Int.ediv_mul_cancel hx
  have hb := Int.ediv_mul_cancel hy
  have hc := Int.ediv_mul_cancel hz
  have ha2 := congrArg (fun a : ℤ => a^2) ha
  have hb2 := congrArg (fun a : ℤ => a^2) hb
  have hc2 := congrArg (fun a : ℤ => a^2) hc
  nlinarith only [reflection_norm x y z, ha2, hb2, hc2]


theorem span_three (x y z : ℤ) : span (3*x) (3*y) (3*z) = 3*span x y z := by
  simp only [span, abs_mul]
  norm_num
  simp only [← mul_max_of_nonneg, ← mul_min_of_nonneg, mul_sub, show (0:ℤ) ≤ 3 by omega]

theorem balanced_of_linear {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2*span x y z ≤ x+y) : Balanced n := by
  refine ⟨x,y,z,he,?_⟩
  have hs := span_nonneg x y z
  have hprod : 0 ≤ (x+y-2*span x y z)*(x+y+2*span x y z) := mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg (x-y), sq_nonneg z]

theorem reflected_balanced {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 3 ∣ x-y+z)
    (hw : 2*span (-x-2*y+2*z) (2*x+y+2*z) (2*x-2*y-z) ≤ 3*(x+y)) :
    Balanced n := by
  let a := (-x-2*y+2*z)/3
  let b := (2*x+y+2*z)/3
  let c := (2*x-2*y-z)/3
  have hr := reflection_rep x (-y) z (by simpa [sub_eq_add_neg] using hd)
  have hnorm : a^2+b^2+c^2=n := by simpa [a,b,c, sub_eq_add_neg] using hr.trans (by nlinarith [he])
  obtain ⟨ha,hb,hc⟩ := reflection_integral x (-y) z (by simpa [sub_eq_add_neg] using hd)
  have ea : 3*a = -x-2*y+2*z := by simpa [a, mul_comm, sub_eq_add_neg] using Int.ediv_mul_cancel ha
  have eb : 3*b = 2*x+y+2*z := by simpa [b, mul_comm] using Int.ediv_mul_cancel hb
  have ec : 3*c = 2*x-2*y-z := by simpa [c, mul_comm, sub_eq_add_neg] using Int.ediv_mul_cancel hc
  rw [←ea,←eb,←ec,span_three] at hw
  refine ⟨a,b,c,hnorm,?_⟩
  have hs := span_nonneg a b c
  have hprod : 0 ≤ (x+y-2*span a b c)*(x+y+2*span a b c) :=
    mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg (x-y), sq_nonneg z]

theorem ordered_balanced {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hd : 3 ∣ x-y+z ∨ 3 ∣ x-y-z) : Balanced n := by
  by_cases hg : x ≤ y+2*z
  · apply balanced_of_linear he (by omega) (by omega)
    rw [span_ordered hz hzy hyx]
    omega
  rcases hd with hd | hd
  · exact reflected_balanced he (by omega) (by omega) hd (geometric_plus hz hzy hyx (by omega))
  · have he' : x^2+y^2+(-z)^2=n := by nlinarith [he]
    apply reflected_balanced he' (by omega) (by omega) (by simpa [sub_eq_add_neg] using hd)
    simpa only [mul_neg, sub_neg_eq_add, sub_eq_add_neg, neg_neg] using geometric_minus hz hzy hyx (by omega)


theorem residue_alternative {x y z : ℤ} (h : (x^2+y^2+z^2)%3 = 2) :
    (3 ∣ x-2*y ∧ 3 ∣ z) ∨ 3 ∣ x-y+z ∨ 3 ∣ x-y-z := by
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  have hz : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  have hm := (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add
    ((Int.mod_modEq z 3).pow 2)
  have hm' : ((x%3)^2+(y%3)^2+(z%3)^2)%3=2 := (show _ = _ from hm).trans h
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rcases hz with hz | hz | hz <;> norm_num [hx,hy,hz] at hm' <;>
    simp only [Int.dvd_iff_emod_eq_zero] <;> omega

def Maximizer (n x y z : ℤ) : Prop :=
  x^2+y^2+z^2=n ∧ ∀ u v w : ℤ, u^2+v^2+w^2=n → 2*u+v ≤ 2*x+y

theorem maximizer_ordered {n x y z : ℤ} (h : Maximizer n x y z) :
    0 ≤ y ∧ y ≤ x ∧ |z| ≤ y := by
  have hx := h.2 (-x) y z (by nlinarith [h.1])
  have hy := h.2 x (-y) z (by nlinarith [h.1])
  have hxy := h.2 y x z (by nlinarith [h.1])
  have hyz := h.2 x z y (by nlinarith [h.1])
  have hyz' := h.2 x (-z) y (by nlinarith [h.1])
  exact ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩⟩

theorem exists_maximizer {n : ℤ} (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) :
    ∃ x y z, Maximizer n x y z := by
  let s : Set ℤ := {t | ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ 2*x+y=t}
  have hs : s.Nonempty := by
    obtain ⟨x,y,z,he⟩ := hrep
    exact ⟨2*x+y,x,y,z,he,rfl⟩
  have hb : BddAbove s := by
    refine ⟨3*(n+1),?_⟩
    rintro t ⟨x,y,z,he,rfl⟩
    have hn : 0 ≤ n := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    have hx : x ≤ n+1 := by nlinarith [sq_nonneg (x-1),sq_nonneg y,sq_nonneg z]
    have hy : y ≤ n+1 := by nlinarith [sq_nonneg (y-1),sq_nonneg x,sq_nonneg z]
    omega
  obtain ⟨x,y,z,he,ht⟩ := Int.csSup_mem hs hb
  refine ⟨x,y,z,he,fun u v w huv => ?_⟩
  rw [ht]
  exact le_csSup hb ⟨u,v,w,huv,rfl⟩

theorem maximizer_divisible {n x y z : ℤ} (hn : n%3=2) (hbad : ¬ Balanced n)
    (h : Maximizer n x y z) : 3 ∣ x-2*y ∧ 3 ∣ z := by
  obtain ⟨hy,hyx,hzy⟩ := maximizer_ordered h
  have he : x^2+y^2+|z|^2=n := by simpa only [sq_abs] using h.1
  rcases residue_alternative (by rw [he]; exact hn) with hd | hd
  · exact ⟨hd.1,(dvd_abs 3 z).mp hd.2⟩
  · exact (hbad (ordered_balanced he (abs_nonneg _) hzy hyx hd)).elim


theorem maximizer_images {n x y z : ℤ} (h : Maximizer n x y z)
    (hd : 3 ∣ x-2*y ∧ 3 ∣ z) :
    (∃ a b c : ℤ, Maximizer n a b c ∧ 3*c = -(x-2*y)+2*z) ∧
    (∃ a b c : ℤ, Maximizer n a b c ∧ 3*c = (x-2*y)+2*z) := by
  obtain ⟨e,he⟩ := hd.2
  obtain ⟨d,hd⟩ := hd.1
  have hx : x=2*y+3*d := by omega
  have hn := h.1
  rw [hx,he] at hn
  constructor
  · refine ⟨2*y+2*d-e,y+2*d+2*e,-d+2*e,⟨?_,?_⟩,by omega⟩
    · nlinarith only [hn]
    · intro u v w huv
      have hh := h.2 u v w huv
      omega
  · refine ⟨2*y+2*d+e,y+2*d-2*e,d+2*e,⟨?_,?_⟩,by omega⟩
    · nlinarith only [hn]
    · intro u v w huv
      have hh := h.2 u v w huv
      omega

theorem maximizer_divisible_pow {n : ℤ} (hn : n%3=2) (hbad : ¬Balanced n) :
    ∀ k : ℕ, ∀ x y z : ℤ, Maximizer n x y z →
      (3:ℤ)^k ∣ x-2*y ∧ (3:ℤ)^k ∣ z := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro x y z h
    obtain ⟨⟨a,b,c,hc,ec⟩,⟨u,v,w,hw,ew⟩⟩ :=
      maximizer_images h (maximizer_divisible hn hbad h)
    have hc' := (ih a b c hc).2
    have hw' := (ih u v w hw).2
    have hsum : (3:ℤ)^(k+1) ∣ 4*z := by
      obtain ⟨j,hj⟩ := hc'
      obtain ⟨l,hl⟩ := hw'
      refine ⟨j+l,?_⟩
      rw [pow_succ]
      nlinarith only [ec,ew,hj,hl]
    have hdiff : (3:ℤ)^(k+1) ∣ 2*(x-2*y) := by
      obtain ⟨j,hj⟩ := hc'
      obtain ⟨l,hl⟩ := hw'
      refine ⟨l-j,?_⟩
      rw [pow_succ]
      nlinarith only [ec,ew,hj,hl]
    have hp2 : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
    have hp4 : IsCoprime (3:ℤ) 4 := ⟨-1,1,by norm_num⟩
    exact ⟨hp2.pow_left.dvd_of_dvd_mul_left hdiff,
      hp4.pow_left.dvd_of_dvd_mul_left hsum⟩


theorem eq_zero_of_three_pow_dvd {x : ℤ} (h : ∀ k : ℕ, (3:ℤ)^k ∣ x) : x=0 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1:ℤ)<3)
  exact Int.eq_zero_of_abs_lt_dvd (h k) hk

/-- Apart from five times squares, a representable integer congruent to two
modulo three has a representation whose squared spread is at most half its norm. -/
theorem balanced_of_mod_three {n : ℤ} (hn : n%3=2)
    (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) (hex : ∀ y : ℤ, n ≠ 5*y^2) :
    Balanced n := by
  by_contra hbad
  obtain ⟨x,y,z,hm⟩ := exists_maximizer hrep
  have hd : x-2*y=0 := eq_zero_of_three_pow_dvd
    (fun k => (maximizer_divisible_pow hn hbad k x y z hm).1)
  have hz : z=0 := eq_zero_of_three_pow_dvd
    (fun k => (maximizer_divisible_pow hn hbad k x y z hm).2)
  apply hex y
  have he := hm.1
  rw [hz] at he
  have hx : x=2*y := by omega
  rw [hx] at he
  nlinarith only [he]


theorem sorted_representation {n : ℤ} (h : Balanced n) :
    ∃ x y z : ℤ, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x^2+y^2+z^2=n ∧ 2*(x-z)^2 ≤ n := by
  obtain ⟨a,b,c,he,hw⟩ := h
  have ha : 0 ≤ |a| := abs_nonneg a
  have hb : 0 ≤ |b| := abs_nonneg b
  have hc : 0 ≤ |c| := abs_nonneg c
  have he' : |a|^2+|b|^2+|c|^2=n := by simpa only [sq_abs] using he
  rcases le_total |a| |b| with hab | hba
  · rcases le_total |b| |c| with hbc | hcb
    · refine ⟨|c|,|b|,|a|,ha,hab,hbc,by nlinarith only [he'],?_⟩
      simpa [span, max_eq_right hab, max_eq_right hbc,
        min_eq_left hab, min_eq_left hbc, max_eq_right (hab.trans hbc),
        min_eq_left (hab.trans hbc)] using hw
    · rcases le_total |a| |c| with hac | hca
      · refine ⟨|b|,|c|,|a|,ha,hac,hcb,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hab, max_eq_left hcb,
          min_eq_left hac, min_eq_right hcb] using hw
      · refine ⟨|b|,|a|,|c|,hc,hca,hab,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hab, max_eq_left hcb,
          min_eq_right hca, min_eq_right hcb] using hw
  · rcases le_total |a| |c| with hac | hca
    · refine ⟨|c|,|a|,|b|,hb,hba,hac,by nlinarith only [he'],?_⟩
      simpa [span, max_eq_right (hba.trans hac), max_eq_right hac,
        min_eq_left (hba.trans hac), min_eq_right hba] using hw
    · rcases le_total |b| |c| with hbc | hcb
      · refine ⟨|a|,|c|,|b|,hb,hbc,hca,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hbc, max_eq_left hca,
          min_eq_left hbc, min_eq_right hba] using hw
      · refine ⟨|a|,|b|,|c|,hc,hcb,hba,he',?_⟩
        simpa [span, max_eq_left hba, max_eq_left hcb,
          min_eq_right (hcb.trans hba), min_eq_right hcb] using hw


theorem balanced_nat {n : ℕ} (hn : n%3=2)
    (hrep : ∃ x y z : ℕ, x^2+y^2+z^2=n) (hex : ∀ y : ℕ, n ≠ 5*y^2) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ x^2+y^2+z^2=n ∧ 2*(x-z)^2 ≤ n := by
  have hr : ∃ x y z : ℤ, x^2+y^2+z^2=(n:ℤ) := by
    obtain ⟨x,y,z,he⟩ := hrep
    refine ⟨x,y,z,?_⟩
    exact_mod_cast he
  have hex' : ∀ y : ℤ, (n:ℤ) ≠ 5*y^2 := by
    intro y he
    apply hex y.natAbs
    have he' : (n:ℤ)=5*(y.natAbs:ℤ)^2 := by simpa only [Int.natCast_natAbs,sq_abs] using he
    exact_mod_cast he'
  obtain ⟨x,y,z,hz,hzy,hyx,he,hw⟩ := sorted_representation
    (balanced_of_mod_three (by exact_mod_cast hn) hr hex')
  lift z to ℕ using hz
  lift y to ℕ using (by omega : 0 ≤ y)
  lift x to ℕ using (by omega : 0 ≤ x)
  have hzy' : z ≤ y := by exact_mod_cast hzy
  have hyx' : y ≤ x := by exact_mod_cast hyx
  refine ⟨x,y,z,hzy',hyx',by exact_mod_cast he,?_⟩
  rw [← Int.natCast_sub (hzy'.trans hyx')] at hw
  exact_mod_cast hw

end ModThreeSpread

namespace ModThreeSpread
theorem sorted_norm_span (a b c : ℤ) :
    ∃ x y z : ℤ, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x^2+y^2+z^2=a^2+b^2+c^2 ∧ x-z=span a b c := by
  let n := a^2+b^2+c^2
  have he : a^2+b^2+c^2=n := rfl
  have hw : span a b c=span a b c := rfl
  have ha : 0 ≤ |a| := abs_nonneg a
  have hb : 0 ≤ |b| := abs_nonneg b
  have hc : 0 ≤ |c| := abs_nonneg c
  have he' : |a|^2+|b|^2+|c|^2=n := by simpa only [sq_abs] using he
  rcases le_total |a| |b| with hab | hba
  · rcases le_total |b| |c| with hbc | hcb
    · refine ⟨|c|,|b|,|a|,ha,hab,hbc,by nlinarith only [he'],?_⟩
      simpa [span, max_eq_right hab, max_eq_right hbc,
        min_eq_left hab, min_eq_left hbc, max_eq_right (hab.trans hbc),
        min_eq_left (hab.trans hbc)] using hw
    · rcases le_total |a| |c| with hac | hca
      · refine ⟨|b|,|c|,|a|,ha,hac,hcb,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hab, max_eq_left hcb,
          min_eq_left hac, min_eq_right hcb] using hw
      · refine ⟨|b|,|a|,|c|,hc,hca,hab,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hab, max_eq_left hcb,
          min_eq_right hca, min_eq_right hcb] using hw
  · rcases le_total |a| |c| with hac | hca
    · refine ⟨|c|,|a|,|b|,hb,hba,hac,by nlinarith only [he'],?_⟩
      simpa [span, max_eq_right (hba.trans hac), max_eq_right hac,
        min_eq_left (hba.trans hac), min_eq_right hba] using hw
    · rcases le_total |b| |c| with hbc | hcb
      · refine ⟨|a|,|c|,|b|,hb,hbc,hca,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hbc, max_eq_left hca,
          min_eq_left hbc, min_eq_right hba] using hw
      · refine ⟨|a|,|b|,|c|,hc,hcb,hba,he',?_⟩
        simpa [span, max_eq_left hba, max_eq_left hcb,
          min_eq_right (hcb.trans hba), min_eq_right hcb] using hw



end ModThreeSpread

namespace ModThreeSpread

theorem residues_zero_three {x y z : ℤ} (h : 3 ∣ x^2+y^2+z^2) :
    (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) ∨ (¬3 ∣ x ∧ ¬3 ∣ y ∧ ¬3 ∣ z) := by
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  have hz : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  have hm := (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add
    ((Int.mod_modEq z 3).pow 2)
  have hm' : ((x%3)^2+(y%3)^2+(z%3)^2)%3=0 := (show _ = _ from hm).trans (Int.dvd_iff_emod_eq_zero.mp h)
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rcases hz with hz | hz | hz <;> norm_num [hx,hy,hz] at hm' <;>
    simp only [Int.dvd_iff_emod_eq_zero] <;> omega

theorem sign_residue_one (x : ℤ) (hx : ¬3∣x) :
    ∃ a : ℤ, a^2=x^2 ∧ a%3=1 := by
  by_cases h : x%3=1
  · exact ⟨x,rfl,h⟩
  · refine ⟨-x,by ring,?_⟩
    have : x%3≠0 := by simpa only [Int.dvd_iff_emod_eq_zero] using hx
    omega

theorem descent_nine (n : ℤ) (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=9*n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n := by
  obtain ⟨x,y,z,he⟩ := hrep
  have h3 : 3 ∣ x^2+y^2+z^2 := ⟨3*n, by omega⟩
  rcases residues_zero_three h3 with h | h
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    subst x y z
    nlinarith only [he]
  · obtain ⟨a,ha,ha3⟩ := sign_residue_one x h.1
    obtain ⟨b,hb,hb3⟩ := sign_residue_one y h.2.1
    obtain ⟨c,hc,hc3⟩ := sign_residue_one z h.2.2
    have hn : a^2+b^2+c^2=9*n := by omega
    have hsum : 3 ∣ a+b+c := by omega
    have hr := reflection_rep a b c hsum
    have hdiv : 3 ∣ (-a+2*b+2*c)/3 ∧ 3 ∣ (2*a-b+2*c)/3 ∧ 3 ∣ (2*a+2*b-c)/3 := by
      obtain ⟨u,hu⟩ : 3 ∣ a-1 := by omega
      obtain ⟨v,hv⟩ : 3 ∣ b-1 := by omega
      obtain ⟨w,hw⟩ : 3 ∣ c-1 := by omega
      have hm : 3 ∣ 1+2*(u+v+w) := by
        refine ⟨n-(u^2+v^2+w^2),?_⟩
        have ea : a=3*u+1 := by omega
        have eb : b=3*v+1 := by omega
        have ec : c=3*w+1 := by omega
        rw [ea,eb,ec] at hn
        nlinarith only [hn]
      obtain ⟨k,hk⟩ := hm
      refine ⟨⟨k-u,?_⟩,⟨k-v,?_⟩,⟨k-w,?_⟩⟩ <;> omega
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := hdiv
    refine ⟨u,v,w,?_⟩
    rw [hu,hv,hw,hn] at hr
    nlinarith only [hr]

theorem balanced_nine_of_rep {n : ℤ} (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) :
    Balanced (9*n) := by
  obtain ⟨x,y,z,hm⟩ := exists_maximizer hrep
  obtain ⟨hy,hyx,hzy⟩ := maximizer_ordered hm
  have he : (3*x)^2+(3*y)^2+(3*|z|)^2=9*n := by
    have hz2 := sq_abs z
    nlinarith only [hm.1,hz2]
  apply ordered_balanced he (by positivity) (by omega) (by omega)
  exact Or.inl ⟨x-y+|z|,by ring⟩

theorem balanced_nine {n : ℤ} (hdiv : 9 ∣ n)
    (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) : Balanced n := by
  obtain ⟨m,rfl⟩ := hdiv
  exact balanced_nine_of_rep (descent_nine m hrep)

end ModThreeSpread

namespace ModThreeSpread

theorem five_geometric_large {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hxz : 3*z < x) (hxy : x ≤ 2*y) :
    2*span (4*x-3*z) (3*x+4*z) (5*y) ≤ 5*x := by
  have ha : 0 ≤ 4*x-3*z := by omega
  have hb : 0 ≤ 3*x+4*z := by omega
  have hc : 0 ≤ 5*y := by omega
  rw [span,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc]
  omega

theorem five_geometric_small {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hxz : 3*z < x) (hxy : 2*y < x) :
    span (4*x-3*z) (3*x+4*z) (5*y) ≤ 4*(x-z) := by
  have ha : 0 ≤ 4*x-3*z := by omega
  have hb : 0 ≤ 3*x+4*z := by omega
  have hc : 0 ≤ 5*y := by omega
  rw [span,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc]
  omega

theorem five_rep_norm (x y z : ℤ) :
    (4*x-3*z)^2+(3*x+4*z)^2+(5*y)^2=25*(x^2+y^2+z^2) := by ring

theorem five_rep_bound {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    Balanced (25*n) ∨ ∃ a b c : ℤ,
      a^2+b^2+c^2=25*n ∧ span a b c ≤ 4*(x-z) := by
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  by_cases h : x ≤ 3*z
  · left
    refine ⟨5*x,5*y,5*z,by nlinarith only [he],?_⟩
    rw [span_ordered (by omega) (by omega) (by omega)]
    have hprod : 0 ≤ x*(4*z-x) := mul_nonneg hx (by omega)
    have hyz : z^2 ≤ y^2 := sq_le_sq₀ hz hy |>.mpr hzy
    nlinarith only [he,hprod,hyz]
  by_cases h' : x ≤ 2*y
  · left
    have hs := five_geometric_large hz hzy hyx (by omega) h'
    refine ⟨4*x-3*z,3*x+4*z,5*y,by rw [five_rep_norm,he],?_⟩
    have hw := span_nonneg (4*x-3*z) (3*x+4*z) (5*y)
    have hp : 0 ≤ (5*x-2*span (4*x-3*z) (3*x+4*z) (5*y)) *
        (5*x+2*span (4*x-3*z) (3*x+4*z) (5*y)) := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg y,sq_nonneg z]
  · exact Or.inr ⟨4*x-3*z,3*x+4*z,5*y,by rw [five_rep_norm,he],
      five_geometric_small hz hzy hyx (by omega) (by omega)⟩

theorem five_zero_coordinate {x y z : ℤ} (h : 5 ∣ x^2+y^2+z^2) :
    5 ∣ x ∨ 5 ∣ y ∨ 5 ∣ z := by
  have tab : ∀ a b c : Fin 5, ((a.val:ℤ)^2+(b.val:ℤ)^2+(c.val:ℤ)^2)%5=0 →
      (a.val:ℤ)=0 ∨ (b.val:ℤ)=0 ∨ (c.val:ℤ)=0 := by decide +kernel
  have hm := (((Int.mod_modEq x 5).pow 2).add ((Int.mod_modEq y 5).pow 2)).add
    ((Int.mod_modEq z 5).pow 2)
  have hh : ((x%5)^2+(y%5)^2+(z%5)^2)%5=0 := (show _=_ from hm).trans
    (Int.dvd_iff_emod_eq_zero.mp h)
  have ht := tab ⟨(x%5).toNat,by omega⟩ ⟨(y%5).toNat,by omega⟩ ⟨(z%5).toNat,by omega⟩
  have hxt : ((x%5).toNat:ℤ)=x%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hyt : ((y%5).toNat:ℤ)=y%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hzt : ((z%5).toNat:ℤ)=z%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [hxt,hyt,hzt] at ht
  have ho := ht hh
  simp only [Int.dvd_iff_emod_eq_zero]
  omega

theorem five_binary_div {x y : ℤ} (hn : 5 ∣ x^2+y^2) (hx : 5 ∣ x) : 5 ∣ y := by
  have hp : Prime (5:ℤ) := by norm_num
  have hy2 : 5 ∣ y^2 := by simpa only [add_sub_cancel_left] using dvd_sub hn (dvd_pow hx (by decide : 2≠0))
  exact hp.dvd_of_dvd_pow hy2

theorem twentyfive_rotation {x y : ℤ} (hn : 25 ∣ x^2+y^2) (hx : ¬5∣x) :
    (25 ∣ 3*x-4*y ∧ 25 ∣ 4*x+3*y) ∨
    (25 ∣ 3*x+4*y ∧ 25 ∣ -4*x+3*y) := by
  have tab : ∀ a b : Fin 25,
      ((a.val:ℤ)^2+(b.val:ℤ)^2)%25=0 → (a.val:ℤ)%5≠0 →
      ((3*(a.val:ℤ)-4*b.val)%25=0 ∧ (4*(a.val:ℤ)+3*b.val)%25=0) ∨
      ((3*(a.val:ℤ)+4*b.val)%25=0 ∧ (-4*(a.val:ℤ)+3*b.val)%25=0) := by decide +kernel
  have hm := ((Int.mod_modEq x 25).pow 2).add ((Int.mod_modEq y 25).pow 2)
  have hh : ((x%25)^2+(y%25)^2)%25=0 := (show _=_ from hm).trans
    (Int.dvd_iff_emod_eq_zero.mp hn)
  have ht := tab ⟨(x%25).toNat,by omega⟩ ⟨(y%25).toNat,by omega⟩
  have hxt : ((x%25).toNat:ℤ)=x%25 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hyt : ((y%25).toNat:ℤ)=y%25 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [hxt,hyt] at ht
  have hhx : (x%25)%5≠0 := by
    have : x%5≠0 := by simpa only [Int.dvd_iff_emod_eq_zero] using hx
    omega
  have ho := ht hh hhx
  simp only [Int.dvd_iff_emod_eq_zero]
  omega

theorem descent_twentyfive_plane {n x y z : ℤ} (he : x^2+y^2+z^2=25*n)
    (hz : 5 ∣ z) : ∃ a b c : ℤ, a^2+b^2+c^2=n := by
  obtain ⟨c,rfl⟩ := hz
  have hn : 25 ∣ x^2+y^2 := ⟨n-c^2,by nlinarith only [he]⟩
  by_cases hx : 5∣x
  · have hy : 5∣y := five_binary_div (dvd_trans (by norm_num : (5:ℤ)∣25) hn) hx
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a,b,c,by nlinarith only [he]⟩
  · rcases twentyfive_rotation hn hx with ⟨⟨a,ha⟩,⟨b,hb⟩⟩ | ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    · refine ⟨a,b,c,?_⟩
      have ha2 := congrArg (fun t:ℤ => t^2) ha
      have hb2 := congrArg (fun t:ℤ => t^2) hb
      nlinarith only [he,ha2,hb2]
    · refine ⟨a,b,c,?_⟩
      have ha2 := congrArg (fun t:ℤ => t^2) ha
      have hb2 := congrArg (fun t:ℤ => t^2) hb
      nlinarith only [he,ha2,hb2]

theorem descent_twentyfive (n : ℤ) (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=25*n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n := by
  obtain ⟨x,y,z,he⟩ := hrep
  have h5 : 5 ∣ x^2+y^2+z^2 := ⟨5*n,by omega⟩
  rcases five_zero_coordinate h5 with hx | hy | hz
  · exact descent_twentyfive_plane (x:=y) (y:=z) (z:=x) (by nlinarith only [he]) hx
  · exact descent_twentyfive_plane (x:=x) (y:=z) (z:=y) (by nlinarith only [he]) hy
  · exact descent_twentyfive_plane he hz

end ModThreeSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem width_bound_mod_three {n : ℕ} (hn : n%3=2)
    (hex : ∀ y : ℕ, n ≠ 5*y^2) : 2*(width n)^2 ≤ n := by
  cases hs : spread n with
  | none => simp [width,hs]
  | some s =>
    obtain ⟨x,y,z,hr,hw⟩ := (spread_attains n s).mp ⟨s,hs,le_rfl⟩
    obtain ⟨a,b,c,hcb,hba,he,hab⟩ := ModThreeSpread.balanced_nat hn
      ⟨x,y,z,hr.2.2.symm⟩ hex
    obtain ⟨w,hw,hwl⟩ := (spread_attains n (a-c)).mpr ⟨a,b,c,⟨hcb,hba,he.symm⟩,le_rfl⟩
    rw [hs] at hw
    cases hw
    have hh := Nat.pow_le_pow_left hwl 2
    simp only [width,hs,Option.getD_some]
    omega

theorem half_lower_envelope (n : ℕ) (hn : 256 < n) :
    ∃ b : ℕ, 0 < b ∧ b < n ∧ n ≤ 2*(width b)^2 := by
  have h256 : width 256=16 := by simpa using width_power_four 4
  have h445 : width 445=17 := by decide +kernel
  have h520 : width 520=18 := by
    change width (4*130)=18
    rw [width_four]
    have : width 130=9 := by decide +kernel
    omega
  have h592 : width 592=24 := by
    change width (4*148)=24
    rw [width_four]
    have : width 148=12 := by decide +kernel
    omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n ≤ 512
    · exact ⟨256,by omega,hn,by rw [h256]; omega⟩
    by_cases h2 : n ≤ 578
    · exact ⟨445,by omega,by omega,by rw [h445]; omega⟩
    by_cases h3 : n ≤ 648
    · exact ⟨520,by omega,by omega,by rw [h520]; omega⟩
    by_cases h4 : n ≤ 1024
    · exact ⟨592,by omega,by omega,by rw [h592]; omega⟩
    obtain ⟨b,hb,hbn,hw⟩ := ih ((n+3)/4) (by omega) (by omega)
    refine ⟨4*b,by omega,by omega,?_⟩
    rw [width_four]
    nlinarith [Nat.mod_lt (n+3) (by decide : 0<4),Nat.mod_add_div (n+3) 4]

theorem not_record_mod_three {n : ℕ} (hg : 256 < n) (hn : n%3=2)
    (hex : ∀ y : ℕ, n ≠ 5*y^2) : n ∉ recordsThrough n := by
  obtain ⟨b,hb,hbn,hbound⟩ := half_lower_envelope n hg
  have hw := width_bound_mod_three hn hex
  intro hr
  have hlt := ((record_iff (by omega : 0<n)).mp hr).2 b hb hbn
  have hh := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
  omega

theorem width_bound_nine {n : ℕ} (hdiv : 9 ∣ n) : 2*(width n)^2 ≤ n := by
  cases hs : spread n with
  | none => simp [width,hs]
  | some s =>
    obtain ⟨x,y,z,hr,hw⟩ := (spread_attains n s).mp ⟨s,hs,le_rfl⟩
    have hi : ∃ x y z : ℤ, x^2+y^2+z^2=(n:ℤ) := by
      refine ⟨x,y,z,?_⟩
      exact_mod_cast hr.2.2.symm
    have hd : (9:ℤ) ∣ (n:ℤ) := by exact_mod_cast hdiv
    obtain ⟨a,b,c,hc,hcb,hba,he,hab⟩ := ModThreeSpread.sorted_representation
      (ModThreeSpread.balanced_nine hd hi)
    lift c to ℕ using hc
    lift b to ℕ using (by omega : 0 ≤ b)
    lift a to ℕ using (by omega : 0 ≤ a)
    have hcb' : c ≤ b := by exact_mod_cast hcb
    have hba' : b ≤ a := by exact_mod_cast hba
    have he' : n=a^2+b^2+c^2 := by exact_mod_cast he.symm
    rw [← Int.natCast_sub (hcb'.trans hba')] at hab
    have hab' : 2*(a-c)^2 ≤ n := by exact_mod_cast hab
    obtain ⟨w,hw,hwl⟩ := (spread_attains n (a-c)).mpr ⟨a,b,c,⟨hcb',hba',he'⟩,le_rfl⟩
    rw [hs] at hw
    cases hw
    have hh := Nat.pow_le_pow_left hwl 2
    simp only [width,hs,Option.getD_some]
    omega

theorem not_record_nine {n : ℕ} (hg : 256 < n) (hdiv : 9 ∣ n) :
    n ∉ recordsThrough n := by
  obtain ⟨b,hb,hbn,hbound⟩ := half_lower_envelope n hg
  have hw := width_bound_nine hdiv
  intro hr
  have hlt := ((record_iff (by omega : 0<n)).mp hr).2 b hb hbn
  have hh := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
  omega

end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem nat_rep_of_int {n : ℕ} {a b c : ℤ} (he : a^2+b^2+c^2=(n:ℤ)) :
    ∃ x y z : ℕ, Rep n x y z ∧ (x-z:ℕ) = (ModThreeSpread.span a b c).toNat := by
  obtain ⟨x,y,z,hz,hzy,hyx,hs,hw⟩ := ModThreeSpread.sorted_norm_span a b c
  rw [he] at hs
  lift z to ℕ using hz
  lift y to ℕ using (by omega : 0 ≤ y)
  lift x to ℕ using (by omega : 0 ≤ x)
  have hzy' : z ≤ y := by exact_mod_cast hzy
  have hyx' : y ≤ x := by exact_mod_cast hyx
  have hs' : n=x^2+y^2+z^2 := by exact_mod_cast hs.symm
  refine ⟨x,y,z,⟨hzy',hyx',hs'⟩,?_⟩
  rw [← Int.natCast_sub (hzy'.trans hyx')] at hw
  exact_mod_cast congrArg Int.toNat hw

theorem width_le_int_span {n : ℕ} {a b c : ℤ} (he : a^2+b^2+c^2=(n:ℤ)) :
    (width n:ℤ) ≤ ModThreeSpread.span a b c := by
  obtain ⟨x,y,z,hr,hw⟩ := nat_rep_of_int he
  obtain ⟨s,hs,hsl⟩ := (spread_attains n (x-z)).mpr ⟨x,y,z,hr,le_rfl⟩
  have hbound : width n ≤ (ModThreeSpread.span a b c).toNat := by simpa [width,hs,←hw] using hsl
  have hsp := ModThreeSpread.span_nonneg a b c
  have hh : (width n:ℤ) ≤ ((ModThreeSpread.span a b c).toNat:ℤ) := by exact_mod_cast hbound
  simpa only [Int.toNat_of_nonneg hsp] using hh

theorem width_bound_of_balanced {n : ℕ} (hn : ModThreeSpread.Balanced (n:ℤ)) :
    2*(width n)^2 ≤ n := by
  obtain ⟨a,b,c,he,hw⟩ := hn
  have hs := width_le_int_span he
  have hz := ModThreeSpread.span_nonneg a b c
  have hsq : (width n:ℤ)^2 ≤ (ModThreeSpread.span a b c)^2 :=
    (sq_le_sq₀ (by positivity) hz).mpr hs
  have : (2:ℤ)*(width n)^2 ≤ n := by omega
  exact_mod_cast this

theorem width_bound_twentyfive (m : ℕ) :
    2*(width (25*m))^2 ≤ 25*m ∨ width (25*m) ≤ 4*width m := by
  cases hs : spread (25*m) with
  | none => exact Or.inl (by simp [width,hs])
  | some s =>
    obtain ⟨x,y,z,hr,hw⟩ := (spread_attains (25*m) s).mp ⟨s,hs,le_rfl⟩
    have hrep : ∃ x y z : ℤ, x^2+y^2+z^2=25*(m:ℤ) := by
      refine ⟨x,y,z,?_⟩
      exact_mod_cast hr.2.2.symm
    obtain ⟨a,b,c,he⟩ := ModThreeSpread.descent_twentyfive m hrep
    obtain ⟨a',b',c',hr',hw'⟩ := nat_rep_of_int he
    obtain ⟨v,hv,hvl⟩ := (spread_attains m (a'-c')).mpr ⟨a',b',c',hr',le_rfl⟩
    obtain ⟨x',y',z',ht,hd⟩ := (spread_attains m v).mp ⟨v,hv,le_rfl⟩
    have hn : (x':ℤ)^2+(y':ℤ)^2+(z':ℤ)^2=(m:ℤ) := by exact_mod_cast ht.2.2.symm
    have hzy : (z':ℤ) ≤ y' := by exact_mod_cast ht.1
    have hyx : (y':ℤ) ≤ x' := by exact_mod_cast ht.2.1
    rcases ModThreeSpread.five_rep_bound hn (by positivity) hzy hyx with hbal | ⟨a,b,c,he,hw⟩
    · apply Or.inl
      apply width_bound_of_balanced
      exact_mod_cast hbal
    · apply Or.inr
      have he' : a^2+b^2+c^2=((25*m:ℕ):ℤ) := by exact_mod_cast he
      have hs := width_le_int_span he'
      have hd' : (x':ℤ)-(z':ℤ) ≤ v := by
        rw [← Int.natCast_sub (ht.1.trans ht.2.1)]
        exact_mod_cast hd
      have hv' : width m=v := by simp [width,hv]
      rw [hv']
      have : (width (25*m):ℤ) ≤ 4*v := by omega
      exact_mod_cast this

theorem not_record_twentyfive {n : ℕ} (hg : 256 < n) (hdiv : 25 ∣ n) :
    n ∉ recordsThrough n := by
  obtain ⟨m,rfl⟩ := hdiv
  intro hr
  rcases width_bound_twentyfive m with hw | hw
  · obtain ⟨b,hb,hbn,hbound⟩ := half_lower_envelope (25*m) hg
    have hlt := ((record_iff (by omega : 0<25*m)).mp hr).2 b hb hbn
    have hh := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
    omega
  · have hlt := ((record_iff (by omega : 0<25*m)).mp hr).2 (16*m) (by omega) (by omega)
    have h16 : width (16*m)=4*width m := by simpa using width_scale m 2
    omega

end ThreeSquareSpread
