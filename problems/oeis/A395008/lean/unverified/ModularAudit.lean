import Finite
import SmallMultiplier
import SevenCertificate
import QuaternionBase
import QuaternionGroup0
import QuaternionGroup1
import QuaternionGroup2
import QuaternionGroup3

/-!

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

namespace ThreeSquareSpread
open OMA.S_oeis_a395008
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/proofs/oeis-a395008.R1.H1.lean (via LTS Wiki)
theorem mem_F_iff {k b : ℕ} (hkb : k ≤ b) : k ∈ (F b).2 ↔ k ∈ (F k).2 := by
  induction b, hkb using Nat.le_induction with
  | base => rfl
  | succ b hkb ih =>
    rw [F_succ, ← ih]
    constructor
    · intro h
      rcases mem_stp h with h | h
      · exact h
      · omega
    · exact mem_stp_of_mem

theorem chunk1 :
    (List.range' 1 80).foldl stp (0, #[]) =
    (8, #[1, 4, 10, 16, 37, 58, 64]) := by
  decide +kernel

theorem chunk2 :
    (List.range' 81 60).foldl stp (8, #[1, 4, 10, 16, 37, 58, 64]) =
    (9, #[1, 4, 10, 16, 37, 58, 64, 130]) := by
  decide +kernel

theorem chunk3 :
    (List.range' 141 50).foldl stp (9, #[1, 4, 10, 16, 37, 58, 64, 130]) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) := by
  decide +kernel

theorem chunk4 :
    (List.range' 191 40).foldl stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) := by
  decide +kernel

theorem chunk5 :
    (List.range' 231 35).foldl stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk6 :
    (List.range' 266 30).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk7 :
    (List.range' 296 30).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk8 :
    (List.range' 326 25).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk9 :
    (List.range' 351 25).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk10 :
    (List.range' 376 20).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk11 :
    (List.range' 396 20).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk12 :
    (List.range' 416 15).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk13 :
    (List.range' 431 15).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (17, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445]) := by
  decide +kernel

theorem range_split : List.range' 1 445 = List.range' 1 80 ++
    (List.range' 81 60 ++
    (List.range' 141 50 ++
    (List.range' 191 40 ++
    (List.range' 231 35 ++
    (List.range' 266 30 ++
    (List.range' 296 30 ++
    (List.range' 326 25 ++
    (List.range' 351 25 ++
    (List.range' 376 20 ++
    (List.range' 396 20 ++
    (List.range' 416 15 ++
    (List.range' 431 15)))))))))))) := by
  decide +kernel

theorem F_445 : F 445 = (17, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445]) := by
  unfold F
  rw [range_split]
  simp only [List.foldl_append]
  rw [chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13]


theorem initial_record_set (k : ℕ) (hk : k ≤ 445) :
    k ∈ recordsThrough k ↔ k ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ) := by
  rw [records_eq, ← mem_F_iff hk, F_445]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.lean (via LTS Wiki)
private theorem count_initial {k : ℕ} (hk : k ≤ 446) :
    Nat.count (fun j => j ∈ recordsThrough j) k =
    Nat.count (fun j => j ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ)) k := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun hj => initial_record_set j (by omega))

private theorem initial_entry {i k : ℕ} (hk : k ≤ 445)
    (hm : k ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ))
    (hc : Nat.count (fun j => j ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ)) k=i) :
    a (i+1)=k := by
  have ht := Nat.nth_count (p := fun j => j ∈ recordsThrough j) ((initial_record_set k hk).mpr hm)
  rw [count_initial (by omega : k ≤ 446),hc] at ht
  simpa only [a,Nat.add_sub_cancel] using ht

theorem initial_terms : (List.range 12).map (fun i => a (i+1)) =
    [1,4,10,16,37,58,64,130,148,232,256,445] := by
  change [a (0+1),a (1+1),a (2+1),a (3+1),a (4+1),a (5+1),
    a (6+1),a (7+1),a (8+1),a (9+1),a (10+1),a (11+1)] = _
  simp only [List.cons.injEq,and_true]
  repeat' apply And.intro
  all_goals apply initial_entry <;> decide +kernel

end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.H2.R1.lean (via LTS Wiki)
private def Narrow (n : ℕ) : Prop := ∃ x y z, Rep n x y z ∧ 148*(x-z)^2 ≤ 81*n

theorem narrow_width (n : ℕ) (hn : Narrow n) : 148*(width n)^2 ≤ 81*n := by
  obtain ⟨x,y,z,hr,hs⟩ := hn
  obtain ⟨s,he,hl⟩ := (spread_attains n (x-z)).mpr ⟨x,y,z,hr,le_rfl⟩
  have hh := Nat.pow_le_pow_left hl 2
  simp [width,he]
  omega

theorem narrow_mul_square {m : ℕ} (hm : Narrow m) (d : ℕ) : Narrow (m*d^2) := by
  obtain ⟨x,y,z,⟨hzy,hyx,he⟩,hw⟩ := hm
  refine ⟨x*d,y*d,z*d,⟨Nat.mul_le_mul_right _ hzy,Nat.mul_le_mul_right _ hyx,by rw [he]; ring⟩,?_⟩
  rw [← Nat.sub_mul, mul_pow]
  nlinarith only [Nat.mul_le_mul_right (d^2) hw]

private theorem seed_445 : width 445 = 17 := by decide +kernel
private theorem seed_130 : width 130 = 9 := by decide +kernel
private theorem seed_148 : width 148 = 12 := by decide +kernel
private theorem seed_232 : width 232 = 14 := by decide +kernel
private theorem seed_256 : width 256 = 16 := by decide +kernel

theorem lower_envelope (n : ℕ) (hn : 445 < n) :
    ∃ b, 0 < b ∧ b < n ∧ 81*n ≤ 148*(width b)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n ≤ 520
    · exact ⟨445,by decide,hn,by rw [seed_445]; omega⟩
    by_cases h2 : n ≤ 592
    · exact ⟨4*130,by decide,by omega,by rw [width_four,seed_130]; omega⟩
    by_cases h3 : n ≤ 928
    · exact ⟨4*148,by decide,by omega,by rw [width_four,seed_148]; omega⟩
    by_cases h4 : n ≤ 1024
    · exact ⟨4*232,by decide,by omega,by rw [width_four,seed_232]; omega⟩
    by_cases h5 : n ≤ 1780
    · exact ⟨4*256,by decide,by omega,by rw [width_four,seed_256]; omega⟩
    obtain ⟨b,hb,hbn,hs⟩ := ih ((n+3)/4) (by omega) (by omega)
    refine ⟨4*b,by omega,by omega,?_⟩
    rw [width_four,mul_pow]
    omega

theorem not_record_of_narrow {n : ℕ} (hn : 445 < n) (h : Narrow n) : ¬ Record n := by
  obtain ⟨b,hb,hbn,hs⟩ := lower_envelope n hn
  have hw := narrow_width n h
  intro hr
  have hlt := ((record_iff (by omega)).mp hr).2 b hb hbn
  have hg := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  omega

end ThreeSquareSpread


/-! The exact finite list of exceptions up to 1258 to the narrow-representation inequality. -/

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

private def exceptions : List ℕ := [1,5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258]

private def codes : Array ℕ := #[
  0,0,1056,1057,0,0,2081,0,0,2113,0,3105,0,0,3137,0,0,3138,3168,3169,0,4161,
  3170,0,0,0,4193,3171,0,4194,5185,0,0,4225,4195,5217,0,0,5218,0,0,4227,5249,5219,
  0,5250,6241,0,0,6242,5251,5281,0,6273,5282,0,0,5252,0,5283,0,6275,6305,0,0,6306,
  5284,7267,0,7298,6307,0,0,6337,7299,5285,0,6308,7330,0,0,6339,8291,7331,0,0,6309,0,
  0,7362,7332,0,0,8354,7363,0,0,6341,8355,7333,0,7364,7394,0,0,8356,9347,7395,0,8387,
  7365,0,0,9348,7396,9379,0,8418,10339,0,0,7366,8419,7397,0,8389,9411,0,0,8420,0,9381,
  0,9412,7398,0,0,8451,8421,9443,0,10404,9413,0,0,10435,9444,7399,0,8422,10405,0,0,8453,
  9475,9445,0,0,10467,0,0,9476,8423,9505,0,10468,9446,0,0,12419,9477,9507,0,10499,10469,0,
  0,8455,9508,9447,0,9478,11461,0,0,10470,11492,9509,0,10501,10531,0,0,11462,9479,11493,0,10532,
  9510,0,0,11524,12515,11553,0,12485,10533,0,0,9480,11525,9511,0,10503,13507,0,0,10534,11556,11495,
  0,11526,11585,0,0,10565,9512,11557,0,12518,10535,0,0,12549,11527,0,0,11588,11558,0,0,13510,
  12519,9513,0,10536,11589,0,0,10567,12581,11559,0,12611,13542,0,0,11590,11620,13603,0,12582,10537,0,
  0,12640,11560,11621,0,12613,11591,0,0,13634,12583,13605,0,15556,11622,0,0,10569,13575,11561,0,11592,
  13606,0,0,12584,12645,11623,0,12615,14567,0,0,13576,15619,13607,0,12646,11593,0,0,13638,11624,0,
  0,14599,15590,0,0,12677,12647,13669,0,13698,13639,0,0,11594,13699,11625,0,12617,13670,0,0,12648,
  16613,13609,0,13640,15683,0,0,12679,13701,13671,0,14632,11626,0,0,14663,12649,13731,0,13702,13641,0,
  0,15624,13672,15655,0,0,14633,0,0,15686,13703,11627,0,12650,14695,0,0,12681,15656,13673,0,16678,
  13734,0,0,13704,15747,17699,0,14696,15718,0,0,15748,12651,13735,0,14727,13674,0,0,16740,13705,15719,
  0,0,14697,0,0,14758,13736,15779,0,15750,15689,0,0,12683,15720,13675,0,13706,14759,0,0,14698,
  16681,13737,0,14729,18663,0,0,15690,16743,15721,0,14760,15782,0,0,15752,13707,17765,0,16713,13738,0,
  0,14791,17795,15783,0,0,14761,0,0,16775,15753,17705,0,17736,18727,0,0,13708,15784,13739,0,14731,
  17826,0,0,14762,15844,15723,0,15754,15815,0,0,14793,16807,15785,0,16746,19750,0,0,16777,13740,17829,
  0,15816,14763,0,0,17738,15755,17769,0,18821,15786,0,0,17800,16747,15847,0,16839,15817,0,0,18761,
  16809,13741,0,14764,17770,0,0,14795,15848,15787,0,16870,18853,0,0,15818,17832,19753,0,16810,18793,0,
  0,18854,16871,15849,0,16841,14765,0,0,16901,15788,17833,0,19846,15819,0,0,16872,16811,21797,0,17864,
  15850,0,0,18914,17803,19877,0,18856,17834,0,0,14797,16873,15789,0,15820,18795,0,0,16812,17925,15851,
  0,16843,18857,0,0,17804,17896,17835,0,16874,19818,0,0,17866,19849,17955,0,18827,15821,0,0,16905,
  15852,17897,0,22791,18919,0,0,18889,16875,19819,0,19850,17867,0,0,17928,21893,19881,0,18920,17898,0,
  0,15822,20903,15853,0,16845,21833,0,0,16876,17929,17837,0,17868,18921,0,0,16907,21895,17899,0,18860,
  19913,0,0,18891,17960,21865,0,17930,15854,0,0,19852,16877,19883,0,19974,17869,0,0,19914,17900,17961,
  0,18953,18861,0,0,20875,17931,19945,0,20906,18923,0,0,19013,19884,15855,0,16878,17962,0,0,16909,
  21988,17901,0,21898,19946,0,0,17932,20907,21929,0,18924,18985,0,0,19015,19977,17963,0,18955,21990,0,
  0,22890,16879,19947,0,22921,17902,0,0,18986,17933,21991,0,19978,18925,0,0,20038,17964,20065,0,20970,
  19917,0,0,19017,19948,20009,0,22022,18987,0,0,16911,20909,17903,0,17934,25894,0,0,18926,20971,17965,
  0,18957,20010,0,0,19918,21932,19949,0,18988,21963,0,0,19980,23976,24035,0,20941,20041,0,0,19019,
  17935,20011,0,21063,17966,0,0,21003,22025,21933,0,21964,18989,0,0,20042,19981,21995,0,21034,23017,0,
  0,26918,20012,25959,0,22956,23978,0,0,17936,0,17967,0,18959,20043,0,0,18990,21035,19951,0,19982,
  22087,0,0,19021,22027,20013,0,20974,20074,0,0,21005,25001,22117,0,20044,22058,0,0,21966,17968,21997,
  0,23080,18991,0,0,22028,19983,20075,0,21067,20014,0,0,22989,20975,22059,0,23020,20045,0,0,23111,
  21037,27943,0,21098,21998,0,0,22090,20076,17969,0,18992,23141,0,0,19023,22060,20015,0,22150,23021,0,
  0,20046,21099,22121,0,21038,22091,0,0,25004,22151,20077,0,21069,24013,0,0,26986,24044,22061,0,25066,
  18993,0,0,21100,20016,22181,0,22092,20047,0,0,25996,21039,26027,0,23084,20078,0,0,21131,22031,22123,
  0,25157,22062,0,0,23115,21101,22183,0,23175,23023,0,0,19025,26028,20017,0,20048,23085,0,0,21040,
  22124,20079,0,21071,24046,0,0,22032,24077,22063,0,21102,26179,0,0,22094,22155,22185,0,23055,23147,0,
  0,21133,25069,22125,0,28042,20049,0,0,23117,20080,24047,0,24078,22186,0,0,22156,21103,24109,0,23148,
  22095,0,0,24200,26092,26153,0,25070,22126,0,0,25101,26123,22187,0,23179,23209,0,0,20050,22157,20081,
  0,21073,23149,0,0,21104,25193,22065,0,22096,24141,0,0,21135,22188,22127,0,23088,26185,0,0,23119,
  24172,26155,0,22158,24261,0,0,24080,28076,24111,0,27116,20082,0,0,24142,21105,22189,0,23181,22097,0,
  0,25103,22128,24173,0,25134,23089,0,0,27178,22159,28077,0,23212,23151,0,0,24204,24112,26095,0,26126,
  22190,0,0,25196,28200,20083,0,21106,24174,0,0,21137,25135,22129,0,26188,23213,0,0,22160,24205,28201,
  0,23152,26278,0,0,25312,26127,22191,0,23183,26158,0,0,24266,24236,24175,0,25258,26189,0,0,23214,
  21107,28141,0,24206,22130,0,0,28172,22161,30123,0,25198,23153,0,0,23245,22192,24237,0,25289,24145,0,
  0,25229,24176,26281,0,29133,23215,0,0,29164,25137,26221,0,24268,24298,0,0,21139,25199,22131,0,22162,
  24238,0,0,23154,26160,22193,0,23185,26191,0,0,24146,29165,24177,0,23216,24269,0,0,24208,25261,26283,
  0,25169,27183,0,0,23247,26253,24239,0,27275,27305,0,0,25231,22163,26161,0,26192,22194,0,0,24270,
  28175,26223,0,25262,23217,0,0,27306,24209,28327,0,27184,28237,0,0,27215,24240,24301,0,25293,26315,0,
  0,27246,29167,26285,0,26374,24271,0,0,22164,25263,22195,0,23187,31211,0,0,23218,26255,24179,0,24210,
  24302,0,0,23249,0]

private def valid (n c : ℕ) : Prop :=
  let x := c/1024
  let y := c/32%32
  let z := c%32
  z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n

private instance (n c : ℕ) : Decidable (valid n c) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
private theorem finite_check : ∀ i : Fin 1259, 0 < i.val → i.val % 4 ≠ 0 →
    i.val % 8 ≠ 7 → i.val ∉ exceptions → valid i.val codes[i.val]! := by decide +kernel

theorem small_narrow {n : ℕ} (hn : 0 < n) (hu : n ≤ 1258) (h4 : ¬ 4 ∣ n)
    (h8 : n%8 ≠ 7) (he : n ∉ exceptions) : Narrow n := by
  have h := finite_check ⟨n,by omega⟩ hn (by change n%4 ≠ 0; omega) h8 he
  obtain ⟨hzy,hyx,hs,hw⟩ := h
  exact ⟨_,_,_,⟨hzy,hyx,hs⟩,hw⟩

set_option maxRecDepth 12000 in
private theorem bad_values : exceptions.all (fun n => decide (81*n < 148*(width n)^2)) = true := by
  decide +kernel

theorem exception_not_narrow {n : ℕ} (h : n ∈ exceptions) : ¬ Narrow n := by
  have hw := of_decide_eq_true ((List.all_eq_true.mp bad_values) n h)
  exact fun hn => (not_lt_of_ge (narrow_width n hn)) hw

theorem exception_not_record {n : ℕ} (hg : 445 < n) (h : n ∈ exceptions) : ¬ Record n := by
  have cases' : n=802 ∨ n=1258 := by
    simp [exceptions] at h
    omega
  rcases cases' with rfl | rfl
  · intro hr
    have hs := ((record_iff (by decide : 0 < 802)).mp hr).2 592 (by decide) (by decide)
    have h₁ : width 592 = 24 := by decide +kernel
    have h₂ : width 802 = 21 := by decide +kernel
    omega
  · intro hr
    have hs := ((record_iff (by decide : 0 < 1258)).mp hr).2 1024 (by decide) (by decide)
    have h₁ : width 1024 = 32 := by decide +kernel
    have h₂ : width 1258 = 27 := by decide +kernel
    omega

end ThreeSquareSpread


namespace ThreeSquareSpread
open OMA.S_oeis_a395008

private theorem rep_mod_eight {n x y z : ℕ} (h : Rep n x y z) : n%8 ≠ 7 := by
  have tab : ∀ a b c : Fin 8, (a.val^2+b.val^2+c.val^2)%8 ≠ 7 := by decide
  have hm := (((Nat.mod_modEq x 8).pow 2).add ((Nat.mod_modEq y 8).pow 2)).add
    ((Nat.mod_modEq z 8).pow 2)
  rw [h.2.2,← show ((x%8)^2+(y%8)^2+(z%8)^2)%8 = (x^2+y^2+z^2)%8 from hm]
  exact tab ⟨_,by omega⟩ ⟨_,by omega⟩ ⟨_,by omega⟩

theorem record_mod_eight {n : ℕ} (hn : 0 < n) (hr : Record n) : n%8≠7 := by
  have hw := ((record_iff hn).mp hr).1
  cases hs : spread n with
  | none => simp [width,hs] at hw
  | some w =>
    obtain ⟨x,y,z,hrep,_⟩ := (spread_attains n w).mp ⟨w,hs,le_rfl⟩
    exact rep_mod_eight hrep

theorem odd_prime_square_mod_eight {p : ℕ} (hp : p.Prime) (h2 : p≠2) :
    p^2 ≡ 1 [MOD 8] := by
  have ht : ∀ a : Fin 8, a.val%2=1 → a.val^2%8=1 := by decide
  have hh := (Nat.mod_modEq p 8).pow 2
  have ho := hp.odd_of_ne_two h2
  have hp2 := Nat.odd_iff.mp ho
  have hh' := ht ⟨p%8,by omega⟩ (by change (p%8)%2=1; omega)
  exact hh.symm.trans hh'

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

namespace ModThreeSpread

theorem seven_rep_bound {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : Balanced (49*n) := by
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have finish (a b c : ℤ) (hn : a^2+b^2+c^2=49*n)
      (hw : 2*span a b c ≤ 9*x+3*y) : Balanced (49*n) := by
    refine ⟨a,b,c,hn,?_⟩
    have hs := span_nonneg a b c
    have hp : 0 ≤ (9*x+3*y-2*span a b c)*(9*x+3*y+2*span a b c) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg (x-3*y),sq_nonneg x,sq_nonneg y,sq_nonneg z]
  by_cases h : x ≤ 2*z
  · apply finish (-2*x+6*y+3*z) (6*x+3*y-2*z) (3*x-2*y+6*z)
    · nlinarith only [he]
    · rw [span,abs_of_nonneg (show 0 ≤ -2*x+6*y+3*z by omega),
        abs_of_nonneg (show 0 ≤ 6*x+3*y-2*z by omega),
        abs_of_nonneg (show 0 ≤ 3*x-2*y+6*z by omega)]
      omega
  by_cases h' : 4*y ≤ x
  · apply finish (6*x-2*y-3*z) (-2*x+3*y-6*z) (3*x+6*y+2*z)
    · nlinarith only [he]
    · rw [span,abs_of_nonneg (show 0 ≤ 6*x-2*y-3*z by omega),
        abs_of_nonpos (show -2*x+3*y-6*z ≤ 0 by omega),
        abs_of_nonneg (show 0 ≤ 3*x+6*y+2*z by omega)]
      omega
  · apply finish (-2*x-6*y+3*z) (6*x-3*y-2*z) (3*x+2*y+6*z)
    · nlinarith only [he]
    · rw [span,abs_of_nonpos (show -2*x-6*y+3*z ≤ 0 by omega),
        abs_of_nonneg (show 0 ≤ 6*x-3*y-2*z by omega),
        abs_of_nonneg (show 0 ≤ 3*x+2*y+6*z by omega)]
      omega

end ModThreeSpread

namespace ModThreeSpread

set_option maxHeartbeats 0 in
theorem seven_descent_certificate (x y z : ℤ) (h : 49 ∣ x^2+y^2+z^2) :
    SevenDescent.Certificate x y z := by
  have hm := (((Int.mod_modEq x 49).pow 2).add ((Int.mod_modEq y 49).pow 2)).add
    ((Int.mod_modEq z 49).pow 2)
  have hh : ((x%49)^2+(y%49)^2+(z%49)^2)%49=0 := (show _=_ from hm).trans
    (Int.dvd_iff_emod_eq_zero.mp h)
  have ht := SevenDescent.residue_certificate ⟨(x%49).toNat,by omega⟩
    ⟨(y%49).toNat,by omega⟩ ⟨(z%49).toNat,by omega⟩
  have hxt : ((x%49).toNat:ℤ)=x%49 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hyt : ((y%49).toNat:ℤ)=y%49 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hzt : ((z%49).toNat:ℤ)=z%49 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [hxt,hyt,hzt] at ht
  have ho := ht hh
  have hx7 : (x%49)%7=x%7 := by omega
  have hy7 : (y%49)%7=y%7 := by omega
  have hz7 : (z%49)%7=z%7 := by omega
  simpa only [SevenDescent.Certificate,Int.add_emod,Int.mul_emod,Int.sub_emod,
    Int.neg_emod,Int.emod_emod,hx7,hy7,hz7] using ho

theorem descent_fortynine (n : ℤ) (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=49*n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n := by
  obtain ⟨x,y,z,he⟩ := hrep
  have hh := seven_descent_certificate x y z ⟨n,he⟩
  unfold SevenDescent.Certificate at hh
  simp only [← Int.dvd_iff_emod_eq_zero] at hh
  rcases hh with h | h | h | h | h | h | h | h | h
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := h
    exact ⟨a,b,c,by nlinarith only [he]⟩
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]

theorem balanced_fortynine {n : ℤ} (hdiv : 49 ∣ n)
    (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) : Balanced n := by
  obtain ⟨m,rfl⟩ := hdiv
  obtain ⟨x,y,z,hm⟩ := exists_maximizer (descent_fortynine m hrep)
  obtain ⟨hy,hyx,hzy⟩ := maximizer_ordered hm
  have he : x^2+y^2+|z|^2=m := by simpa only [sq_abs] using hm.1
  exact seven_rep_bound he (abs_nonneg _) hzy hyx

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

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem width_bound_fortynine {n : ℕ} (hdiv : 49 ∣ n) : 2*(width n)^2 ≤ n := by
  cases hs : spread n with
  | none => simp [width,hs]
  | some s =>
    obtain ⟨x,y,z,hr,hw⟩ := (spread_attains n s).mp ⟨s,hs,le_rfl⟩
    apply width_bound_of_balanced
    apply ModThreeSpread.balanced_fortynine (by exact_mod_cast hdiv)
    refine ⟨x,y,z,?_⟩
    exact_mod_cast hr.2.2.symm

theorem not_record_fortynine {n : ℕ} (hg : 256 < n) (hdiv : 49 ∣ n) :
    n ∉ recordsThrough n := by
  obtain ⟨b,hb,hbn,hbound⟩ := half_lower_envelope n hg
  have hw := width_bound_fortynine hdiv
  intro hr
  have hlt := ((record_iff (by omega : 0<n)).mp hr).2 b hb hbn
  have hh := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
  omega

end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem not_record_4free_below (n : ℕ) (hg : 445<n) (hu : n≤65535)
    (h4 : ¬4∣n) : ¬Record n := by
  intro hr
  have h8 := record_mod_eight (by omega) hr
  by_cases small : n≤1258
  · by_cases he : n∈exceptions
    · exact exception_not_record hg he hr
    · exact not_record_of_narrow hg (small_narrow (by omega) small h4 h8 he) hr
  · obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := FiniteSpread.narrow_to_65535 (by omega) hu
      (by simpa only [Nat.dvd_iff_mod_eq_zero] using h4) h8
    exact not_record_of_narrow hg ⟨x,y,z,⟨hzy,hyx,he.symm⟩,hw⟩ hr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.H2.R1.lean (via LTS Wiki)
theorem record_scaling_below {k : ℕ} (hk : 445 < k) (hu : k ≤ 65535) :
    Record k ↔ ∃ m, 112 ≤ m ∧ Record m ∧ k=4*m := by
  have hfree := not_record_4free_below
  constructor
  · intro hr
    have hd : 4 ∣ k := by
      by_contra hn
      exact hfree k hk hu hn hr
    obtain ⟨m,rfl⟩ := hd
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < 4*m)).mp hr
    rw [width_four] at hp hl
    refine ⟨m,by omega,(record_iff (by omega)).mpr ⟨by omega,?_⟩,rfl⟩
    intro i hi hm
    have h := hl (4*i) (by omega) (by omega)
    rw [width_four] at h
    omega
  · rintro ⟨m,hm,hr,rfl⟩
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < m)).mp hr
    have h8 := hl 64 (by omega) (by omega)
    rw [show width 64=8 by simpa using width_power_four 3] at h8
    have h17 : ∀ i, 0 < i → i ≤ 445 → width i < 18 :=
      ((peak_lt 445 18).mp (by rw [F_445]; decide)).2
    apply (record_iff (by omega)).mpr
    rw [width_four]
    refine ⟨by omega,?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hi4
      by_cases hsmall : i ≤ 445
      · have h := h17 i hi hsmall
        omega
      by_cases hdiv : 4 ∣ i
      · obtain ⟨j,rfl⟩ := hdiv
        rw [width_four]
        have h := hl j (by omega) (by omega)
        omega
      · by_contra! hbig
        apply hfree i (by omega) (by omega) hdiv
        apply (record_iff hi).mpr
        refine ⟨by omega,fun j hj hjr => ?_⟩
        have h := ih j hjr hj (by omega)
        omega


end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

def expectedRecords : List ℕ := [1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445, 520, 592, 928, 1024, 1780, 2080, 2368, 3712, 4096, 7120, 8320, 9472, 14848, 16384, 28480, 33280, 37888, 59392]

theorem expected_small {n : ℕ} (hn : n≤445) :
    n∈expectedRecords ↔ n∈(#[1,4,10,16,37,58,64,130,148,232,256,445]:Array ℕ) := by
  simp [expectedRecords]
  omega

theorem expected_large {n : ℕ} (hn : 445<n) (hu : n≤65535) :
    n∈expectedRecords ↔ ∃ m, m∈expectedRecords ∧ 112 ≤ m ∧ n=4*m := by
  simp only [expectedRecords,List.mem_cons,List.not_mem_nil,or_false]
  simp only [or_and_right,exists_or,exists_eq_left]
  norm_num
  omega

theorem record_set_to_65535 {n : ℕ} (hu : n≤65535) :
    n∈recordsThrough n ↔ n∈expectedRecords := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n≤445
    · exact (initial_record_set n hs).trans (expected_small hs).symm
    · change Record n ↔ _
      rw [record_scaling_below (by omega) hu,expected_large (by omega) hu]
      constructor
      · rintro ⟨m,hm,hr,he⟩
        exact ⟨m,(ih m (by omega) (by omega)).mp hr,hm,he⟩
      · rintro ⟨m,hr,hm,he⟩
        exact ⟨m,hm,(ih m (by omega) (by omega)).mpr hr,he⟩



theorem bounded_record_count {k : ℕ} (hk : k≤65536) :
    Nat.count (fun j => j∈recordsThrough j) k =
    (expectedRecords.toFinset.filter (fun j => j<k)).card := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
  constructor
  · rintro ⟨hjk,hj⟩
    exact ⟨(record_set_to_65535 (by omega)).mp hj,hjk⟩
  · rintro ⟨hj,hjk⟩
    exact ⟨hjk,(record_set_to_65535 (by omega)).mpr hj⟩

theorem bounded_entry {i k : ℕ} (hk : k≤65535) (hm : k∈expectedRecords)
    (hc : (expectedRecords.toFinset.filter (fun j => j<k)).card=i) : a (i+1)=k := by
  have ht := Nat.nth_count (p:=fun j => j∈recordsThrough j) ((record_set_to_65535 hk).mpr hm)
  rw [bounded_record_count (by omega),hc] at ht
  simpa only [a,Nat.add_sub_cancel] using ht

theorem entry1 : a 1=1 := by
  apply bounded_entry (i:=0) <;> decide +kernel

theorem entry2 : a 2=4 := by
  apply bounded_entry (i:=1) <;> decide +kernel

theorem entry3 : a 3=10 := by
  apply bounded_entry (i:=2) <;> decide +kernel

theorem entry4 : a 4=16 := by
  apply bounded_entry (i:=3) <;> decide +kernel

theorem entry5 : a 5=37 := by
  apply bounded_entry (i:=4) <;> decide +kernel

theorem entry6 : a 6=58 := by
  apply bounded_entry (i:=5) <;> decide +kernel

theorem entry7 : a 7=64 := by
  apply bounded_entry (i:=6) <;> decide +kernel

theorem entry8 : a 8=130 := by
  apply bounded_entry (i:=7) <;> decide +kernel

theorem entry9 : a 9=148 := by
  apply bounded_entry (i:=8) <;> decide +kernel

theorem entry10 : a 10=232 := by
  apply bounded_entry (i:=9) <;> decide +kernel

theorem entry11 : a 11=256 := by
  apply bounded_entry (i:=10) <;> decide +kernel

theorem entry12 : a 12=445 := by
  apply bounded_entry (i:=11) <;> decide +kernel

theorem entry13 : a 13=520 := by
  apply bounded_entry (i:=12) <;> decide +kernel

theorem entry14 : a 14=592 := by
  apply bounded_entry (i:=13) <;> decide +kernel

theorem entry15 : a 15=928 := by
  apply bounded_entry (i:=14) <;> decide +kernel

theorem entry16 : a 16=1024 := by
  apply bounded_entry (i:=15) <;> decide +kernel

theorem entry17 : a 17=1780 := by
  apply bounded_entry (i:=16) <;> decide +kernel

theorem entry18 : a 18=2080 := by
  apply bounded_entry (i:=17) <;> decide +kernel

theorem entry19 : a 19=2368 := by
  apply bounded_entry (i:=18) <;> decide +kernel

theorem entry20 : a 20=3712 := by
  apply bounded_entry (i:=19) <;> decide +kernel

theorem entry21 : a 21=4096 := by
  apply bounded_entry (i:=20) <;> decide +kernel

theorem entry22 : a 22=7120 := by
  apply bounded_entry (i:=21) <;> decide +kernel

theorem entry23 : a 23=8320 := by
  apply bounded_entry (i:=22) <;> decide +kernel

theorem entry24 : a 24=9472 := by
  apply bounded_entry (i:=23) <;> decide +kernel

theorem entry25 : a 25=14848 := by
  apply bounded_entry (i:=24) <;> decide +kernel

theorem entry26 : a 26=16384 := by
  apply bounded_entry (i:=25) <;> decide +kernel

theorem entry27 : a 27=28480 := by
  apply bounded_entry (i:=26) <;> decide +kernel

theorem entry28 : a 28=33280 := by
  apply bounded_entry (i:=27) <;> decide +kernel

theorem entry29 : a 29=37888 := by
  apply bounded_entry (i:=28) <;> decide +kernel

theorem entry30 : a 30=59392 := by
  apply bounded_entry (i:=29) <;> decide +kernel

theorem entry31 : a 31=65536 := by
  have hr : 65536∈recordsThrough 65536 := by simpa using power_four_record 8
  have ht := Nat.nth_count (p:=fun j => j∈recordsThrough j) hr
  rw [bounded_record_count (by omega)] at ht
  have hc : (expectedRecords.toFinset.filter (fun j => j<65536)).card=30 := by decide +kernel
  rw [hc] at ht
  exact ht

theorem recurrence_through31 (n : ℕ) (hn : 13≤n) (hu : n≤31) : a n=4*a (n-5) := by
  interval_cases n <;> norm_num [entry1,entry2,entry3,entry4,entry5,entry6,entry7,entry8,entry9,entry10,entry11,entry12,entry13,entry14,entry15,entry16,entry17,entry18,entry19,entry20,entry21,entry22,entry23,entry24,entry25,entry26,entry27,entry28,entry29,entry30,entry31]

end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.H2.R1.lean (via LTS Wiki)
theorem tail_scaling_from_finite_cores {B : ℕ}
    (hfree : ∀ n, B < n → ¬ 4 ∣ n → ¬Record n) :
    ∃ K : ℕ, 0 < K ∧ Record K ∧ ∀ k, 4*K ≤ k →
      (Record k ↔ ∃ m, K ≤ m ∧ Record m ∧ k=4*m) := by
  let t := B
  have ht : B < (4:ℕ)^t := Nat.lt_pow_self (by decide : 1 < (4:ℕ))
  let K := 4^t
  have hK : 0 < K := by positivity
  have hBK : B<K := ht
  have hbase : ∀ i, i≤B → width i < width K := by
    intro i hi
    have hs := width_sq_le i
    have hKsq : (width K)^2=K := by
      dsimp [K]
      rw [width_power_four]
      rw [← pow_mul,show t*2=2*t by omega,pow_mul]
      norm_num
    nlinarith
  refine ⟨K,hK,power_four_record t,?_⟩
  intro k hk
  constructor
  · intro hr
    have hd : 4∣k := by
      by_contra hd
      exact hfree k (by omega) hd hr
    obtain ⟨m,rfl⟩ := hd
    exact ⟨m,by omega,record_four_imp_record m (by omega) hr,rfl⟩
  · rintro ⟨m,hm,hr,rfl⟩
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < m)).mp hr
    have hKm : width K ≤ width m := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hl K hK hlt)
    apply (record_iff (by omega)).mpr
    rw [width_four]
    refine ⟨by omega,?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hi4
      by_cases hsmall : i≤B
      · have hb := hbase i hsmall
        omega
      by_cases hdiv : 4∣i
      · obtain ⟨j,rfl⟩ := hdiv
        rw [width_four]
        have hh := hl j (by omega) (by omega)
        omega
      · by_contra! hbig
        apply hfree i (by omega) hdiv
        apply (record_iff hi).mpr
        refine ⟨by omega,fun j hj hjr => ?_⟩
        have hh := ih j hjr hj (by omega)
        omega



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.lean (via LTS Wiki)
open Finset
theorem count_tail_scaled {p : ℕ → Prop} [DecidablePred p]
    (K : ℕ) (h : ∀ k, 4*K ≤ k → (p k ↔ ∃ j, K ≤ j ∧ p j ∧ k = 4 * j))
    (m : ℕ) (hm : K ≤ m) :
    Nat.count p (4 * m) + Nat.count p K = Nat.count p m + Nat.count p (4*K) := by
  let mid := (range m).filter fun j => K ≤ j ∧ p j
  let f := fun j : ℕ => 4 * j
  have split_scaled : (range (4 * m)).filter p = (range (4*K)).filter p ∪ mid.image f := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mem_image, mid, f, and_assoc]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases small : k < (4*K)
      · exact Or.inl ⟨small, hp⟩
      · obtain ⟨j, hj, hjp, rfl⟩ := (h k (by omega)).mp hp
        exact Or.inr ⟨j, by omega, hj, hjp, rfl⟩
    · rintro (⟨hlt, hp⟩ | ⟨j, hjlt, hj, hjp, rfl⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, (h (4 * j) (by omega)).mpr ⟨j, hj, hjp, rfl⟩⟩
  have split_unscaled : (range m).filter p = (range K).filter p ∪ mid := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mid, and_assoc]
    by_cases hk : p k <;> simp [hk] <;> omega
  have hd1 : Disjoint ((range (4*K)).filter p) (mid.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range] at hk₁
    simp only [mem_image, mem_filter, mem_range, mid, f] at hk₂
    obtain ⟨j, ⟨_, hj, _⟩, rfl⟩ := hk₂
    omega
  have hd2 : Disjoint ((range K).filter p) mid := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range, mid] at hk₁ hk₂
    omega
  have scaledCount : Nat.count p (4 * m) = Nat.count p (4*K) + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_scaled,
      card_union_of_disjoint hd1]
    rw [card_image_of_injective mid (show Function.Injective f from fun x y hxy => by
      dsimp [f] at hxy
      omega)]
  have baseCount : Nat.count p m = Nat.count p K + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_unscaled,
      card_union_of_disjoint hd2]
  omega


theorem eventual_period_from_finite_cores {B : ℕ}
    (hfree : ∀ n, B < n → ¬ 4 ∣ n → ¬Record n) :
    ∃ h N : ℕ, 0 < h ∧ ∀ n, N ≤ n → a (n+h)=4*a n := by
  obtain ⟨K,hK,hrK,hscale⟩ := tail_scaling_from_finite_cores hfree
  let p : ℕ → Prop := fun k => k∈recordsThrough k
  letI : DecidablePred p := fun k => inferInstanceAs (Decidable (k∈recordsThrough k))
  have hstrict : Nat.count p K < Nat.count p (4*K) :=
    Nat.count_strict_mono hrK (by omega)
  let h := Nat.count p (4*K)-Nat.count p K
  refine ⟨h,Nat.count p K+1,by dsimp [h]; omega,?_⟩
  intro n hn
  let m := Nat.nth p (n-1)
  have hm : p m := Nat.nth_mem_of_infinite infinitely_many_records _
  have hcm : Nat.count p m=n-1 := Nat.count_nth_of_infinite infinitely_many_records _
  have hKm : K ≤ m := by
    by_contra! hsmall
    have hs := Nat.count_strict_mono hm hsmall
    rw [hcm] at hs
    omega
  have h4m : p (4*m) := (hscale (4*m) (by omega)).mpr ⟨m,hKm,hm,rfl⟩
  have hcount := count_tail_scaled (p:=p) K hscale m hKm
  rw [hcm] at hcount
  have hindex : Nat.count p (4*m)=n+h-1 := by dsimp [h]; omega
  have hi := Nat.nth_count (p:=p) h4m
  rw [hindex] at hi
  change Nat.nth p (n+h-1)=4*Nat.nth p (n-1)
  exact hi

end ThreeSquareSpread

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace QuaternionBalance
theorem normalized_balancing (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ 1) (hC : 0 ≤ C ∧ C ≤ 1) (hCB : C ≤ B)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    ∃ i : Fin 144, 11*(span (transform i a b c d x y z).1
      (transform i a b c d x y z).2.1 (transform i a b c d x y z).2.2)^2 ≤
      6*(x^2+y^2+z^2) := by
  by_cases ht : 2*y ≤ x
  ·
    by_cases hh : B ≤ (1/2:ℝ)
    · have hB : 0 ≤ B ∧ B ≤ (1/2:ℝ) := ⟨hB.1,hh⟩
      by_cases hh : C ≤ (1/2:ℝ)
      · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
        by_cases hh : B ≤ (1/4:ℝ)
        · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (1/8:ℝ)
            · have hB : 0 ≤ B ∧ B ≤ (1/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (1/8:ℝ)
              · have hC : 0 ≤ C ∧ C ≤ (1/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (1/16:ℝ)
                · have hB : 0 ≤ B ∧ B ≤ (1/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (1/16:ℝ)
                  · have hC : 0 ≤ C ∧ C ≤ (1/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      by_cases hh : B ≤ (1/32:ℝ)
                      · have hB : 0 ≤ B ∧ B ≤ (1/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨19,by decide⟩,?_⟩
                        simpa only [transform,Q19] using box3 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (1/32:ℝ) ≤ B ∧ B ≤ (1/16:ℝ) := ⟨by linarith,hB.2⟩
                        refine ⟨⟨83,by decide⟩,?_⟩
                        simpa only [transform,Q83] using box4 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨33,by decide⟩,?_⟩
                      simpa only [transform,Q33] using box5 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (1/16:ℝ) ≤ C ∧ C ≤ (1/8:ℝ) := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box6 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨33,by decide⟩,?_⟩
                      simpa only [transform,Q33] using box7 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (1/16:ℝ) ≤ B ∧ B ≤ (1/8:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (1/16:ℝ)
                  · have hC : 0 ≤ C ∧ C ≤ (1/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨65,by decide⟩,?_⟩
                      simpa only [transform,Q65] using box8 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨65,by decide⟩,?_⟩
                      simpa only [transform,Q65] using box9 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (1/16:ℝ) ≤ C ∧ C ≤ (1/8:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box10 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨33,by decide⟩,?_⟩
                simpa only [transform,Q33] using box11 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (1/8:ℝ)
              · have hC : 0 ≤ C ∧ C ≤ (1/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨65,by decide⟩,?_⟩
                simpa only [transform,Q65] using box13 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (3/16:ℝ)
                · have hB : (1/8:ℝ) ≤ B ∧ B ≤ (3/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box14 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (3/16:ℝ) ≤ B ∧ B ≤ (1/4:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨33,by decide⟩,?_⟩
                  simpa only [transform,Q33] using box15 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (1/8:ℝ)
            · have hB : 0 ≤ B ∧ B ≤ (1/8:ℝ) := ⟨hB.1,hh⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
            · have hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨33,by decide⟩,?_⟩
              simpa only [transform,Q33] using box17 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
        · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (3/8:ℝ)
            · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
              refine ⟨⟨65,by decide⟩,?_⟩
              simpa only [transform,Q65] using box20 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨65,by decide⟩,?_⟩
              simpa only [transform,Q65] using box21 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (3/8:ℝ)
            · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (3/8:ℝ)
              · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box24 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨65,by decide⟩,?_⟩
                simpa only [transform,Q65] using box25 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (3/8:ℝ)
              · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨33,by decide⟩,?_⟩
                simpa only [transform,Q33] using box27 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨33,by decide⟩,?_⟩
                simpa only [transform,Q33] using box29 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
      · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
        by_cases hh : B ≤ (1/4:ℝ)
        · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
          exfalso
          linarith [hC.1,hB.2,hCB]
        · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (3/8:ℝ)
            · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
            · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (7/16:ℝ)
                · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (7/16:ℝ) := ⟨hB.1,hh⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
                · have hB : (7/16:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨33,by decide⟩,?_⟩
                  simpa only [transform,Q33] using box33 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            exfalso
            linarith [hC.1,hB.2,hCB]
    · have hB : (1/2:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
      by_cases hh : C ≤ (1/2:ℝ)
      · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
        by_cases hh : B ≤ (3/4:ℝ)
        · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              refine ⟨⟨65,by decide⟩,?_⟩
              simpa only [transform,Q65] using box36 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨65,by decide⟩,?_⟩
              simpa only [transform,Q65] using box37 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (3/8:ℝ)
              · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨65,by decide⟩,?_⟩
                simpa only [transform,Q65] using box39 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (9/16:ℝ)
                · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (9/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨33,by decide⟩,?_⟩
                  simpa only [transform,Q33] using box42 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨65,by decide⟩,?_⟩
                  simpa only [transform,Q65] using box43 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (3/8:ℝ)
              · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨65,by decide⟩,?_⟩
                simpa only [transform,Q65] using box46 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (11/16:ℝ)
                · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨65,by decide⟩,?_⟩
                  simpa only [transform,Q65] using box47 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨65,by decide⟩,?_⟩
                  simpa only [transform,Q65] using box48 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
        · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              refine ⟨⟨74,by decide⟩,?_⟩
              simpa only [transform,Q74] using box50 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (1/8:ℝ)
              · have hC : 0 ≤ C ∧ C ≤ (1/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨65,by decide⟩,?_⟩
                  simpa only [transform,Q65] using box53 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  refine ⟨⟨74,by decide⟩,?_⟩
                  simpa only [transform,Q74] using box54 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨10,by decide⟩,?_⟩
                simpa only [transform,Q10] using box55 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (3/8:ℝ)
              · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨10,by decide⟩,?_⟩
                simpa only [transform,Q10] using box58 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨74,by decide⟩,?_⟩
                simpa only [transform,Q74] using box59 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              refine ⟨⟨74,by decide⟩,?_⟩
              simpa only [transform,Q74] using box60 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
      · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
        by_cases hh : B ≤ (3/4:ℝ)
        · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box62 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨83,by decide⟩,?_⟩
                simpa only [transform,Q83] using box67 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box70 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (11/16:ℝ)
                · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨83,by decide⟩,?_⟩
                  simpa only [transform,Q83] using box74 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (11/16:ℝ)
                  · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box79 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨42,by decide⟩,?_⟩
                    simpa only [transform,Q42] using box81 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (11/16:ℝ)
                · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
                · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨42,by decide⟩,?_⟩
                    simpa only [transform,Q42] using box85 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    exfalso
                    linarith [hC.1,hB.2,hCB]
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
        · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨74,by decide⟩,?_⟩
                simpa only [transform,Q74] using box87 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (11/16:ℝ)
                  · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box91 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box93 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨74,by decide⟩,?_⟩
                  simpa only [transform,Q74] using box95 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨74,by decide⟩,?_⟩
                simpa only [transform,Q74] using box98 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨74,by decide⟩,?_⟩
                  simpa only [transform,Q74] using box103 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  refine ⟨⟨10,by decide⟩,?_⟩
                  simpa only [transform,Q10] using box104 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box106 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box108 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨42,by decide⟩,?_⟩
                    simpa only [transform,Q42] using box111 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box114 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box117 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box120 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨42,by decide⟩,?_⟩
                    simpa only [transform,Q42] using box124 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    exfalso
                    linarith [hC.1,hB.2,hCB]
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box129 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box132 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨74,by decide⟩,?_⟩
                    simpa only [transform,Q74] using box137 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨74,by decide⟩,?_⟩
                      simpa only [transform,Q74] using box142 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box143 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box144 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box148 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box153 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨74,by decide⟩,?_⟩
                      simpa only [transform,Q74] using box156 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨74,by decide⟩,?_⟩
                      simpa only [transform,Q74] using box159 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨42,by decide⟩,?_⟩
                      simpa only [transform,Q42] using box162 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      by_cases hh : B ≤ (31/32:ℝ)
                      · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨42,by decide⟩,?_⟩
                        simpa only [transform,Q42] using box167 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                        refine ⟨⟨42,by decide⟩,?_⟩
                        simpa only [transform,Q42] using box170 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      by_cases hh : B ≤ (31/32:ℝ)
                      · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨10,by decide⟩,?_⟩
                        simpa only [transform,Q10] using box173 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                        refine ⟨⟨10,by decide⟩,?_⟩
                        simpa only [transform,Q10] using box178 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
  by_cases ht : x ≤ 2*z
  ·
    refine ⟨⟨96,by decide⟩,?_⟩
    simpa only [transform,Q96] using box0 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
  by_cases ht : x ≤ 2*(y-z)
  ·
    by_cases hh : B ≤ (1/2:ℝ)
    · have hB : 0 ≤ B ∧ B ≤ (1/2:ℝ) := ⟨hB.1,hh⟩
      by_cases hh : C ≤ (1/2:ℝ)
      · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
        by_cases hh : B ≤ (1/4:ℝ)
        · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
          refine ⟨⟨80,by decide⟩,?_⟩
          simpa only [transform,Q80] using box1 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
        · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            refine ⟨⟨10,by decide⟩,?_⟩
            simpa only [transform,Q10] using box18 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (3/8:ℝ)
            · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
              refine ⟨⟨11,by decide⟩,?_⟩
              simpa only [transform,Q11] using box22 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨51,by decide⟩,?_⟩
              simpa only [transform,Q51] using box26 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
      · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
        by_cases hh : B ≤ (1/4:ℝ)
        · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
          exfalso
          linarith [hC.1,hB.2,hCB]
        · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (3/8:ℝ)
            · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
            · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨11,by decide⟩,?_⟩
              simpa only [transform,Q11] using box31 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            exfalso
            linarith [hC.1,hB.2,hCB]
    · have hB : (1/2:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
      by_cases hh : C ≤ (1/2:ℝ)
      · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
        by_cases hh : B ≤ (3/4:ℝ)
        · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box34 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              refine ⟨⟨51,by decide⟩,?_⟩
              simpa only [transform,Q51] using box38 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              refine ⟨⟨19,by decide⟩,?_⟩
              simpa only [transform,Q19] using box44 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
        · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (1/4:ℝ)
          · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box49 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box56 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
      · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
        by_cases hh : B ≤ (3/4:ℝ)
        · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨11,by decide⟩,?_⟩
                simpa only [transform,Q11] using box63 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨11,by decide⟩,?_⟩
                simpa only [transform,Q11] using box68 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨51,by decide⟩,?_⟩
                simpa only [transform,Q51] using box71 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (11/16:ℝ)
                · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box75 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨51,by decide⟩,?_⟩
                  simpa only [transform,Q51] using box78 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (5/8:ℝ)
            · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
            · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (11/16:ℝ)
                · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
                · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box84 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
        · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
          by_cases hh : C ≤ (3/4:ℝ)
          · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box88 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  refine ⟨⟨51,by decide⟩,?_⟩
                  simpa only [transform,Q51] using box90 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box96 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (5/8:ℝ)
              · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box99 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                refine ⟨⟨51,by decide⟩,?_⟩
                simpa only [transform,Q51] using box101 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
          · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
            by_cases hh : B ≤ (7/8:ℝ)
            · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box105 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box112 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨51,by decide⟩,?_⟩
                    simpa only [transform,Q51] using box115 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box118 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box121 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (13/16:ℝ)
                · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
                · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box125 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box127 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    exfalso
                    linarith [hC.1,hB.2,hCB]
            · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
              by_cases hh : C ≤ (7/8:ℝ)
              · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box130 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box133 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box135 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (13/16:ℝ)
                  · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box138 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box140 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
              · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                by_cases hh : B ≤ (15/16:ℝ)
                · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box145 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      by_cases hh : B ≤ (29/32:ℝ)
                      · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box149 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨by linarith,hB.2⟩
                        refine ⟨⟨51,by decide⟩,?_⟩
                        simpa only [transform,Q51] using box151 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box154 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      by_cases hh : B ≤ (29/32:ℝ)
                      · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ) := ⟨hB.1,hh⟩
                        exfalso
                        linarith [hC.1,hB.2,hCB]
                      · have hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨by linarith,hB.2⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box157 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                  by_cases hh : C ≤ (15/16:ℝ)
                  · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box160 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      by_cases hh : B ≤ (31/32:ℝ)
                      · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨19,by decide⟩,?_⟩
                        simpa only [transform,Q19] using box163 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                        refine ⟨⟨19,by decide⟩,?_⟩
                        simpa only [transform,Q19] using box165 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                  · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                    by_cases hh : a ≤ (231/250:ℝ)
                    · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                      by_cases hh : B ≤ (31/32:ℝ)
                      · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box168 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                        refine ⟨⟨19,by decide⟩,?_⟩
                        simpa only [transform,Q19] using box171 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                    · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                      by_cases hh : B ≤ (31/32:ℝ)
                      · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                        by_cases hh : C ≤ (31/32:ℝ)
                        · have hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ) := ⟨hC.1,hh⟩
                          refine ⟨⟨11,by decide⟩,?_⟩
                          simpa only [transform,Q11] using box174 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                        · have hC : (31/32:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                          refine ⟨⟨11,by decide⟩,?_⟩
                          simpa only [transform,Q11] using box176 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                      · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                        by_cases hh : C ≤ (31/32:ℝ)
                        · have hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ) := ⟨hC.1,hh⟩
                          refine ⟨⟨19,by decide⟩,?_⟩
                          simpa only [transform,Q19] using box179 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
                        · have hC : (31/32:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                          refine ⟨⟨11,by decide⟩,?_⟩
                          simpa only [transform,Q11] using box181 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht
  have ht₁ : x ≤ 2*y := by linarith
  have ht₂ : 2*z ≤ x := by linarith
  have ht₃ : 2*(y-z) ≤ x := by linarith
  by_cases hh : B ≤ (1/2:ℝ)
  · have hB : 0 ≤ B ∧ B ≤ (1/2:ℝ) := ⟨hB.1,hh⟩
    by_cases hh : C ≤ (1/2:ℝ)
    · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
      by_cases hh : B ≤ (1/4:ℝ)
      · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
        by_cases hh : C ≤ (1/4:ℝ)
        · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
          by_cases hh : B ≤ (1/8:ℝ)
          · have hB : 0 ≤ B ∧ B ≤ (1/8:ℝ) := ⟨hB.1,hh⟩
            refine ⟨⟨80,by decide⟩,?_⟩
            simpa only [transform,Q80] using box2 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ) := ⟨by linarith,hB.2⟩
            refine ⟨⟨16,by decide⟩,?_⟩
            simpa only [transform,Q16] using box12 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
          refine ⟨⟨80,by decide⟩,?_⟩
          simpa only [transform,Q80] using box16 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
      · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
        by_cases hh : C ≤ (1/4:ℝ)
        · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
          refine ⟨⟨16,by decide⟩,?_⟩
          simpa only [transform,Q16] using box19 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
          by_cases hh : B ≤ (3/8:ℝ)
          · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
            refine ⟨⟨80,by decide⟩,?_⟩
            simpa only [transform,Q80] using box23 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (3/8:ℝ)
            · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
              refine ⟨⟨16,by decide⟩,?_⟩
              simpa only [transform,Q16] using box28 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
              refine ⟨⟨16,by decide⟩,?_⟩
              simpa only [transform,Q16] using box30 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
    · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
      by_cases hh : B ≤ (1/4:ℝ)
      · have hB : 0 ≤ B ∧ B ≤ (1/4:ℝ) := ⟨hB.1,hh⟩
        exfalso
        linarith [hC.1,hB.2,hCB]
      · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
        by_cases hh : C ≤ (3/4:ℝ)
        · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
          by_cases hh : B ≤ (3/8:ℝ)
          · have hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ) := ⟨hB.1,hh⟩
            exfalso
            linarith [hC.1,hB.2,hCB]
          · have hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ) := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (5/8:ℝ)
            · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
              refine ⟨⟨11,by decide⟩,?_⟩
              simpa only [transform,Q11] using box32 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
        · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
          exfalso
          linarith [hC.1,hB.2,hCB]
  · have hB : (1/2:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
    by_cases hh : C ≤ (1/2:ℝ)
    · have hC : 0 ≤ C ∧ C ≤ (1/2:ℝ) := ⟨hC.1,hh⟩
      by_cases hh : B ≤ (3/4:ℝ)
      · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
        by_cases hh : C ≤ (1/4:ℝ)
        · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
          refine ⟨⟨16,by decide⟩,?_⟩
          simpa only [transform,Q16] using box35 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
          by_cases hh : B ≤ (5/8:ℝ)
          · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
            by_cases hh : C ≤ (3/8:ℝ)
            · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ) := ⟨hC.1,hh⟩
              refine ⟨⟨16,by decide⟩,?_⟩
              simpa only [transform,Q16] using box40 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
              refine ⟨⟨19,by decide⟩,?_⟩
              simpa only [transform,Q19] using box41 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box45 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
      · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
        by_cases hh : C ≤ (1/4:ℝ)
        · have hC : 0 ≤ C ∧ C ≤ (1/4:ℝ) := ⟨hC.1,hh⟩
          by_cases hh : B ≤ (7/8:ℝ)
          · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
            refine ⟨⟨10,by decide⟩,?_⟩
            simpa only [transform,Q10] using box51 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box52 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ) := ⟨by linarith,hC.2⟩
          by_cases hh : B ≤ (7/8:ℝ)
          · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box57 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
            refine ⟨⟨19,by decide⟩,?_⟩
            simpa only [transform,Q19] using box61 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
    · have hC : (1/2:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
      by_cases hh : B ≤ (3/4:ℝ)
      · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨hB.1,hh⟩
        by_cases hh : C ≤ (3/4:ℝ)
        · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
          by_cases hh : B ≤ (5/8:ℝ)
          · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
            by_cases hh : C ≤ (5/8:ℝ)
            · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
              by_cases hh : B ≤ (9/16:ℝ)
              · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (9/16:ℝ) := ⟨hB.1,hh⟩
                refine ⟨⟨11,by decide⟩,?_⟩
                simpa only [transform,Q11] using box64 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (9/16:ℝ)
                · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (9/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box65 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (9/16:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨by linarith,hC.2⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box66 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
              by_cases hh : B ≤ (9/16:ℝ)
              · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (9/16:ℝ) := ⟨hB.1,hh⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
              · have hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨by linarith,hB.2⟩
                refine ⟨⟨11,by decide⟩,?_⟩
                simpa only [transform,Q11] using box69 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (5/8:ℝ)
            · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
              by_cases hh : B ≤ (11/16:ℝ)
              · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box72 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box73 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
              by_cases hh : B ≤ (11/16:ℝ)
              · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                by_cases hh : C ≤ (11/16:ℝ)
                · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box76 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box77 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (11/16:ℝ)
                · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box80 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box82 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box83 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
          by_cases hh : B ≤ (5/8:ℝ)
          · have hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ) := ⟨hB.1,hh⟩
            exfalso
            linarith [hC.1,hB.2,hCB]
          · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (7/8:ℝ)
            · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
              by_cases hh : B ≤ (11/16:ℝ)
              · have hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ) := ⟨hB.1,hh⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
              · have hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ) := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (13/16:ℝ)
                · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box86 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
            · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
              exfalso
              linarith [hC.1,hB.2,hCB]
      · have hB : (3/4:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
        by_cases hh : C ≤ (3/4:ℝ)
        · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨hC.1,hh⟩
          by_cases hh : B ≤ (7/8:ℝ)
          · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
            by_cases hh : C ≤ (5/8:ℝ)
            · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
              refine ⟨⟨19,by decide⟩,?_⟩
              simpa only [transform,Q19] using box89 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
              by_cases hh : B ≤ (13/16:ℝ)
              · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                by_cases hh : C ≤ (11/16:ℝ)
                · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box92 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box94 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                refine ⟨⟨19,by decide⟩,?_⟩
                simpa only [transform,Q19] using box97 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
          · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (5/8:ℝ)
            · have hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ) := ⟨hC.1,hh⟩
              refine ⟨⟨19,by decide⟩,?_⟩
              simpa only [transform,Q19] using box100 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ) := ⟨by linarith,hC.2⟩
              refine ⟨⟨51,by decide⟩,?_⟩
              simpa only [transform,Q51] using box102 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
        · have hC : (3/4:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
          by_cases hh : B ≤ (7/8:ℝ)
          · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨hB.1,hh⟩
            by_cases hh : C ≤ (7/8:ℝ)
            · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
              by_cases hh : B ≤ (13/16:ℝ)
              · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                by_cases hh : C ≤ (13/16:ℝ)
                · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box107 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (25/32:ℝ)
                    · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (25/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box109 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (25/32:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨by linarith,hB.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box110 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                  refine ⟨⟨11,by decide⟩,?_⟩
                  simpa only [transform,Q11] using box113 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (13/16:ℝ)
                · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨51,by decide⟩,?_⟩
                  simpa only [transform,Q51] using box116 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box119 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (27/32:ℝ)
                    · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (27/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box122 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (27/32:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box123 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
              by_cases hh : B ≤ (13/16:ℝ)
              · have hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ) := ⟨hB.1,hh⟩
                exfalso
                linarith [hC.1,hB.2,hCB]
              · have hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ) := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (15/16:ℝ)
                · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box126 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box128 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                  exfalso
                  linarith [hC.1,hB.2,hCB]
          · have hB : (7/8:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
            by_cases hh : C ≤ (7/8:ℝ)
            · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨hC.1,hh⟩
              by_cases hh : B ≤ (15/16:ℝ)
              · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                by_cases hh : C ≤ (13/16:ℝ)
                · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box131 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box134 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box136 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (13/16:ℝ)
                · have hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ) := ⟨hC.1,hh⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box139 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ) := ⟨by linarith,hC.2⟩
                  refine ⟨⟨19,by decide⟩,?_⟩
                  simpa only [transform,Q19] using box141 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
            · have hC : (7/8:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
              by_cases hh : B ≤ (15/16:ℝ)
              · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨hB.1,hh⟩
                by_cases hh : C ≤ (15/16:ℝ)
                · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    by_cases hh : B ≤ (29/32:ℝ)
                    · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box146 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨by linarith,hB.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box147 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (29/32:ℝ)
                    · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box150 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨by linarith,hB.2⟩
                      refine ⟨⟨51,by decide⟩,?_⟩
                      simpa only [transform,Q51] using box152 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨11,by decide⟩,?_⟩
                    simpa only [transform,Q11] using box155 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (29/32:ℝ)
                    · have hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ) := ⟨hB.1,hh⟩
                      exfalso
                      linarith [hC.1,hB.2,hCB]
                    · have hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ) := ⟨by linarith,hB.2⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box158 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
              · have hB : (15/16:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                by_cases hh : C ≤ (15/16:ℝ)
                · have hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ) := ⟨hC.1,hh⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    refine ⟨⟨19,by decide⟩,?_⟩
                    simpa only [transform,Q19] using box161 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (31/32:ℝ)
                    · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box164 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box166 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                · have hC : (15/16:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                  by_cases hh : a ≤ (231/250:ℝ)
                  · have ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ) := ⟨ha.1,hh⟩
                    by_cases hh : B ≤ (31/32:ℝ)
                    · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                      refine ⟨⟨11,by decide⟩,?_⟩
                      simpa only [transform,Q11] using box169 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                      refine ⟨⟨19,by decide⟩,?_⟩
                      simpa only [transform,Q19] using box172 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                  · have ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ) := ⟨by linarith,ha.2⟩
                    by_cases hh : B ≤ (31/32:ℝ)
                    · have hB : (15/16:ℝ) ≤ B ∧ B ≤ (31/32:ℝ) := ⟨hB.1,hh⟩
                      by_cases hh : C ≤ (31/32:ℝ)
                      · have hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ) := ⟨hC.1,hh⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box175 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                      · have hC : (31/32:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box177 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                    · have hB : (31/32:ℝ) ≤ B ∧ B ≤ 1 := ⟨by linarith,hB.2⟩
                      by_cases hh : C ≤ (31/32:ℝ)
                      · have hC : (15/16:ℝ) ≤ C ∧ C ≤ (31/32:ℝ) := ⟨hC.1,hh⟩
                        refine ⟨⟨19,by decide⟩,?_⟩
                        simpa only [transform,Q19] using box180 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃
                      · have hC : (31/32:ℝ) ≤ C ∧ C ≤ 1 := ⟨by linarith,hC.2⟩
                        refine ⟨⟨11,by decide⟩,?_⟩
                        simpa only [transform,Q11] using box182 a b c d B C x y z hb hc hd hn ha hB hC hz hzy hyx ht₁ ht₂ ht₃

end QuaternionBalance
namespace QuaternionBalance

def NormalizedProperty : Prop :=
  ∀ a b c d B C x y z : ℝ,
    0 ≤ b → c=b*B → d=b*C → a^2+b^2+c^2+d^2=1 →
    ((23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ)) →
    (0 ≤ B ∧ B ≤ 1) → (0 ≤ C ∧ C ≤ 1) → C ≤ B →
    0 ≤ z → z ≤ y → y ≤ x →
    ∃ i : Fin 144, 11*(span (transform i a b c d x y z).1
      (transform i a b c d x y z).2.1 (transform i a b c d x y z).2.2)^2 ≤
      6*(x^2+y^2+z^2)

theorem span_scale (t x y z : ℝ) (ht : 0 ≤ t) :
    span (t*x) (t*y) (t*z)=t*span x y z := by
  simp only [span,abs_mul,abs_of_nonneg ht]
  simp only [← mul_max_of_nonneg,← mul_min_of_nonneg,mul_sub,ht]

theorem unscaled_balancing (hcover : NormalizedProperty)
    (L a b c d x y z : ℝ) (hL : 0<L)
    (hd : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b)
    (hn : a^2+b^2+c^2+d^2=L)
    (hal : (23/25:ℝ)*Real.sqrt L ≤ a) (hau : a ≤ (116/125:ℝ)*Real.sqrt L)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    ∃ i : Fin 144, 11*(span (transform i a b c d x y z).1
      (transform i a b c d x y z).2.1 (transform i a b c d x y z).2.2)^2 ≤
      6*L^2*(x^2+y^2+z^2) := by
  have hs : 0<Real.sqrt L := Real.sqrt_pos.2 hL
  have hs2 := Real.sq_sqrt hL.le
  have hc0 : 0 ≤ c := hd.trans hdc
  have hb0 : 0 ≤ b := hc0.trans hcb
  have hb : 0<b := by
    by_contra! hh
    have hb' : b=0 := by linarith
    have hc' : c=0 := by linarith
    have hd' : d=0 := by linarith
    have ha0 : 0 ≤ a := by linarith
    have halt : a<Real.sqrt L := by linarith
    rw [hb',hc',hd'] at hn
    nlinarith
  let r : ℝ := 1/Real.sqrt L
  have hr : 0<r := by dsimp [r]; positivity
  have hrs : r*Real.sqrt L=1 := by dsimp [r]; field_simp [ne_of_gt hs]
  have hr2 : r^2*L=1 := by rw [←hs2,←mul_pow,hrs]; norm_num
  have ha' : (23/25:ℝ) ≤ r*a ∧ r*a ≤ (116/125:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hal hr.le
    have h2 := mul_le_mul_of_nonneg_left hau hr.le
    constructor <;> nlinarith only [h1,h2,hrs]
  have hB : 0 ≤ c/b ∧ c/b ≤ 1 := ⟨div_nonneg hc0 hb.le,(div_le_one hb).mpr hcb⟩
  have hC : 0 ≤ d/b ∧ d/b ≤ 1 := ⟨div_nonneg hd hb.le,(div_le_one hb).mpr (hdc.trans hcb)⟩
  have hCB : d/b ≤ c/b := div_le_div_of_nonneg_right hdc hb.le
  have hc' : r*c=(r*b)*(c/b) := by field_simp [ne_of_gt hb]
  have hd' : r*d=(r*b)*(d/b) := by field_simp [ne_of_gt hb]
  have hn' : (r*a)^2+(r*b)^2+(r*c)^2+(r*d)^2=1 := by
    calc
      _=r^2*(a^2+b^2+c^2+d^2) := by ring
      _=1 := by rw [hn,hr2]
  obtain ⟨i,hi⟩ := hcover (r*a) (r*b) (r*c) (r*d) (c/b) (d/b) x y z
    (by positivity) hc' hd' hn' ha' hB hC hCB hz hzy hyx
  rw [transform_scale_quaternion] at hi
  simp only [span_scale _ _ _ _ (sq_nonneg r)] at hi
  refine ⟨i,?_⟩
  let S := span (transform i a b c d x y z).1
    (transform i a b c d x y z).2.1 (transform i a b c d x y z).2.2
  change 11*(r^2*S)^2 ≤ 6*(x^2+y^2+z^2) at hi
  change 11*S^2 ≤ 6*L^2*(x^2+y^2+z^2)
  calc
    11*S^2 = L^2*(11*(r^2*S)^2) := by
      calc
        _=11*(r^2*L)^2*S^2 := by rw [hr2]; ring
        _=_ := by ring
    _ ≤ L^2*(6*(x^2+y^2+z^2)) := mul_le_mul_of_nonneg_left hi (sq_nonneg L)
    _ = _ := by ring

end QuaternionBalance
namespace QuaternionBalance
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0aa0c96868aadd48d9767678dfade041c1d1df5c/reductions/oeis-a273110.R1.H2.R1.lean (via LTS Wiki)
open MeasureTheory

namespace ThreeSquares

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2 = m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2 = k) := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩



lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev



lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x^2+y^2+z^2 = m) := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x^2+y^2+z^2 = m) := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb

theorem primitive {n : ℕ} (h4 : ¬ 4 ∣ n) (h7 : n % 8 ≠ 7) :
    ∃ x y z : ℕ, n = x^2+y^2+z^2 := by
  obtain ⟨x,y,z,h⟩ := three_squares_of_squarefree three_squares_squarefree n (by omega)
  exact ⟨x,y,z,h.symm⟩

end ThreeSquares
end QuaternionBalance
namespace QuaternionBalance

theorem sorted_three_squares {m : ℕ} (hr : ∃ x y z : ℕ, m=x^2+y^2+z^2) :
    ∃ b c d : ℕ, d ≤ c ∧ c ≤ b ∧ m=b^2+c^2+d^2 := by
  obtain ⟨x,y,z,he⟩ := hr
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ⟨z,y,x,hxy,hyz,by nlinarith only [he]⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨y,z,x,hxz,hzy,by nlinarith only [he]⟩
      · exact ⟨y,x,z,hzx,hxy,by nlinarith only [he]⟩
  · rcases le_total x z with hxz | hzx
    · exact ⟨z,x,y,hyx,hxz,by nlinarith only [he]⟩
    · rcases le_total y z with hyz | hzy
      · exact ⟨x,z,y,hyz,hzx,by nlinarith only [he]⟩
      · exact ⟨x,y,z,hzy,hyx,he⟩

theorem exists_long_quaternion (L : ℕ) (hL : 62500 ≤ L) (hodd : Odd L) :
    ∃ a b c d : ℕ, d ≤ c ∧ c ≤ b ∧ a^2+b^2+c^2+d^2=L ∧
      (23/25:ℝ)*Real.sqrt L ≤ a ∧ (a:ℝ) ≤ (116/125:ℝ)*Real.sqrt L := by
  have hL0 : 0 ≤ (L:ℝ) := by positivity
  have hs := Real.sqrt_nonneg (L:ℝ)
  have hs2 := Real.sq_sqrt hL0
  have hs250 : (250:ℝ) ≤ Real.sqrt L := by
    have hL' : (62500:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  let δ : ℕ := if L%4=1 then 0 else 1
  have hδ : δ=0 ∨ δ=1 := by dsimp [δ]; split <;> simp
  have hδ1 : (δ:ℝ) ≤ 1 := by rcases hδ with h | h <;> simp [h]
  let u : ℝ := ((23/25:ℝ)*Real.sqrt L-δ)/2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  let a : ℕ := 2*Nat.ceil u+δ
  have hlo := Nat.le_ceil u
  have hhi := Nat.ceil_lt_add_one hu
  have hal : (23/25:ℝ)*Real.sqrt L ≤ a := by dsimp [a,u] at *; push_cast; linarith
  have hau : (a:ℝ) ≤ (116/125:ℝ)*Real.sqrt L := by dsimp [a,u] at *; push_cast; linarith
  have ha0 : 0 ≤ (a:ℝ) := by positivity
  have halt : (a:ℝ) < Real.sqrt L := by linarith
  have ha2 : a^2 < L := by
    have : (a:ℝ)^2 < (L:ℝ) := by nlinarith
    exact_mod_cast this
  have hLmod : L%4=1 ∨ L%4=3 := by have := Nat.odd_iff.mp hodd; omega
  have ha_mod : a%2=δ := by dsimp [a]; rcases hδ with h | h <;> omega
  have hrem : (L-a^2)%4=1 ∨ (L-a^2)%4=2 := by
    have ht : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
    have he := Nat.mod_add_div a 4
    rcases hLmod with hLmod | hLmod
    · have hδ0 : δ=0 := by simp [δ,hLmod]
      have hm : a^2%4=0 := by
        rcases ht with ht | ht | ht | ht <;> norm_num [Nat.pow_mod,ht] <;> omega
      omega
    · have hδ0 : δ=1 := by simp [δ,hLmod]
      have hm : a^2%4=1 := by
        rcases ht with ht | ht | ht | ht <;> norm_num [Nat.pow_mod,ht] <;> omega
      omega
  obtain ⟨b,c,d,hd,hc,he⟩ := sorted_three_squares
    (ThreeSquares.primitive (n:=L-a^2) (by omega) (by omega))
  refine ⟨a,b,c,d,hd,hc,?_,hal,hau⟩
  omega

end QuaternionBalance
namespace QuaternionBalance

theorem cast_int_span (x y z : ℤ) :
    ((ModThreeSpread.span x y z:ℤ):ℝ)=span (x:ℝ) (y:ℝ) (z:ℝ) := by
  simp [ModThreeSpread.span,span]

theorem large_odd_square_narrow (hcover : NormalizedProperty)
    (L m : ℕ) (hL : 62500 ≤ L) (hodd : Odd L)
    (hrep : ∃ x y z : ℕ, m=x^2+y^2+z^2) :
    ∃ u v w : ℕ, w ≤ v ∧ v ≤ u ∧ m*L^2=u^2+v^2+w^2 ∧
      148*(u-w)^2 ≤ 81*(m*L^2) := by
  obtain ⟨a,b,c,d,hdc,hcb,hqn,haL,haU⟩ := exists_long_quaternion L hL hodd
  obtain ⟨x,y,z,hzy,hyx,hm⟩ := sorted_three_squares hrep
  have hqnR : (a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2+(d:ℝ)^2=(L:ℝ) := by exact_mod_cast hqn
  obtain ⟨i,hbound⟩ := unscaled_balancing hcover L a b c d x y z
    (by exact_mod_cast (show 0<L by omega)) (by positivity)
    (by exact_mod_cast hdc) (by exact_mod_cast hcb) hqnR haL haU
    (by positivity) (by exact_mod_cast hzy) (by exact_mod_cast hyx)
  let q : ℤ×ℤ×ℤ := transform i (a:ℤ) (b:ℤ) (c:ℤ) (d:ℤ) (x:ℤ) (y:ℤ) (z:ℤ)
  have hqcast : transform i (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) (x:ℝ) (y:ℝ) (z:ℝ) =
      ((q.1:ℝ),(q.2.1:ℝ),(q.2.2:ℝ)) := by
    simpa only [Int.cast_natCast] using transform_cast i (a:ℤ) (b:ℤ) (c:ℤ) (d:ℤ) (x:ℤ) (y:ℤ) (z:ℤ)
  rw [hqcast] at hbound
  simp only at hbound
  rw [←cast_int_span] at hbound
  have hmR : (x:ℝ)^2+(y:ℝ)^2+(z:ℝ)^2=(m:ℝ) := by exact_mod_cast hm.symm
  rw [hmR] at hbound
  have hboundZ : (11:ℤ)*(ModThreeSpread.span q.1 q.2.1 q.2.2)^2 ≤ 6*(L:ℤ)^2*(m:ℤ) := by
    exact_mod_cast hbound
  have hqnZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=(L:ℤ) := by exact_mod_cast hqn
  have hmZ : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=(m:ℤ) := by exact_mod_cast hm.symm
  have hqnorm : q.1^2+q.2.1^2+q.2.2^2=(m:ℤ)*(L:ℤ)^2 := by
    dsimp [q]
    rw [transform_norm,hqnZ,hmZ]
    ring
  obtain ⟨u,v,w,hw,hwv,hvu,he,hs⟩ := ModThreeSpread.sorted_norm_span q.1 q.2.1 q.2.2
  rw [hqnorm] at he
  rw [←hs] at hboundZ
  lift w to ℕ using hw
  lift v to ℕ using (by omega : 0 ≤ v)
  lift u to ℕ using (by omega : 0 ≤ u)
  have hwv' : w ≤ v := by exact_mod_cast hwv
  have hvu' : v ≤ u := by exact_mod_cast hvu
  rw [←Int.natCast_sub (hwv'.trans hvu')] at hboundZ
  have hb : 11*(u-w)^2 ≤ 6*L^2*m := by exact_mod_cast hboundZ
  refine ⟨u,v,w,hwv',hvu',by exact_mod_cast he.symm,?_⟩
  nlinarith only [hb]

end QuaternionBalance
namespace QuaternionBalance

def smallCores : List ℕ := [1,5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258]

theorem exceptional_core_prime_lift (m : ℕ) (hm : m ∈ smallCores)
    (p : ℕ) (hp : p.Prime) (h2 : p≠2) (hg : 1258 < m*p^2) :
    ∃ x y z : ℕ, z  ≤  y ∧ y  ≤  x ∧ m*p^2=x^2+y^2+z^2 ∧
      148*(x-z)^2  ≤  81*(m*p^2) := by
  by_cases hsmall : p<62500
  · have hmA : m ∈ SmallMultiplier.cores := by simpa [smallCores,SmallMultiplier.cores] using hm
    obtain ⟨j,hj,hje⟩ := Array.mem_iff_getElem.mp hmA
    have hj18 : j<18 := by simpa [SmallMultiplier.cores] using hj
    have hget : SmallMultiplier.cores[j]! = m := by rw [getElem!_pos SmallMultiplier.cores j hj,hje]
    have hg' : 1258<SmallMultiplier.cores[j]!*p^2 := by rw [hget]; exact hg
    obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := SmallMultiplier.narrow_small_prime ⟨j,hj18⟩ hp h2 hsmall hg'
    change x^2+y^2+z^2=SmallMultiplier.cores[j]!*p^2 at he
    change 148*(x-z)^2  ≤  81*(SmallMultiplier.cores[j]!*p^2) at hw
    rw [hget] at he hw
    exact ⟨x,y,z,hzy,hyx,he.symm,hw⟩
  · have h4 : ¬4 ∣ m := by simp [smallCores] at hm; omega
    have h8 : m%8≠7 := by simp [smallCores] at hm; omega
    have hr := ThreeSquares.primitive h4 h8
    exact large_odd_square_narrow normalized_balancing p m (by omega) (hp.odd_of_ne_two h2) hr

end QuaternionBalance
namespace ModThreeSpread

theorem balanced_squarefree_mod_three {n : ℕ} (hn : 5<n) (hsf : Squarefree n)
    (hmod : n%3=2) (hrep : ∃ x y z : ℕ, x^2+y^2+z^2=n) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ x^2+y^2+z^2=n ∧ 2*(x-z)^2 ≤ n := by
  apply balanced_nat hmod hrep
  intro y he
  have hy : IsUnit y := hsf y ⟨5,by rw [he]; ring⟩
  have hy1 : y=1 := Nat.isUnit_iff.mp hy
  rw [hy1] at he
  norm_num at he
  omega

end ModThreeSpread
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.lean (via LTS Wiki)
/-!
Reduction for the record locations of the minimum spread of three squares.
The finite hypothesis certifies every input through 445. The tail hypothesis
states that the records above 445 are precisely the scaled earlier records.
-/

namespace OMA.R_oeis_a395008_R1

open OMA.S_oeis_a395008 Finset

def H1 : Prop :=
  ∀ k ≤ 445, k ∈ recordsThrough k ↔
    k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ)

def H2 : Prop :=
  ∀ k, 445 < k → (k ∈ recordsThrough k ↔
    ∃ m, 112 ≤ m ∧ m ∈ recordsThrough m ∧ k = 4 * m)

section

private theorem count_congr_below {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    {n : ℕ} (h : ∀ k < n, p k ↔ q k) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (h k)

private theorem first_entry (h : H1) {i k : ℕ} (hk : k ≤ 445)
    (hmem : k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ))
    (hc : Nat.count (fun j =>
      j ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ)) k = i) :
    a (i + 1) = k := by
  have heq := count_congr_below (n := k) (fun j hj => h j (by omega))
  simpa [a, heq, hc] using
    Nat.nth_count (p := fun j => j ∈ recordsThrough j) ((h k hk).mpr hmem)

private theorem count_scaled {p : ℕ → Prop} [DecidablePred p]
    (h : ∀ k, 445 < k → (p k ↔ ∃ j, 112 ≤ j ∧ p j ∧ k = 4 * j))
    (m : ℕ) (hm : 112 ≤ m) :
    Nat.count p (4 * m) + Nat.count p 112 = Nat.count p m + Nat.count p 446 := by
  let mid := (range m).filter fun j => 112 ≤ j ∧ p j
  let f := fun j : ℕ => 4 * j
  have split_scaled : (range (4 * m)).filter p = (range 446).filter p ∪ mid.image f := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mem_image, mid, f, and_assoc]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases small : k < 446
      · exact Or.inl ⟨small, hp⟩
      · obtain ⟨j, hj, hjp, rfl⟩ := (h k (by omega)).mp hp
        exact Or.inr ⟨j, by omega, hj, hjp, rfl⟩
    · rintro (⟨hlt, hp⟩ | ⟨j, hjlt, hj, hjp, rfl⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, (h (4 * j) (by omega)).mpr ⟨j, hj, hjp, rfl⟩⟩
  have split_unscaled : (range m).filter p = (range 112).filter p ∪ mid := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mid, and_assoc]
    by_cases hk : p k <;> simp [hk] <;> omega
  have hd1 : Disjoint ((range 446).filter p) (mid.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range] at hk₁
    simp only [mem_image, mem_filter, mem_range, mid, f] at hk₂
    obtain ⟨j, ⟨_, hj, _⟩, rfl⟩ := hk₂
    omega
  have hd2 : Disjoint ((range 112).filter p) mid := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range, mid] at hk₁ hk₂
    omega
  have scaledCount : Nat.count p (4 * m) = Nat.count p 446 + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_scaled,
      card_union_of_disjoint hd1]
    rw [card_image_of_injective mid (show Function.Injective f from fun x y hxy => by
      dsimp [f] at hxy
      omega)]
  have baseCount : Nat.count p m = Nat.count p 112 + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_unscaled,
      card_union_of_disjoint hd2]
  omega

theorem main : H1 → H2 →
    ((List.range 12).map (fun i => a (i + 1)) = [1,4,10,16,37,58,64,130,148,232,256,445] ∧
      ∀ n : ℕ, 13 ≤ n → a n=4*a (n-5)) := by
  intro h₁ h₂
  have hinit : (List.range 12).map (fun i => a (i + 1)) =
      [1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] := by
    change [a (0 + 1), a (1 + 1), a (2 + 1), a (3 + 1), a (4 + 1), a (5 + 1),
      a (6 + 1), a (7 + 1), a (8 + 1), a (9 + 1), a (10 + 1), a (11 + 1)] = _
    simp only [List.cons.injEq, and_true]
    repeat' apply And.intro
    all_goals apply first_entry h₁ <;> decide +kernel
  refine ⟨hinit, ?_⟩
  let p : ℕ → Prop := fun k => k ∈ recordsThrough k
  letI : DecidablePred p := fun k => inferInstanceAs (Decidable (k ∈ recordsThrough k))
  have h112 : Nat.count p 112 = 7 := by
    rw [count_congr_below (q := fun k =>
      k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ))
      (fun k hk => h₁ k (by omega))]
    decide +kernel
  have h446 : Nat.count p 446 = 12 := by
    rw [count_congr_below (q := fun k =>
      k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ))
      (fun k hk => h₁ k (by omega))]
    decide +kernel
  have hinf : (Set.ofPred p).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    induction k with
    | zero =>
      exact ⟨445, (h₁ 445 (by decide)).mpr (by decide +kernel), by decide⟩
    | succ k ih =>
      obtain ⟨m, hm, hkm⟩ := ih
      by_cases hlarge : 112 ≤ m
      · exact ⟨4 * m, (h₂ _ (by omega)).mpr ⟨m, hlarge, hm, rfl⟩, by omega⟩
      · exact ⟨445, (h₁ 445 (by decide)).mpr (by decide +kernel), by omega⟩
  intro n hn
  let m := Nat.nth p (n - 6)
  have hm : p m := Nat.nth_mem_of_infinite hinf _
  have hcm : Nat.count p m = n - 6 := Nat.count_nth_of_infinite hinf _
  have hmlarge : 112 ≤ m := by
    by_contra! hsmall
    have hstrict := Nat.count_strict_mono hm hsmall
    rw [hcm, h112] at hstrict
    omega
  have hm4 : p (4 * m) := (h₂ _ (by omega)).mpr ⟨m, hmlarge, hm, rfl⟩
  have hcount := count_scaled (p := p) h₂ m hmlarge
  rw [hcm, h112, h446] at hcount
  have hindex : Nat.count p (4 * m) = n - 1 := by omega
  have hi := Nat.nth_count hm4
  rw [hindex] at hi
  change Nat.nth p (n - 1) = 4 * Nat.nth p (n - 5 - 1)
  rw [show n - 5 - 1 = n - 6 by omega]
  exact hi

end

end OMA.R_oeis_a395008_R1

namespace ThreeSquareSpread
open OMA.S_oeis_a395008
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.H2.R1.lean (via LTS Wiki)
theorem bound_from_nonmultiples
    (hfree : ∀ n, 445 < n → ¬ 4 ∣ n → ¬ Record n) :
    OMA.R_oeis_a395008_R1.H2 := by
  intro k hk
  constructor
  · intro hr
    have hd : 4 ∣ k := by
      by_contra hn
      exact hfree k hk hn hr
    obtain ⟨m,rfl⟩ := hd
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < 4*m)).mp hr
    rw [width_four] at hp hl
    refine ⟨m,by omega,(record_iff (by omega)).mpr ⟨by omega,?_⟩,rfl⟩
    intro i hi hm
    have h := hl (4*i) (by omega) (by omega)
    rw [width_four] at h
    omega
  · rintro ⟨m,hm,hr,rfl⟩
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < m)).mp hr
    have h8 := hl 64 (by omega) (by omega)
    rw [show width 64=8 by simpa using width_power_four 3] at h8
    have h17 : ∀ i, 0 < i → i ≤ 445 → width i < 18 :=
      ((peak_lt 445 18).mp (by rw [F_445]; decide)).2
    apply (record_iff (by omega)).mpr
    rw [width_four]
    refine ⟨by omega,?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hi4
      by_cases hsmall : i ≤ 445
      · have h := h17 i hi hsmall
        omega
      by_cases hdiv : 4 ∣ i
      · obtain ⟨j,rfl⟩ := hdiv
        rw [width_four]
        have h := hl j (by omega) (by omega)
        omega
      · by_contra! hbig
        apply hfree i (by omega) hdiv
        apply (record_iff hi).mpr
        refine ⟨by omega,fun j hj hjr => ?_⟩
        have h := ih j hjr hj (by omega)
        omega


end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

def RemainingSquarefreeBound : Prop :=
  ∀ n : ℕ, 65535<n → Squarefree n → n%8≠7 → n%3≠2 →
    ∃ x y z : ℕ, z  ≤  y ∧ y  ≤  x ∧ n=x^2+y^2+z^2 ∧ 148*(x-z)^2  ≤  81*n

theorem scaling_from_remaining_squarefree (hremain : RemainingSquarefreeBound) :
    OMA.R_oeis_a395008_R1.H2 := by
  have toNarrow {n : ℕ}
      (h : ∃ x y z : ℕ, z  ≤  y ∧ y  ≤  x ∧ n=x^2+y^2+z^2 ∧ 148*(x-z)^2  ≤  81*n) : Narrow n := by
    obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := h
    exact ⟨x,y,z,⟨hzy,hyx,he⟩,hw⟩
  have hsf (n : ℕ) (hn : 1258<n) (hs : Squarefree n) (h8 : n%8≠7) : Narrow n := by
    have h4 : ¬4 ∣ n := by
      intro hd
      have hu := hs 2 hd
      norm_num at hu
    by_cases hsmall : n ≤ 65535
    · obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := FiniteSpread.narrow_to_65535 hn hsmall
        (by simpa only [Nat.dvd_iff_mod_eq_zero] using h4) h8
      exact ⟨x,y,z,⟨hzy,hyx,he.symm⟩,hw⟩
    by_cases h3 : n%3=2
    · obtain ⟨u,v,w,he⟩ := QuaternionBalance.ThreeSquares.primitive h4 h8
      obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := ModThreeSpread.balanced_squarefree_mod_three
        (by omega : 5<n) hs h3 ⟨u,v,w,he.symm⟩
      exact ⟨x,y,z,⟨hzy,hyx,he.symm⟩,by omega⟩
    · exact toNarrow (hremain n (by omega) hs h8 h3)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.H2.R1.lean (via LTS Wiki)
  have classif (n : ℕ) (hn : 0<n) (h4 : ¬4 ∣ n) (h8 : n%8≠7) :
      n ∈ exceptions ∨ Narrow n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ 1258
      · by_cases h : n ∈ exceptions
        · exact Or.inl h
        · exact Or.inr (small_narrow hn small h4 h8 h)
      apply Or.inr
      by_cases sf : Squarefree n
      · exact hsf n (by omega) sf h8
      rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p,hp,m,he⟩ := sf
      have hn' : n=m*p^2 := by simpa [pow_two,mul_comm] using he
      have mp : 0 < m := by
        by_contra! hm
        simp [show m=0 by omega] at hn'
        omega
      have h2 : p≠2 := by
        rintro rfl
        rw [hn'] at h4
        exact h4 (dvd_mul_left 4 m)
      have hm4 : ¬4 ∣ m := fun hd => h4 (hn' ▸ dvd_mul_of_dvd_left hd _)
      have hmod := (odd_prime_square_mod_eight hp h2).mul_left m
      have hm8 : m%8≠7 := by
        rw [hn'] at h8
        rw [mul_one] at hmod
        have heq : (m*p^2)%8=m%8 := hmod
        omega
      have hm_lt : m<n := by
        rw [hn']
        exact lt_mul_of_one_lt_right mp (one_lt_pow₀ hp.one_lt (by decide))
      rcases ih m hm_lt mp hm4 hm8 with hexc | hnarrow
      · have hexc' : m ∈ QuaternionBalance.smallCores := by
          simpa only [exceptions,QuaternionBalance.smallCores] using hexc
        exact hn' ▸ toNarrow (QuaternionBalance.exceptional_core_prime_lift m hexc' p hp h2 (by omega))
      · exact hn' ▸ narrow_mul_square hnarrow p
  apply bound_from_nonmultiples
  intro n hg h4 hr
  have h8 := record_mod_eight (by omega) hr
  rcases classif n (by omega) h4 h8 with h | h
  · exact exception_not_record hg h hr
  · exact not_record_of_narrow hg h hr

theorem main_from_remaining_squarefree (hremain : RemainingSquarefreeBound) :
    (List.range 12).map (fun i => a (i+1)) = [1,4,10,16,37,58,64,130,148,232,256,445] ∧
      ∀ n : ℕ, 13  ≤  n → a n=4*a (n-5) := by
  apply OMA.R_oeis_a395008_R1.main
  · exact initial_record_set
  · exact scaling_from_remaining_squarefree hremain

end ThreeSquareSpread
namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem five_odd_prime_narrow {p : ℕ} (hp : p.Prime) (h2 : p≠2) : Narrow (5*p^2) := by
  by_cases hs : 5*p^2 ≤ 1258
  · have hpu : p ≤ 15 := by nlinarith
    interval_cases p <;> norm_num at hp <;> try omega
    all_goals exact small_narrow (by decide) (by decide) (by decide) (by decide) (by decide)
  · obtain ⟨x,y,z,hzy,hyx,he,hw⟩ := QuaternionBalance.exceptional_core_prime_lift 5
      (by simp [QuaternionBalance.smallCores]) p hp h2 (by omega)
    exact ⟨x,y,z,⟨hzy,hyx,he⟩,hw⟩

theorem five_odd_square_narrow {y : ℕ} (hy : 1 < y) (hodd : ¬2 ∣ y) : Narrow (5*y^2) := by
  obtain ⟨p,hp,hpy⟩ := Nat.exists_prime_and_dvd (by omega : y≠1)
  have h2 : p≠2 := by rintro rfl; exact hodd hpy
  obtain ⟨q,rfl⟩ := hpy
  convert narrow_mul_square (five_odd_prime_narrow hp h2) q using 1 <;> ring

theorem not_record_mod_three_two {n : ℕ} (hg : 445 < n) (hn : n%3=2)
    (h4 : ¬4 ∣ n) : n ∉ recordsThrough n := by
  by_cases hex : ∀ y : ℕ, n≠5*y^2
  · exact not_record_mod_three (by omega) hn hex
  push Not at hex
  obtain ⟨y,he⟩ := hex
  have hy : 1 < y := by nlinarith
  have hodd : ¬2 ∣ y := by
    rintro ⟨q,rfl⟩
    apply h4
    refine ⟨5*q^2,?_⟩
    rw [he]
    ring
  apply not_record_of_narrow hg
  rw [he]
  exact five_odd_square_narrow hy hodd



theorem no_record_mod_three_two (n : ℕ) (hn : n%3=2) : n ∉ recordsThrough n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 445
    · intro hr
      have hm := (initial_record_set n hsmall).mp hr
      simp at hm
      omega
    by_cases h4 : 4 ∣ n
    · obtain ⟨m,rfl⟩ := h4
      intro hr
      have hm : 0 < m := by omega
      have hmod : m%3=2 := by omega
      exact ih m (by omega) hmod (record_four_imp_record m hm hr)
    · exact not_record_mod_three_two (by omega) hn h4

end ThreeSquareSpread
namespace DenominatorObstruction

theorem integral_column {D t : ℤ} {a b u : Fin 3 → ℤ}
    (h : ∀ i, D*u i=a i*(1+D*t)+D*b i) :
    ∃ c : Fin 3 → ℤ, ∀ i, a i=D*c i := by
  refine ⟨fun i => u i-a i*t-b i, fun i => ?_⟩
  have := h i
  nlinarith only [this]

theorem integral_unit_vector {a b c : ℤ} (h : a^2+b^2+c^2=1) :
    (a=1 ∧ b=0 ∧ c=0) ∨ (a = -1 ∧ b=0 ∧ c=0) ∨
    (a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b = -1 ∧ c=0) ∨
    (a=0 ∧ b=0 ∧ c=1) ∨ (a=0 ∧ b=0 ∧ c = -1) := by
  have ha : -1  ≤  a ∧ a  ≤  1 := by constructor  <;> nlinarith [sq_nonneg b,sq_nonneg c]
  have hb : -1  ≤  b ∧ b  ≤  1 := by constructor  <;> nlinarith [sq_nonneg a,sq_nonneg c]
  have hc : -1  ≤  c ∧ c  ≤  1 := by constructor  <;> nlinarith [sq_nonneg a,sq_nonneg b]
  rcases ha with ⟨haL,haU⟩
  rcases hb with ⟨hbL,hbU⟩
  rcases hc with ⟨hcL,hcU⟩
  interval_cases a  <;> interval_cases b  <;> interval_cases c  <;> norm_num at *

theorem small_coordinates {D v w : ℤ} (hD : 0  ≤  D) (h : v^2+w^2=D^2) :
    |v|  ≤  D ∧ |w|  ≤  D := by
  constructor
  · rw [abs_le]
    constructor  <;> nlinarith [sq_nonneg w]
  · rw [abs_le]
    constructor  <;> nlinarith [sq_nonneg v]

def span (x y z : ℤ) : ℤ := max |x| (max |y| |z|)-min |x| (min |y| |z|)

theorem span_lower {x D u v w : ℤ} (hD : 0  ≤  D) (hx : 0  ≤  x)
    (hn : u^2+v^2+w^2=x^2+D^2) (hu : |u|=x) : x-D  ≤  span u v w := by
  have hu2 : u^2=x^2 := by rw [←hu,sq_abs]
  have hv := (small_coordinates hD (by nlinarith only [hn,hu2] : v^2+w^2=D^2)).1
  have hlo : min |u| (min |v| |w|)  ≤  |v| := (min_le_right _ _).trans (min_le_left _ _)
  have hhi : |u|  ≤  max |u| (max |v| |w|) := le_max_left _ _
  dsimp [span]
  omega



theorem forced_coordinate {x : ℤ} (hx : 0  ≤  x) {a b u : Fin 3 → ℤ}
    (ha : a 0^2+a 1^2+a 2^2=1) (hab : a 0*b 0+a 1*b 1+a 2*b 2=0)
    (hu : ∀ i, u i=a i*x+b i) : |u 0|=x ∨ |u 1|=x ∨ |u 2|=x := by
  rcases integral_unit_vector ha with h|h|h|h|h|h
  all_goals obtain ⟨h0,h1,h2⟩ := h
  all_goals simp only [h0,h1,h2,mul_zero,zero_mul,one_mul,neg_mul,zero_add,add_zero] at hab
  · left; rw [hu,h0,one_mul,hab,add_zero,abs_of_nonneg hx]
  · left; have hb : b 0=0 := by omega
    rw [hu,h0,neg_one_mul,hb,add_zero,abs_neg,abs_of_nonneg hx]
  · right; left; rw [hu,h1,one_mul,hab,add_zero,abs_of_nonneg hx]
  · right; left; have hb : b 1=0 := by omega
    rw [hu,h1,neg_one_mul,hb,add_zero,abs_neg,abs_of_nonneg hx]
  · right; right; rw [hu,h2,one_mul,hab,add_zero,abs_of_nonneg hx]
  · right; right; have hb : b 2=0 := by omega
    rw [hu,h2,neg_one_mul,hb,add_zero,abs_neg,abs_of_nonneg hx]

theorem span_symmetric_one (u v w : ℤ) : span v u w=span u v w := by
  simp [span,max_left_comm,min_left_comm]
theorem span_symmetric_two (u v w : ℤ) : span w v u=span u v w := by
  simp [span,max_comm,max_left_comm,min_comm,min_left_comm]

theorem denominator_lower_bound {D t : ℤ} (hD : 0 < D) (ht : 0 ≤ t)
    {a b u : Fin 3 → ℤ}
    (ha : a 0^2+a 1^2+a 2^2=D^2)
    (hb : b 0^2+b 1^2+b 2^2=D^2)
    (hab : a 0*b 0+a 1*b 1+a 2*b 2=0)
    (hu : ∀ i, D*u i=a i*(1+D*t)+D*b i) :
    1+D*t-D  ≤  span (u 0) (u 1) (u 2) := by
  obtain ⟨c,hc⟩ := integral_column hu
  have hcN : c 0^2+c 1^2+c 2^2=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hD.ne')
    rw [hc 0,hc 1,hc 2] at ha
    nlinarith only [ha]
  have hcB : c 0*b 0+c 1*b 1+c 2*b 2=0 := by
    apply mul_left_cancel₀ hD.ne'
    rw [hc 0,hc 1,hc 2] at hab
    nlinarith only [hab]
  have hu' (i : Fin 3) : u i=c i*(1+D*t)+b i := by
    apply mul_left_cancel₀ hD.ne'
    have hh := hu i
    rw [hc i] at hh
    nlinarith only [hh]
  have hn : (u 0)^2+(u 1)^2+(u 2)^2=(1+D*t)^2+D^2 := by
    rw [hu' 0,hu' 1,hu' 2]
    calc
      _ = (1+D*t)^2*(c 0^2+c 1^2+c 2^2)+2*(1+D*t)*(c 0*b 0+c 1*b 1+c 2*b 2)+(b 0^2+b 1^2+b 2^2) := by ring
      _ = _ := by rw [hcN,hcB,hb]; ring
  have hx : 0 ≤ 1+D*t := by positivity
  rcases forced_coordinate hx hcN hcB hu' with hh|hh|hh
  · exact span_lower hD.le hx hn hh
  · have he : (u 1)^2+(u 0)^2+(u 2)^2=(1+D*t)^2+D^2 := by nlinarith only [hn]
    simpa only [span_symmetric_one] using span_lower hD.le hx he hh
  · have he : (u 2)^2+(u 1)^2+(u 0)^2=(1+D*t)^2+D^2 := by nlinarith only [hn]
    simpa only [span_symmetric_two] using span_lower hD.le hx he hh



theorem denominator_not_narrow {D t : ℤ} (hD : 0 < D) (ht : 5 ≤ t)
    {a b u : Fin 3 → ℤ}
    (ha : a 0^2+a 1^2+a 2^2=D^2)
    (hb : b 0^2+b 1^2+b 2^2=D^2)
    (hab : a 0*b 0+a 1*b 1+a 2*b 2=0)
    (hu : ∀ i, D*u i=a i*(1+D*t)+D*b i) :
    81*((1+D*t)^2+D^2)  <  148*(span (u 0) (u 1) (u 2))^2 := by
  have hl := denominator_lower_bound hD (by omega : 0 ≤ t) ha hb hab hu
  let X := 1+D*t
  have hx : 5*D ≤ X := by dsimp [X]; nlinarith [mul_nonneg hD.le (show 0 ≤ t-5 by omega)]
  have hl' : X-D  ≤  span (u 0) (u 1) (u 2) := hl
  have hp := mul_nonneg (show 0 ≤ X-5*D by omega) (show 0 ≤ 67*X+39*D by omega)
  have hq := mul_nonneg (show 0 ≤ span (u 0) (u 1) (u 2)-(X-D) by omega)
    (show 0 ≤ span (u 0) (u 1) (u 2)+(X-D) by omega)
  change 81*(X^2+D^2)  <  148*(span (u 0) (u 1) (u 2))^2
  nlinarith [sq_pos_of_pos hD]

end DenominatorObstruction

namespace ModThreeSpread

theorem no_three_reflection_mod_one {x y z : ℤ}
    (hn : (x^2+y^2+z^2)%3=1) : ¬3 ∣ x+y+z := by
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  have hz : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  have hm := (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add
    ((Int.mod_modEq z 3).pow 2)
  have hm' : ((x%3)^2+(y%3)^2+(z%3)^2)%3=1 := (show _ = _ from hm).trans hn
  intro hd
  have hs : (x+y+z)%3=0 := Int.emod_eq_zero_of_dvd hd
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> rcases hz with hz|hz|hz <;>
    norm_num [hx,hy,hz] at hm' <;> omega

end ModThreeSpread
#print axioms ThreeSquareSpread.initial_terms
#print axioms ThreeSquareSpread.power_four_record
#print axioms ThreeSquareSpread.infinitely_many_records
#print axioms ThreeSquareSpread.record_does_not_always_scale
#print axioms ThreeSquareSpread.record_four_imp_record
#print axioms ThreeSquareSpread.sequence_upper_bound
#print axioms ThreeSquareSpread.sequence_strictMono
#print axioms ModThreeSpread.balanced_of_mod_three
#print axioms ModThreeSpread.balanced_squarefree_mod_three
#print axioms ThreeSquareSpread.not_record_mod_three
#print axioms ThreeSquareSpread.not_record_nine
#print axioms ThreeSquareSpread.not_record_twentyfive
#print axioms ThreeSquareSpread.not_record_fortynine
#print axioms FiniteSpread.narrow_to_65535
#print axioms ThreeSquareSpread.record_set_to_65535
#print axioms ThreeSquareSpread.recurrence_through31
#print axioms ThreeSquareSpread.eventual_period_from_finite_cores
#print axioms QuaternionBalance.normalized_balancing
#print axioms QuaternionBalance.exists_long_quaternion
#print axioms QuaternionBalance.large_odd_square_narrow
#print axioms SmallMultiplier.narrow_small_prime
#print axioms QuaternionBalance.exceptional_core_prime_lift
#print axioms ThreeSquareSpread.scaling_from_remaining_squarefree
#print axioms ThreeSquareSpread.main_from_remaining_squarefree
#print axioms ThreeSquareSpread.five_odd_prime_narrow
#print axioms ThreeSquareSpread.five_odd_square_narrow
#print axioms ThreeSquareSpread.not_record_mod_three_two
#print axioms ThreeSquareSpread.no_record_mod_three_two
#print axioms DenominatorObstruction.denominator_not_narrow
#print axioms ModThreeSpread.no_three_reflection_mod_one
