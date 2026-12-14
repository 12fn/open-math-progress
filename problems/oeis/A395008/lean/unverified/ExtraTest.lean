import SmallCoreLifting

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
#print axioms ThreeSquareSpread.no_record_mod_three_two
