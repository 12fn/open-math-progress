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
