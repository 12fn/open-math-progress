import Scan

namespace B8
set_option maxHeartbeats 3000000

theorem checkAll {R : Rows} {G : Calendar} (v : valid R G)
    (money : total R price + sep G pairs ≤ 15) (book : Rows → Cut)
    (xs : List Nat) (a b c d e f g h : T)
    (h0 : trace a xs R.r0)
    (h1 : trace b xs R.r1)
    (h2 : trace c xs R.r2)
    (h3 : trace d xs R.r3)
    (h4 : trace e xs R.r4)
    (h5 : trace f xs R.r5)
    (h6 : trace g xs R.r6)
    (h7 : trace h xs R.r7)
    (bal : ∀ x ∈ xs, total R (fun m => bit m x) = 4)
    (k0 : scan book xs.length a b c d e f g h
      (low a + low b + low c + low d + low e + low f + low g + low h) = true) : False := by
  unfold total at money
  induction xs generalizing a b c d e f g h with
  | nil =>
    simp only [trace] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [List.length_nil,scan, h0.2,h1.2,h2.2,h3.2,h4.2,h5.2,h6.2,h7.2] at k0
    exact noGames v _ _ k0 (by omega)
  | cons x xs ih =>
    have eq := bal x (by simp)
    simp only [total,bit] at eq
    have next := fun y hy => bal y (List.mem_cons_of_mem x hy)
    simp only [trace] at h0 h1 h2 h3 h4 h5 h6 h7
    have bound0 := trace_le h0.2
    have size0 : bit R.r0 x ≤ 1 := by unfold bit; cases home R.r0 x <;> decide
    have bound1 := trace_le h1.2
    have size1 : bit R.r1 x ≤ 1 := by unfold bit; cases home R.r1 x <;> decide
    have bound2 := trace_le h2.2
    have size2 : bit R.r2 x ≤ 1 := by unfold bit; cases home R.r2 x <;> decide
    have bound3 := trace_le h3.2
    have size3 : bit R.r3 x ≤ 1 := by unfold bit; cases home R.r3 x <;> decide
    have bound4 := trace_le h4.2
    have size4 : bit R.r4 x ≤ 1 := by unfold bit; cases home R.r4 x <;> decide
    have bound5 := trace_le h5.2
    have size5 : bit R.r5 x ≤ 1 := by unfold bit; cases home R.r5 x <;> decide
    have bound6 := trace_le h6.2
    have size6 : bit R.r6 x ≤ 1 := by unfold bit; cases home R.r6 x <;> decide
    have bound7 := trace_le h7.2
    have size7 : bit R.r7 x ≤ 1 := by unfold bit; cases home R.r7 x <;> decide
    unfold bit at size0 size1 size2 size3 size4 size5 size6 size7
    rw [List.length_cons,scan] at k0
    have k1 := pass k0 (home R.r0 x)
      (low (child a (home R.r0 x)) + low b + low c + low d + low e + low f + low g + low h)
      ((home R.r1 x).toNat + (home R.r2 x).toNat + (home R.r3 x).toNat + (home R.r4 x).toNat + (home R.r5 x).toNat + (home R.r6 x).toNat + (home R.r7 x).toNat) (by omega) (by omega) (by omega) (by omega)
    have k2 := pass k1 (home R.r1 x)
      (low (child a (home R.r0 x)) + low (child b (home R.r1 x)) + low c + low d + low e + low f + low g + low h)
      ((home R.r2 x).toNat + (home R.r3 x).toNat + (home R.r4 x).toNat + (home R.r5 x).toNat + (home R.r6 x).toNat + (home R.r7 x).toNat) (by omega) (by omega) (by omega) (by omega)
    have k3 := pass k2 (home R.r2 x)
      (low (child a (home R.r0 x)) + low (child b (home R.r1 x)) + low (child c (home R.r2 x)) + low d + low e + low f + low g + low h)
      ((home R.r3 x).toNat + (home R.r4 x).toNat + (home R.r5 x).toNat + (home R.r6 x).toNat + (home R.r7 x).toNat) (by omega) (by omega) (by omega) (by omega)
    have k4 := pass k3 (home R.r3 x)
      (low (child a (home R.r0 x)) + low (child b (home R.r1 x)) + low (child c (home R.r2 x)) + low (child d (home R.r3 x)) + low e + low f + low g + low h)
      ((home R.r4 x).toNat + (home R.r5 x).toNat + (home R.r6 x).toNat + (home R.r7 x).toNat) (by omega) (by omega) (by omega) (by omega)
    have k5 := pass k4 (home R.r4 x)
      (low (child a (home R.r0 x)) + low (child b (home R.r1 x)) + low (child c (home R.r2 x)) + low (child d (home R.r3 x)) + low (child e (home R.r4 x)) + low f + low g + low h)
      ((home R.r5 x).toNat + (home R.r6 x).toNat + (home R.r7 x).toNat) (by omega) (by omega) (by omega) (by omega)
    have k6 := pass k5 (home R.r5 x)
      (low (child a (home R.r0 x)) + low (child b (home R.r1 x)) + low (child c (home R.r2 x)) + low (child d (home R.r3 x)) + low (child e (home R.r4 x)) + low (child f (home R.r5 x)) + low g + low h)
      ((home R.r6 x).toNat + (home R.r7 x).toNat) (by omega) (by omega) (by omega) (by omega)
    have k7 := pass k6 (home R.r6 x)
      (low (child a (home R.r0 x)) + low (child b (home R.r1 x)) + low (child c (home R.r2 x)) + low (child d (home R.r3 x)) + low (child e (home R.r4 x)) + low (child f (home R.r5 x)) + low (child g (home R.r6 x)) + low h)
      ((home R.r7 x).toNat) (by omega) (by omega) (by omega) (by omega)
    have k8 := pass k7 (home R.r7 x)
      (low (child a (home R.r0 x)) + low (child b (home R.r1 x)) + low (child c (home R.r2 x)) + low (child d (home R.r3 x)) + low (child e (home R.r4 x)) + low (child f (home R.r5 x)) + low (child g (home R.r6 x)) + low (child h (home R.r7 x)))
      (0) (by omega) (by omega) (by omega) (by omega)
    exact ih _ _ _ _ _ _ _ _ h0.2 h1.2 h2.2 h3.2 h4.2 h5.2 h6.2 h7.2 next k8

def launch (i j k l : Bool) (book : Rows → Cut) :=
  let a := build 128 2080 256 i order 0
  let b := build 8224 64 0 false order 0
  let c := build 0 160 1 j order 0
  let d := build 616 1044 0 false order 0
  let e := build 8232 2688 0 false order 0
  let f := build 32 4114 8 k order 0
  let g := build 4112 1064 64 l order 0
  let h := build 16 2082 0 false order 0
  scan book order.length a b c d e f g h
    (low a + low b + low c + low d + low e + low f + low g + low h)

theorem away5 {m h a : Nat} (ok : rowOK m h a) (ban : (a &&& 32 == 0) = false) :
    bit m 32 = 0 := by
  have b := List.all_eq_true.mp ok.2.2 32 (by decide)
  unfold bit
  cases x : home m 32 <;> simp [allowed,x,ban] at b ⊢

theorem force5 {m h a : Nat} (ok : rowOK m h a) (one : bit m 32 = 1)
    (test : (order.all fun x => x == 32 || (h &&& x == (h+32) &&& x)) = true) :
    rowOK m (h+32) a := by
  refine ⟨ok.1,ok.2.1,List.all_eq_true.mpr ?_⟩
  intro x hx
  have b := List.all_eq_true.mp ok.2.2 x hx
  have c := List.all_eq_true.mp test x hx
  rw [Bool.or_eq_true] at c
  rcases c with e|e
  · have eq : x = 32 := eq_of_beq e
    subst x
    unfold bit at one
    cases z : home m 32 <;> simp [z,allowed] at one b ⊢
    exact b
  · simp only [allowed,← eq_of_beq e]
    exact b

theorem unit (m : Nat) : bit m 32 ≤ 1 := by
  unfold bit
  cases home m 32 <;> decide

theorem lower (checked : ∀ i j k l, ∃ book, launch i j k l book = true)
    (R : Rows) (G : Calendar) (v : valid R G) : 10 ≤ score R G := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨book, cert⟩ := checked (home R.r0 256) (home R.r2 1) (home R.r5 8) (home R.r6 64)
  obtain ⟨a,b,c,d,e,f,g,h,bal⟩ := v.1
  have balance : total R (fun m => bit m 32) = 4 :=
    eq_of_beq (List.all_eq_true.mp bal 32 (by decide))
  simp only [total,away5 a (by decide),away5 c (by decide),
             away5 g (by decide),away5 h (by decide)] at balance
  have hb := unit R.r1
  have hd := unit R.r3
  have he := unit R.r4
  have hf := unit R.r5
  have b1 := force5 b (by omega) (by decide +kernel)
  have d1 := force5 d (by omega) (by decide +kernel)
  have e1 := force5 e (by omega) (by decide +kernel)
  have f1 := force5 f (by omega) (by decide +kernel)
  have off : ∀ m, home m 0 = false := by simp [home]
  have b' := start b1 0
  have d' := start d1 0
  have e' := start e1 0
  have h' := start h 0
  rw [off] at b' d' e' h'
  exact checkAll v (budget bad) book order _ _ _ _ _ _ _ _
    (start a 256) b' (start c 1) d' e' (start f1 8) (start g 64) h'
    (fun x hx => eq_of_beq (List.all_eq_true.mp bal x hx)) cert

-- Keys and lookup are hints only. An incorrect lookup cannot prove a
-- false lower bound because refutes receives the original eight rows.
def key (r : Rows) : Nat :=
  ((((((r.r0*16384+r.r1)*16384+r.r2)*16384+r.r3)*16384+r.r4)*16384+r.r5)*16384+r.r6)*16384+r.r7

def fallback (r : Rows) : Cut :=
  let p := if r.r2 == r.r7 then (2,7) else if r.r1 == r.r5 then (1,5) else (0,7)
  .node p (fun _ => .stop)

end B8
