import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic

namespace Strip
open Finset

def weight (y : ℕ) : ℕ :=
  if y < 6 then 13 else if y = 6 then 12 else if y = 7 then 9 else if y = 8 then 4 else if y = 9 then 1 else 0

def mask (l : List ℕ) := (l.map (fun i => 2^i)).sum
/-- The empty column, singletons and pairs separated by at least five rows. -/
def cols : List (List ℕ) := [[], [0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [0, 5], [0, 6], [0, 7], [0, 8], [0, 9], [1, 6], [1, 7], [1, 8], [1, 9], [2, 7], [2, 8], [2, 9], [3, 8], [3, 9], [4, 9]]
/-- Packed potential indexed by a displaced hash. Only the inequalities matter, so the hash needs no injectivity assumption. -/
def phi (a b c d : List ℕ) : ℕ :=
  let key := mask a + 1024 * (mask b + 1024 * (mask c + 1024 * mask d))
  let off := (0x202301d04601501200100000d02708501100000000001900300100000e00000000100600000100300900000100300700000000000800000000300100000b01300200000000200100600200000000200c00000100000000300600000000300200100000000900200100000200200c00000000000500700900100300100901000300000000e00c00000000000600000000100400000200000300000100000200000000005d00f00000400000400000000000000000400100000101d04900600500200000000700000000000200200000001900200000e00007000000201a00000200100000408700100000300100800200000600000001200600400000100f00200a00300500102a01400301c00000000000000800000200002501500000001c00000900002800300000200100200000100100000000200e00900000000007c00100000a00100300100300100300200000c00001500c00000100100000100900800101100000600000100e00002200000e00000000000000000d00200900900900001c00000000000000000301100100000200200203c00000000300300000200000400000000500200000100000000100000100200000000000000000000000000000200000000000000000100000400000000000200500000500500000000d00800000900200000300600000e00100400100100100106a00000200000200000a03000100000a00000001300100400400000200000000000000000000100000200000700001300102400100500100000000000100000100a00100000000000200200001101200100000000000000000000800000100000200100000800100000000100000000500000101100000000000000200000000000004100100000d00100100100400200000400000402101b00000b00000200000000401b00000000500000000000001100400700000000000301300000300000400100000100e00000200900000000500200000300200900300900106001500000205900704a00000900600000004b00704a000005002008007000 >>> (12 * (key % 503))) % 4096
  (0x11c01686000260000d000000023468c0260000000005c000000000a2e5c0170000000005c000000000000a400000006802650d800000000009c00032811171070000004cd8000000000000000000001300a800000a58a20000000008800000000000034e80264c993264ce13011c0008e58000004c0000000000280000000000002c00980004c00100000000000000000000000000000001a2226000000000a1b2600000268c000000000038000005c4cb000058a80003c00d2601322523c7c3003c9801e3e1801e0c9938e4c9990000980864e1a62a00c134b1c043344c000011c0008600000010c01008000290080000000002026709a5000001e001c000100000000a0980000000000980000000013004c00800000000000000000000000009001e00000000000000000000000024000000062000000000980000000004a8993264c980000001c0000b13364c00a00580002600300004c880004c50224000000000993000003300000053a000002c4c00a0000000000001d00000003c00e9e2680980000069600000002c50000000079f00ac18000001801e4c7806e0479a1e00eb700007804e98793260002a270ca00270d4c386000132600ac326000000000000860000094ddb80000000000000000000000000400000a002a263801c000000000000000000993000002b26000132600a1326a499300000000a0000f404c7850e0000000013000000000000000000003800000000444c0000000000000000000005af2600000000000000000002600000000098000a0000008099300880130000013004000000000080000000005800000000006001100000198000000000054013264cf800000c0000000000000b2e008c00000000004a00a000000780443cbc3003c7a6603c9808600ba92ca618026009a6550c0002678993260000000780000000000010c01300009800000080266000000000000000e000000307000000f3e5c000400000100440004c880000024000004c01352000003400000007c11700280060000000000001700980000000000000000000009802e5c2a75e014001828000260099394b00182f1c622011c0000000000040130000000000001580008c0005600c9200001000000000000000050ac0002e2891e0000002008c9ab2868b1846088934600f80004c9a23e8d41606a800c1e00000463d99500dc00f6e3c78f4e707ad6e4d3157e5951c6e980322a0000000009806e4ce942670d93004c980264d9376e4d1170000000004c0237a00000004c0000000d93284c0320098000005c0000000013000003d00640000024c98004c99f460098800013a7000130072000000000400000000000a400000011000000b0000042000000000264c9802600980000099d1a340243a4c000264c9c7551c0134ec40470000016008800020000060c0000000000000000008000000000000000001300000000000000006c00000008c000000000000157370000f062edc00000b1100008403740000136e000004a000001e00980520000000240006e4c0002e0000600000000000000000000000f40000000980005c98000009800000000004c00000d4000004c000000098000000002e0000000000171264a00000000052002800000000005d8000000000005c0000000000000002638019930078f25004c000000002c0000000269119340c9493547c99326c49802601493004d1000000b00000000000000000000000006918000153803e00000004c000240002300291800001323000001f0000b800008baf00001800000000004418300001b7520c1aa0600d83000110856a55996e0112826004936e0000f4c00b936e0001312009933c589808e02380265e380264c000260002600009800000980004c9807400013005c000005c015004c00060680002e00000000178000994802e5c600000098000d0000205c0370089700186d30000000000000000000000000000000001a8044000000a1cf80460078000a51002c0000000004aa240001306289a32600000000000000000002600b800000980000d180000000000000004600b80465000046000004e00000000000000000006e4d183304d1130e4c0000000006000000056dce0000580258edc1806edd0b72e4cb002828993008e180264c9932600000264e19300000132600e930c02380260238086e40000000000004c000004c00000000000000008105c00026280171e5920000000002e00026000c01226280001600d8000000001e000000000000000000000000001c000000000000126401338000022c4c98a0a28900307c0002e0002e000d10000a800b0000015004c0132c00000004c01f0000b9f0000b9400001aa000001300000263c081c316610172e5c0173e4c0172e0d013000098b3c4c980004c0004e241aa005c003004c189264c303060c000048d59f48acf17868c01d870cb00011cb930000ac3009898f264d38000b89a60c4c9938600000264e3c3264c980 >>> (7 * ((key + off) % 2053))) % 128


def ok (d : ℕ) (a b : List ℕ) : Bool :=
  a.all fun x => b.all fun y => decide (5 ≤ d + (x-y) + (y-x))

/-- Extend each valid prefix by all columns. Failure of a pair test discards
only extensions that violate separation. -/
def check : Bool :=
  cols.all fun a => cols.all fun b => !(ok 1 a b) ||
    cols.all fun c => !(ok 1 b c && ok 2 a c) ||
      cols.all fun d => !(ok 1 c d && ok 2 b d && ok 3 a d) ||
        cols.all fun e => !(ok 1 d e && ok 2 c e && ok 3 b e && ok 4 a e) ||
          decide (4 * (e.map weight).sum + phi a b c d ≤ 33 + phi b c d e)

set_option maxHeartbeats 0 in
theorem checked : check = true := by decide +kernel

theorem step {a b c d e : List ℕ}
    (ha : a ∈ cols) (hb : b ∈ cols) (hc : c ∈ cols) (hd : d ∈ cols) (he : e ∈ cols)
    (ab : ok 1 a b) (bc : ok 1 b c) (ac : ok 2 a c)
    (cd : ok 1 c d) (bd : ok 2 b d) (ad : ok 3 a d)
    (de : ok 1 d e) (ce : ok 2 c e) (be : ok 3 b e) (ae : ok 4 a e) :
    4 * (e.map weight).sum + phi a b c d ≤ 33 + phi b c d e := by
  have h := checked
  simp only [check, List.all_eq_true] at h
  have h₂ := h a ha b hb
  simp only [ab, Bool.not_true, Bool.false_or, List.all_eq_true] at h₂
  have h₃ := h₂ c hc
  simp only [bc, ac, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at h₃
  have h₄ := h₃ d hd
  simp only [cd, bd, ad, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at h₄
  simpa only [de, ce, be, ae, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    using h₄ e he

def column (s : Finset ℕ) := (s.filter (· < 10)).sort (· ≤ ·)

theorem mem_col {s : Finset ℕ} {x : ℕ} :
    x ∈ column s ↔ x ∈ s ∧ x < 10 := by simp [column]

theorem col_sum (s : Finset ℕ) : ((column s).map weight).sum = s.sum weight := by
  unfold column
  rw [← List.sum_toFinset weight (sort_nodup _ _), sort_toFinset]
  apply sum_subset (filter_subset _ _)
  intro i hi h
  have : ¬ i < 10 := fun h' => h (mem_filter.mpr ⟨hi,h'⟩)
  simp [weight, show ¬i < 6 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega,
    show i ≠ 8 by omega, show i ≠ 9 by omega]

theorem complete (s : Finset ℕ)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 5 ≤ (x-y) + (y-x)) : column s ∈ cols := by
  have h : ∀ x ∈ column s, x ∈ s ∧ x < 10 := fun _ hx => mem_col.mp hx
  have p : (column s).Pairwise (· ≤ ·) := pairwise_sort _ _
  have q : (column s).Nodup := sort_nodup _ _
  cases eq : column s with
  | nil => decide
  | cons x xs =>
    rw [eq] at h p q
    have hx := h x (by simp)
    cases xs with
    | nil =>
      have single : ∀ i : Fin 10, [i.val] ∈ cols := by decide
      exact single ⟨x,hx.2⟩
    | cons y ys =>
      have hy := h y (by simp)
      simp only [List.pairwise_cons, List.nodup_cons, List.mem_cons, not_or] at p q
      have hxy := sep x hx.1 y hy.1 q.1.1
      have le := p.1 y (.inl rfl)
      cases ys with
      | nil =>
        have pair : ∀ i j : Fin 10, i.val + 5 ≤ j.val → [i.val,j.val] ∈ cols := by decide +kernel
        exact pair ⟨x,hx.2⟩ ⟨y,hy.2⟩ (by dsimp; omega)
      | cons z zs =>
        have hz := h z (by simp)
        have hyz := sep y hy.1 z hz.1 (by intro e; apply q.2.1; simp [e])
        have := p.2.1 z (by simp)
        omega

/-- Separation on the strip, allowing empty columns beyond either end. -/
def Separated (k : ℕ) (C : ℤ → Finset ℕ) : Prop :=
  ∀ i j, ∀ x ∈ C i, ∀ y ∈ C j, i ≠ j ∨ x ≠ y →
    k + 1 ≤ (j-i).natAbs + (x-y) + (y-x)

abbrev Valid := Separated 4

/-- Telescope from the initial four columns of the padded strip. The final
potential fits in seven bits and the initial one is nonnegative. -/
theorem boundary (C : ℤ → Finset ℕ) (h : Valid C) (n : ℕ) :
    4 * (∑ i ∈ range n, (C i).sum weight) ≤ 33*n + 127 := by
  let c := fun i => column (C i)
  have mem (i) : c i ∈ cols := complete _ (by
    intro x hx y hy ne
    simpa using h i i x hx y hy (.inr ne))
  have compat (i j : ℤ) (d : ℕ) (eq : j-i = d) (pos : 0 < d) : ok d (c i) (c j) := by
    simp only [ok, List.all_eq_true, decide_eq_true_eq]
    intro x hx y hy
    have := h i j x (mem_col.mp hx).1 y (mem_col.mp hy).1 (.inl (by omega))
    omega
  let P := fun i : ℤ => phi (c (i-4)) (c (i-3)) (c (i-2)) (c (i-1))
  have bound (t : ℕ) : 4 * (∑ i ∈ range t, (C i).sum weight) ≤ 33*t + P t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have st := step (mem (t-4)) (mem (t-3)) (mem (t-2)) (mem (t-1)) (mem t)
        (by apply compat <;> omega) (by apply compat <;> omega) (by apply compat <;> omega)
        (by apply compat <;> omega) (by apply compat <;> omega) (by apply compat <;> omega)
        (by apply compat <;> omega) (by apply compat <;> omega) (by apply compat <;> omega)
        (by apply compat <;> omega)
      have eq : P (↑(t+1 : ℕ)) = phi (c (t-3)) (c (t-2)) (c (t-1)) (c t) := by
        unfold P
        congr 2 <;> omega
      change 4 * ((column (C t)).map weight).sum + P t ≤ _ at st
      rw [col_sum] at st
      rw [sum_range_succ, eq]
      omega
  have lim : P n < 128 := Nat.mod_lt _ (by decide)
  exact (bound n).trans (by omega)

end Strip
