
namespace A239428.Edge
open OMA.S_oeis_a239428 Finset

def conv (f g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ x ∈ range (n+1), f x * g (n-x)
def shift (f : ℕ → ℤ) (x : ℕ) := f (x-1)
def Q (x : ℕ) : ℤ := if (intervalCount x).Prime then 1 else 0

theorem conv_comm (f g : ℕ → ℤ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← sum_range_reflect (fun x => f x * g (n-x))]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [Nat.add_sub_cancel, show n-(n-i) = i by omega, mul_comm]

theorem conv_shift {f : ℕ → ℤ} (hf : f 0 = 0) (g : ℕ → ℤ) (n : ℕ) :
    conv (shift f) g (n+1) = conv f g n := by
  unfold conv
  rw [sum_range_succ']
  simp [shift, hf]

theorem conv_sub (f g h : ℕ → ℤ) (n : ℕ) :
    conv (f-g) h n = conv f h n - conv g h n := by
  simp only [conv, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem conv_square_sub (f g : ℕ → ℤ) (n : ℕ) :
    conv (f-g) (f-g) n = conv f f n + conv g g n - 2 * conv f g n := by
  rw [conv_sub, conv_comm f, conv_comm g, conv_sub, conv_sub, conv_comm g f]
  ring

theorem count_conv (n : ℕ) : conv Q Q n = ↑(ordered n).card := by
  unfold conv ordered
  rw [sum_range_succ, Nat.sub_self, show Q 0 = 0 by decide, mul_zero, add_zero, ← sum_boole]
  apply sum_congr rfl
  intro i hi
  unfold Q
  split_ifs <;> simp_all

abbrev rise (k : ℕ) := ¬ (intervalCount (k-1)).Prime ∧ (intervalCount k).Prime
abbrev fall (k : ℕ) := (intervalCount (k-1)).Prime ∧ ¬ (intervalCount k).Prime

def U (k : ℕ) : ℤ := if rise k then 1 else 0
def V (k : ℕ) : ℤ := if fall k then 1 else 0

theorem change_eq : Q - shift Q = U - V := by
  funext k
  simp only [Pi.sub_apply, shift, Q, U, V, rise, fall]
  split_ifs <;> simp_all

def like (n : ℕ) := (range (n+3)).filter fun x =>
  (rise x ∧ rise (n+2-x)) ∨ (fall x ∧ fall (n+2-x))

def mixed (n : ℕ) := (range (n+3)).filter fun x => rise x ∧ fall (n+2-x)

theorem like_eq (n : ℕ) :
    conv U U (n+2) + conv V V (n+2) = ↑(like n).card := by
  unfold conv like
  rw [← sum_add_distrib, ← sum_boole]
  apply sum_congr rfl
  intro x hx
  by_cases h₁ : (intervalCount (x-1)).Prime <;>
    by_cases h₂ : (intervalCount x).Prime <;>
    simp [U,V,rise,fall,h₁,h₂]

theorem mixed_eq (n : ℕ) :
    conv U V (n+2) = ↑(mixed n).card := by
  unfold conv mixed
  rw [← sum_boole]
  apply sum_congr rfl
  intro x hx
  unfold U V
  split_ifs <;> simp_all

theorem mixed_le (n : ℕ) : (mixed n).card ≤ (ordered (n+1)).card := by
  apply card_le_card
  intro x hx
  obtain ⟨_, ⟨_,h₁⟩, h₂,_⟩ := mem_filter.mp hx
  rw [show n+2-x-1 = n+1-x by omega] at h₂
  exact mem_ordered.mpr ⟨h₁,h₂⟩

theorem second_diff (n : ℕ) :
    ((ordered (n+2)).card : ℤ) + (ordered n).card - 2 * (ordered (n+1)).card =
      (like n).card - 2 * (mixed n).card := by
  have h : Q 0 = 0 := by decide
  have hh := congrArg (fun f => conv f f (n+2)) change_eq
  change conv (Q-shift Q) (Q-shift Q) (n+2) = conv (U-V) (U-V) (n+2) at hh
  rw [conv_square_sub, conv_square_sub, like_eq, mixed_eq,
    conv_shift h, conv_comm Q (shift Q) (n+1), conv_shift h,
    conv_comm Q (shift Q) (n+2), conv_shift h, count_conv, count_conv, count_conv] at hh
  exact hh

theorem obstruction {B i : ℕ} (hb : 1 < a B) (hbi : B < i) (hi : a i ≤ 1) :
    ∃ n ≥ B, (mixed n).card ≤ 2 ∧ 2 * (mixed n).card < (like n).card := by
  let T : Set ℕ := {v | ∃ k ≥ B, (ordered k).card = v}
  have hm : (ordered i).card ∈ T := ⟨i, hbi.le, rfl⟩
  let s := sInf T
  have hs : s ≤ 2 := (Nat.sInf_le hm).trans (ordered_small hi)
  have hmin : ∀ j ≥ B, s ≤ (ordered j).card :=
    fun j hj => Nat.sInf_le (show (ordered j).card ∈ T from ⟨j,hj,rfl⟩)
  have hex : ∃ k, B ≤ k ∧ (ordered k).card = s := Nat.sInf_mem ⟨_,hm⟩
  let k := Nat.find hex
  have hk : B ≤ k ∧ (ordered k).card = s := Nat.find_spec hex
  have hl := ordered_large hb
  have hbk : B < k := by
    by_contra! h
    rw [show k = B by omega] at hk
    omega
  let n := k-1
  have hn : B ≤ n := by unfold n; omega
  have he : n+1 = k := by unfold n; omega
  have hc : (ordered n).card ≠ s :=
    fun h => Nat.find_min hex (show n < k by omega) ⟨hn,h⟩
  have h₁ := hmin n hn
  have h₂ := hmin (n+2) (by omega)
  have h₃ := mixed_le n
  have h₄ := second_diff n
  rw [he] at h₃ h₄
  exact ⟨n, hn, by omega, by omega⟩

theorem of_edges {B : ℕ} (hB : 53 ≤ B) (hbase : ∀ k, 53 ≤ k → k ≤ B → 1 < a k)
    (h : ∀ n ≥ B, (like n).card = 0 ∨ (like n).card + 4 ≤ 4 * (mixed n).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro k hk
  rcases le_or_gt k B with hle | hgt
  · exact hbase k hk hle
  by_contra! ha
  obtain ⟨n, hn, hx, hpos⟩ := obstruction (hbase _ hB le_rfl) hgt ha
  have := h n hn
  omega
