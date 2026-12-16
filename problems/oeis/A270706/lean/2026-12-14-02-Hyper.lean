import Card
import Div
namespace A270706
open Finset

theorem two_cuts {L R m : ℕ} (hm : m % 8 = 1) (h : L*R < m)
    (h' : m < (L+1)*(R+1)) : total m = truncSum L m + truncSum R m := by
  have hm0 : 0 < m := by omega
  have hh (d : ℕ) (hd : d ∈ m.divisors) :
      m/d ∈ m.divisors ∧ m/(m/d) = d ∧ (¬ d ≤ L ↔ m/d ≤ R) := by
    obtain ⟨hd,h₀⟩ := Nat.mem_divisors.mp hd
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,h₀⟩,
      Nat.div_div_self hd h₀, ?_⟩
    have e := Nat.mul_div_cancel' hd
    constructor
    · intro h1
      by_contra! h2
      have := Nat.mul_le_mul (show L+1 ≤ d by omega) (show R+1 ≤ m/d by omega)
      omega
    · intro h1 h2
      have := Nat.mul_le_mul h2 h1
      omega
  rw [trunc_eq hm0,trunc_eq hm0,total,←sum_filter_add_sum_filter_not _ (fun d => d ≤ L)]
  congr 1
  apply sum_bij (fun d _ => m/d)
  · intro d hd
    obtain ⟨hd,h₀⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(hh d hd).1,(hh d hd).2.2.mp h₀⟩
  · intro i hi j hj e
    rw [← (hh i (mem_filter.mp hi).1).2.1,e,(hh j (mem_filter.mp hj).1).2.1]
  · intro d hd
    obtain ⟨hd,h₀⟩ := mem_filter.mp hd
    obtain ⟨h1,h2,_⟩ := hh d hd
    exact ⟨m/d,mem_filter.mpr ⟨h1,(hh _ h1).2.2.mpr (by rwa [h2])⟩,h2⟩
  · intro d hd
    exact (chi_complement hm (Nat.mem_divisors.mp (mem_filter.mp hd).1).1).symm

def bend (x : ℤ) := (2*x^2+x).toNat
def loCut (n : ℕ) (x : ℤ) := Nat.sqrt (8*n+x.natAbs^2) - bend x
def hiCut (n : ℕ) (x : ℤ) := Nat.sqrt (8*n+1+x.natAbs^2) + bend x

lemma bend_ge (x : ℤ) : x.natAbs^2 ≤ bend x := by
  have hh : 0 ≤ x*(x+1) := by
    rcases le_or_gt 0 x with h|h
    · positivity
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  have h2 : x^2 ≤ 2*x^2+x := by nlinarith
  unfold bend
  zify
  rw [sq_abs]
  omega

lemma bend_identity {n : ℕ} {x : ℤ} (hp : 0 < shift n x) :
    (shift n x).toNat + (bend x)^2 = 8*n+1+x.natAbs^2 := by
  have hh : 0 ≤ 2*x^2+x := by
    have h : 0 ≤ x*(x+1) := by
      rcases le_or_gt 0 x with h|h
      · positivity
      · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
    nlinarith
  zify
  rw [sq_abs,Int.toNat_of_nonneg hp.le,bend,Int.toNat_of_nonneg hh]
  unfold shift
  ring

lemma rectangular {S V U m : ℕ} (hv : V^2 < m+S^2) (hv' : m+S^2 ≤ (V+1)^2)
    (hu : U^2 ≤ m+S^2) (hu' : m+S^2 < (U+1)^2) (hm : 0 < m) :
    (V-S)*(U+S) < m ∧ m < (V-S+1)*(U+S+1) := by
  have hs : S ≤ V := by by_contra! h; nlinarith
  have hsu : V ≤ U := by by_contra! h; nlinarith
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left]
  rcases eq_or_lt_of_le hsu with h|h
  · subst U; constructor <;> nlinarith
  · constructor
    · nlinarith [Nat.mul_lt_mul_of_pos_right h (show 0 < U+S by omega)]
    · nlinarith [Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos L)]

lemma bend_cuts {n : ℕ} {x : ℤ} (hp : 0 < shift n x) :
    loCut n x * hiCut n x < (shift n x).toNat ∧
    (shift n x).toNat < (loCut n x + 1) * (hiCut n x + 1) := by
  have he := bend_identity hp
  apply rectangular
  · rw [sq]
    have := Nat.sqrt_le (8*n+x.natAbs^2)
    omega
  · rw [sq (_+1)]
    have := Nat.lt_succ_sqrt (8*n+x.natAbs^2)
    rw [Nat.succ_eq_add_one] at this; omega
  · rw [he,sq]
    exact Nat.sqrt_le _
  · rw [he,sq (_+1)]
    exact Nat.lt_succ_sqrt _
  · omega

theorem full_switch {n : ℕ} {x : ℤ} (hp : 0 < shift n x) :
    total (shift n x).toNat =
    truncSum (loCut n x) (shift n x).toNat + truncSum (hiCut n x) (shift n x).toNat :=
  two_cuts (by have := shift_mod n x; omega) (bend_cuts hp).1 (bend_cuts hp).2

lemma bend_bound {n : ℕ} {x : ℤ} (hp : 0 < shift n x) :
    bend x ≤ cutoff n + 1 := by
  have hb := bend_ge x
  have he := bend_identity hp
  have hu : 8*n+1 < (cutoff n+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have : 0 < (shift n x).toNat := by omega
  by_contra! h
  nlinarith

lemma cut_bounds {n : ℕ} {x : ℤ} (hp : 0 < shift n x) :
    cutoff n ≤ loCut n x + bend x + 1 ∧ loCut n x ≤ hiCut n x ∧
    hiCut n x ≤ cutoff n + 1 + bend x := by
  have hb := bend_ge x
  have hx := bend_bound hp
  have hu : 8*n+1 < (cutoff n+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have hl : (cutoff n)^2 ≤ 8*n+1 := by rw [sq]; exact Nat.sqrt_le _
  let U := Nat.sqrt (8*n+1+x.natAbs^2)
  let V := Nat.sqrt (8*n+x.natAbs^2)
  have hU : U^2 ≤ 8*n+1+x.natAbs^2 := by rw [sq]; exact Nat.sqrt_le _
  have hV : 8*n+x.natAbs^2 < (V+1)^2 := by rw [sq (_+1)]; exact Nat.lt_succ_sqrt _
  have hUV : V ≤ U := Nat.sqrt_le_sqrt (by omega)
  have hlo : cutoff n ≤ V+1 := by by_contra! h; nlinarith
  have hhi : U ≤ cutoff n+1 := by by_contra! h; nlinarith
  change cutoff n ≤ V-bend x+bend x+1 ∧ V-bend x ≤ U+bend x ∧
    U+bend x ≤ cutoff n+1+bend x
  omega

def slice (A B m : ℕ) : ℤ := ∑ d ∈ Ioc A B, if d ∣ m then chi d else 0

lemma trunc_split {A B : ℕ} (h : A ≤ B) (m : ℕ) :
    truncSum B m = truncSum A m + slice A B m := by
  have e : Icc 1 B = Icc 1 A ∪ Ioc A B := by ext; simp; omega
  have hd : Disjoint (Icc 1 A) (Ioc A B) := by
    rw [disjoint_left]; simp; omega
  rw [truncSum,e,sum_union hd]
  rfl

def wings (n T : ℕ) (x : ℤ) :=
    slice T (loCut n x) (shift n x).toNat + slice T (hiCut n x) (shift n x).toNat

theorem wings_eq {n T : ℕ} {x : ℤ} (hp : 0 < shift n x) (ht : T+bend x < cutoff n) :
    total (shift n x).toNat = 2*truncSum T (shift n x).toNat + wings n T x := by
  obtain ⟨h1,h2,_⟩ := cut_bounds hp
  rw [full_switch hp,trunc_split (show T ≤ loCut n x by omega),
    trunc_split (show T ≤ hiCut n x by omega),wings]
  ring

end A270706
