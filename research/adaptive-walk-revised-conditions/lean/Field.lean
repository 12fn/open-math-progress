import CoreWalk
noncomputable section
namespace Walk
open Finset
variable {n : ℕ}
def offset (x : Cube n) : ℝ :=
  ((Fintype.equivFin (Cube n) x).val : ℝ) / (100 * Fintype.card (Cube n))
theorem off_bounds (x : Cube n) : 0 ≤ offset x ∧ offset x < 1/100 := by
  have hc : (0:ℝ) < Fintype.card (Cube n) := by positivity
  have h : ((Fintype.equivFin (Cube n) x).val : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.equivFin (Cube n) x).isLt
  unfold offset
  exact ⟨by positivity, by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
theorem off_inj : Function.Injective (offset (n:=n)) := by
  intro x y h
  have hc : (0:ℝ) < Fintype.card (Cube n) := by positivity
  unfold offset at h
  have he := (div_left_inj' (by positivity : (100:ℝ) * Fintype.card (Cube n) ≠ 0)).mp h
  apply (Fintype.equivFin (Cube n)).injective
  apply Fin.ext
  exact_mod_cast he

def bit (a : ZMod 2) (b : Bool) : ℝ :=
  if (a = 0) = (b = true) then 1 else 0
theorem bit_cases (a : ZMod 2) (b : Bool) : bit a b = 0 ∨ bit a b = 1 := by
  unfold bit; split <;> simp
def base (hn : 7 ≤ n) (x : Cube n) := 2 * hit hn x + offset x
abbrev Seed (n : ℕ) := Cube n × Fin n × Bool
def field (hn : 7 ≤ n) (s : Seed n) (x : Cube n) :=
  base hn (x+s.1) + bit (x s.2.1) s.2.2
theorem base_pos (hn : 7 ≤ n) (x : Cube n) : 0 ≤ base hn x := by
  have := (off_bounds x).1
  unfold base hit
  split <;> linarith
theorem nonneg (hn : 7 ≤ n) (s : Seed n) (x : Cube n) : 0 ≤ field hn s x := by
  unfold field
  have := base_pos hn (x+s.1)
  rcases bit_cases (x s.2.1) s.2.2 with h|h <;> linarith
theorem distinct (hn : 7 ≤ n) (s : Seed n) : Function.Injective (field hn s) := by
  intro x y h
  apply add_right_cancel (b:=s.1)
  apply off_inj
  have ⟨hx,hx'⟩ := off_bounds (x+s.1)
  have ⟨hy,hy'⟩ := off_bounds (y+s.1)
  unfold field base hit at h
  rcases bit_cases (x s.2.1) s.2.2 with h₁|h₁ <;>
    rcases bit_cases (y s.2.1) s.2.2 with h₂|h₂ <;>
    split_ifs at h <;> linarith

def peak (f : Cube n → ℝ) (x : Cube n) := ∀ y, adj x y → f y < f x
def best (f : Cube n → ℝ) (x y : Cube n) :=
  adj x y ∧ ∀ z, adj x z → f z ≤ f y
def topTier (hn : 7 ≤ n) (s : Seed n) (x : Cube n) := syn hn (x+s.1) = 0

theorem separation (hn : 7 ≤ n) (s : Seed n) {x y : Cube n}
    (hx : topTier hn s x) (hy : ¬topTier hn s y) : field hn s y < field hn s x := by
  unfold topTier at hx hy
  simp only [field, base, hit, if_pos hx, if_neg hy]
  have := (off_bounds (x+s.1)).1
  have := (off_bounds (y+s.1)).2
  rcases bit_cases (x s.2.1) s.2.2 with a|a <;>
    rcases bit_cases (y s.2.1) s.2.2 with b|b <;> linarith
theorem nextSyn (hn : 7 ≤ n) (s : Seed n) (x : Cube n) (i : Fin n) :
    syn hn (x + unitAt i + s.1) = syn hn (x+s.1) + (col hn i).val := by
  rw [add_right_comm, syn_add, syn_unit]
theorem enter (hn : 7 ≤ n) (s : Seed n) (x : Cube n) (h : ¬topTier hn s x) :
    ∃ y, adj x y ∧ topTier hn s y := by
  obtain ⟨i,hi⟩ := covers hn _ h
  exact ⟨_, ⟨i,rfl⟩, by unfold topTier; rw [nextSyn,hi,twice]⟩
theorem peaks (hn : 7 ≤ n) (s : Seed n) (x : Cube n) :
    peak (field hn s) x ↔ topTier hn s x := by
  constructor
  · intro h
    by_contra he
    obtain ⟨y,hy,ht⟩ := enter hn s x he
    exact (h y hy).not_gt (separation hn s ht he)
  · intro ht y hy
    apply separation hn s ht
    obtain ⟨i,rfl⟩ := hy
    unfold topTier at *
    rw [nextSyn, ht, zero_add]
    exact (col hn i).property
theorem greedy (hn : 7 ≤ n) (s : Seed n) (x : Cube n)
    (h : ¬peak (field hn s) x) :
    (∃ y, best (field hn s) x y) ∧
      ∀ y, best (field hn s) x y → peak (field hn s) y := by
  obtain ⟨z,hz,ht⟩ := enter hn s x (mt (peaks hn s x).mpr h)
  constructor
  · classical
    let S := univ.filter (adj x)
    obtain ⟨y,hy,hmax⟩ := exists_max_image S (field hn s)
      ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
    exact ⟨y,(mem_filter.mp hy).2,fun w hw => hmax w (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩
  · intro y hy
    rw [peaks]
    by_contra he
    exact (hy.2 z hz).not_gt (separation hn s ht he)

open Classical in
def fraction (f : Cube n → ℝ) := av (fun x => if peak f x then (1:ℝ) else 0)
open Classical in
def steps (f : Cube n → ℝ) (x : Cube n) : ℝ := if peak f x then 0 else 1
theorem stats (hn : 7 ≤ n) (s : Seed n) :
    fraction (field hn s) = p n ∧ av (steps (field hn s)) = 1 - p n := by
  classical
  have hf : fraction (field hn s) = p n := by
    unfold fraction
    simp_rw [peaks,topTier]
    refine Eq.trans ?_ ((shift s.1 (hit hn)).trans (density hn))
    congr 1
    funext x
    unfold hit
    by_cases h : syn hn (x+s.1) = 0 <;> simp [h]
  refine ⟨hf, ?_⟩
  rw [← hf, eq_sub_iff_add_eq, fraction, ← av_add]
  convert av_const (α:=Cube n) 1 using 2
  funext x
  unfold steps
  split <;> simp
end Walk
