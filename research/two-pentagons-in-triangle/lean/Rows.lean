import Rect
namespace Pent
open Role Sector Zone Idx

def rows : Role → Sector → Zone → List Row
  | A,s0,.L => [⟨0,8,v2,v3,59⟩]
  | A,s0,.H => [⟨0,8,v2,v2,100⟩]
  | A,s1,.L => [⟨0,8,v2,v2,100⟩]
  | A,s1,.H => [⟨0,8,v2,v2,100⟩]
  | A,s2,.L => [⟨0,4,v2,v2,100⟩,⟨4,5,v1,v2,33⟩,⟨5,6,v1,v2,39⟩,
               ⟨6,7,v1,v2,45⟩,⟨7,8,v1,v2,51⟩]
  | A,s2,.H => [⟨0,2,v2,v2,100⟩,⟨2,4,v1,v2,14⟩,⟨4,8,v1,v1,100⟩]
  | B,s0,.L => [⟨0,8,v0,v0,100⟩]
  | B,s0,.H => [⟨0,4,v0,v4,60⟩,⟨4,8,v0,v4,35⟩]
  | B,s1,.L => [⟨0,2,v0,v0,100⟩,⟨2,4,v0,v4,92⟩,⟨4,8,v0,v4,75⟩]
  | B,s1,.H => [⟨0,8,v4,v4,100⟩]
  | B,s2,.L => [⟨0,8,v4,v4,100⟩]
  | B,s2,.H => [⟨0,8,v4,v4,100⟩]

def cover (p : Role) (s : Sector) (e : Zone) : ℤ → List Row → Bool
  | l, [] => decide (l = 8)
  | l, r::rs => decide (r.l = l ∧ r.l < r.u) && test p s e r && cover p s e r.u rs

set_option maxHeartbeats 3000000 in
theorem verified (p : Role) (s : Sector) (e : Zone) :
    cover p s e 0 (rows p s e) = true := by
  cases p <;> cases s <;> cases e <;> decide +kernel

theorem use_cover {p : Role} {s : Sector} {e : Zone} {z : ℝ}
    (hz : z ≤ 1) {l : ℤ} {rs : List Row} (h : cover p s e l rs = true)
    (hne : rs ≠ []) (hl : Z l ≤ z) :
    ∃ r, test p s e r = true ∧ Z r.l ≤ z ∧ z ≤ Z r.u := by
  induction rs generalizing l with
  | nil => contradiction
  | cons r rs ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_iff] at h
    rcases h with ⟨⟨⟨rfl,_⟩,ht⟩,hc⟩
    rcases le_or_gt z (Z r.u) with hu|hu
    · exact ⟨r,ht,hl,hu⟩
    · apply ih hc _ hu.le
      intro hem
      subst rs
      simp only [cover,decide_eq_true_iff] at hc
      norm_num [Z,hc] at hu
      linarith

theorem Root.support {q z w : ℝ} (h : Root q) (p : Role) (s : Sector) (e : Zone)
    (hz : unit z) (hw : unit w) (m : ℝ) (hm : Costs q p s z (time q e w) m) :
    bound p (K q) (d q z) (line q e w) ≤ m := by
  have hn : rows p s e ≠ [] := by cases p <;> cases s <;> cases e <;> simp [rows]
  obtain ⟨r,hr,hl,hu⟩ := use_cover hz.2 (verified p s e) hn (by simpa [Z] using hz.1)
  exact h.rect p s e r hr hw hl hu m hm

end Pent
