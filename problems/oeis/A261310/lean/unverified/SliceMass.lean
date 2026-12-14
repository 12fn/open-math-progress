import Common
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def spanMass (S : Finset ℕ) (b j : ℕ) :=
  let i := previousAt S b j
  j-i + drift (i+1) j

def gapDet (S : Finset ℕ) (b j : ℕ) := detGap (previousAt S b j) j
def gapHeight (S : Finset ℕ) (b j : ℕ) := heightAfter (previousAt S b j)

theorem span_pos {S : Finset ℕ} {b j : ℕ} (hj : b < j) : 0 < spanMass S b j :=
  lt_of_lt_of_le (Nat.sub_pos_of_lt (previousAt_bound S hj).2) (Nat.le_add_right _ _)

theorem span_reset {S : Finset ℕ} {b j : ℕ} (hj : b < j) (hh : selectAt S j) :
    spanMass S b (j+1) = 1 := by
  simp only [spanMass,previousAt.eq_2,if_pos (And.intro hj hh)]
  simp [drift]

theorem span_idle {S : Finset ℕ} {b j : ℕ} (hj : b < j) (hh : ¬selectAt S j) :
    spanMass S b (j+1) = spanMass S b j + g j := by
  have h1 : ¬(b < j ∧ selectAt S j) := fun h => hh h.2
  have h2 : previousAt S b j+1 ≤ j := (previousAt_bound S hj).2
  have h3 := g_positive j
  simp only [spanMass,previousAt.eq_2,if_neg h1,drift]
  rw [sum_Ico_succ_top h2]
  omega

theorem span_accum (S : Finset ℕ) {b t : ℕ} (ht : b < t) :
    (∑ j ∈ Ico (b+1) t, if selectAt S j then spanMass S b j else 0) +
      spanMass S b t ≤ t-b+kept S b t := by
  induction t,ht using Nat.le_induction with
  | base =>
    simp [spanMass,previousAt_base S (show b.succ ≤ b+1 from le_rfl),drift,kept]
  | succ t ht ih =>
    rw [sum_Ico_succ_top (show b+1 ≤ t from ht),next_kept S ht]
    by_cases h : selectAt S t
    · rw [if_pos h,span_reset ht h]
      omega
    · rw [if_neg h,span_idle ht h]
      unfold selectAt at h
      by_cases hg : 1 < g t
      · have hn : t ∉ S := fun he => h ⟨he,hg⟩
        rw [if_pos ⟨hg,hn⟩];omega
      · rw [if_neg (fun hv => hg hv.1)];omega

theorem span_sum {S : Finset ℕ} {b n : ℕ} (hb : b < n) (hs : S ⊆ events b n) :
    ∑ j ∈ S, spanMass S b j ≤ T b n + kept S b n := by
  have he : (Ico (b+1) n).filter (selectAt S) = S := by
    ext i
    rw [mem_filter,mem_Ico,selectAt]
    exact ⟨fun h => h.2.1,fun h => ⟨(mem_events.mp (hs h)).1,h,(mem_events.mp (hs h)).2⟩⟩
  have hu := span_accum S hb
  rw [←sum_filter,he] at hu
  have := span_pos (S:=S) hb
  unfold T;omega
end ZeroSpacing
