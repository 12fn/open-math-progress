import StretchLog
open Finset
namespace ZeroSpacing.Word

variable {l u v z : List ℕ} {c m t r L W A R B U : ℕ} {S : Finset ℕ}

def segmentOf (u l : List ℕ) : Prop := ∃ a b, l = a ++ u ++ b

theorem segmentOf.self (l : List ℕ) : segmentOf l l := ⟨[],[],by simp⟩
theorem segmentOf.left (u v : List ℕ) : segmentOf u (u++v) := ⟨[],v,by simp⟩
theorem segmentOf.right (u v : List ℕ) (t : ℕ) : segmentOf v (u++t::v) :=
  ⟨u++[t],[],by simp⟩
theorem segmentOf.trans (h : segmentOf u v) (hh : segmentOf v l) : segmentOf u l := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨x,y,rfl⟩ := hh
  exact ⟨x++a,b++y,by simp⟩
theorem segmentOf.subset (h : segmentOf u l) : u ⊆ l := by
  obtain ⟨a,b,rfl⟩ := h
  intro x hx
  simp [hx]

def smallOffsets (S : Finset ℕ) (m : ℕ) (l : List ℕ) : Prop :=
  ∀ u, segmentOf u l → (∀ t ∈ u, t ∉ S) → distance u < m

theorem smallOffsets.inside (h : smallOffsets S m l) (hv : segmentOf v l) :
    smallOffsets S m v := fun u hu => h u (hu.trans hv)

theorem first_large (h : Word c l) (hs : smallOffsets S m l) :
    distance l < m ∨ ∃ d t v, d < m ∧ d ≠ 1 ∧ t ∈ S ∧
      distance l = d+(t-1)+distance v ∧ v.length < l.length ∧ segmentOf v l ∧
      Word (c+10*d) (t::v) := by
  by_cases he : ∃ t ∈ l, t ∈ S
  · obtain ⟨u,t,v,hu,ht,hl⟩ : ∃ u t v, (∀ r ∈ u, r ∉ S) ∧ t ∈ S ∧ l=u++t::v := by
      clear h hs
      induction l with
      | nil => simp at he
      | cons x l ih =>
        by_cases hx : x ∉ S
        · obtain ⟨u,t,v,hu,ht,hl⟩ := ih (by simpa [hx] using he)
          refine ⟨x::u,t,v,?_,ht,by rw [hl]; rfl⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl|hr
          · exact hx
          · exact hu _ hr
        · exact ⟨[],x,l,by simp,not_not.mp hx,rfl⟩
    subst l
    obtain ⟨h1,h2⟩ := h.split
    exact .inr ⟨distance u,t,v,hs u (segmentOf.left _ _) hu,h1.not_one,ht,
      by simp [distance,add_assoc],by simp; omega,segmentOf.right _ _ _,h2⟩
  · exact .inl (hs l (segmentOf.self l) (fun t ht h' => he ⟨t,ht,h'⟩))


theorem segment_after (h : Word c l)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t)
    (hr : r ∈ S) (hc : 10 ≤ c) (hp : r.Coprime 10) (hd : r ∣ c) :
    distance l ≤ m + paid S m c (distance l) := by
  induction len : l.length using Nat.strong_induction_on generalizing l c r with
  | h len ih =>
    rcases h.first_large hs with hu | ⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
    · omega
    have hd' := hw.previous_dvd
    cases hw with
    | link ht hc' ht' hp' hv =>
      have he : place r t d c := ⟨hc,hd,ht',h2,hp⟩
      have hh := ih v.length (by omega) hv (hs.inside h6) h3
        (by omega) hp' hd' rfl
      have ha : 2*t ≤ paid S m c (d+(t-1)) :=
        (income_ge hr h3 h1 he).trans (single_le_sum (f := income S m)
          (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,by omega⟩))
      have := hs' t h3
      rw [h4,paid_split,Nat.mul_add 10 d,← add_assoc c]
      omega


theorem segment_total (h : Word c l)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t ∧ t ≤ R) :
    distance l ≤ 2*m+R+paid S m c (distance l) := by
  rcases h.first_large hs with hu|⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
  · omega
  have hd' := hw.previous_dvd
  cases hw with
  | link ht hc ht' hp hv =>
    have hh := hv.segment_after (hs.inside h6) (fun y hy => (hs' y hy).1) h3
      (by omega) hp hd'
    have := hs' t h3
    rw [h4,paid_split,Nat.mul_add 10 d,← add_assoc c]
    omega

theorem segment_separation (h : Word c l) (hm : 0 < m)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U)
    (ha : 40*S.card^2*m ≤ U) :
    distance l ≤ 2*(2*m+R+2*S.card^2*m*R) := by
  have hb := h.segment_total hs (fun t ht => ⟨hu.trans (hs' t ht).1,(hs' t ht).2⟩)
  have hh := efficient_paid m c (distance l) (hm.trans_le hu) hs'
  apply Nat.le_of_mul_le_mul_left _ (hm.trans_le hu)
  linarith only [Nat.mul_le_mul_left U hb,hh,Nat.mul_le_mul_right (distance l) ha]


end ZeroSpacing.Word

