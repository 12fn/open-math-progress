import NormCount
import Unique
namespace A270706
open Finset
open OMA.S_oeis_a270706
noncomputable section

def rightHalf (m : ℕ) := (points m).filter fun t => 0 < t.1
def positivePoints (m : ℕ) := (rightHalf m).filter fun t => 0 < t.2
def axisCount (m : ℕ) : ℤ := if m.sqrt^2 = m then 1 else 0

lemma half_card {m : ℕ} (hm : m%8=1) : ((rightHalf m).card:ℤ) = total m := by
  have he : ((points m).filter fun t => ¬0 < t.1).card = (rightHalf m).card := by
    refine card_bij' (fun t _ => (-t.1,t.2)) (fun t _ => (-t.1,t.2)) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨ha,hb⟩ := mem_filter.mp ht
      have hh := mem_points.mp ha
      have he := (pair_parity (a := t.1) (b := t.2)
        (by change qform t % 8 = 1;rw [hh]; omega)).1
      exact mem_filter.mpr ⟨mem_points.mpr (by simpa [qform] using hh),by dsimp;omega⟩
    · intro t ht
      obtain ⟨ha,hb⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_points.mpr (by simpa [qform] using mem_points.mp ha),by dsimp;omega⟩
    · intros; simp
    · intros; simp
  have hf := card_filter_add_card_filter_not (s := points m) (fun t : Point => 0 < t.1)
  rw [he] at hf
  change (rightHalf m).card + _ = _ at hf
  have := count_points (m := m) (by omega)
  omega

lemma axis_card {m : ℕ} (hm : 0 < m) :
    (((rightHalf m).filter fun t => t.2 = 0).card:ℤ) = axisCount m := by
  let s := (rightHalf m).filter fun t => t.2 = 0
  have he (t : Point) : t ∈ s ↔ 0 < t.1 ∧ t.1^2 = m ∧ t.2 = 0 := by
    simp only [s,rightHalf,mem_filter,mem_points,qform]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨h2,by simpa [h3] using h1,h3⟩
    · rintro ⟨h1,h2,h3⟩; exact ⟨⟨by simp [h3,h2],h1⟩,h3⟩
  change (s.card:ℤ) = _
  unfold axisCount
  split
  · rename_i h
    have hp : 0 < (m.sqrt:ℤ) := by exact_mod_cast Nat.sqrt_pos.mpr hm
    have h' : (m.sqrt:ℤ)^2 = m := by exact_mod_cast h
    have hs : s = {((m.sqrt:ℤ), (0:ℤ))} := by
      ext ⟨a,b⟩
      simp only [he,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨ha,hb,hc⟩
        exact ⟨by nlinarith,hc⟩
      · rintro ⟨rfl,rfl⟩; exact ⟨hp,h',rfl⟩
    simp [hs]
  · rename_i h
    have hs : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨h1,h2,_⟩ := (he t).mp ht
      have hh : t.1.toNat^2 = m := by
        exact_mod_cast (show (t.1.toNat:ℤ)^2 = m by rwa [Int.toNat_of_nonneg h1.le])
      have hs := congrArg Nat.sqrt hh
      rw [sq,Nat.sqrt_eq] at hs
      exact h (by rwa [←hs])
    simp [hs]


theorem positive_card {m : ℕ} (hm : m%8 = 1) :
    2*((positivePoints m).card:ℤ) = total m - axisCount m := by
  have he : (((rightHalf m).filter fun t => t.2 ≠ 0).filter fun t => ¬0 < t.2).card =
      (positivePoints m).card := by
    refine card_bij' (fun t _ => (t.1,-t.2)) (fun t _ => (t.1,-t.2)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, rightHalf,mem_points,qform] at ht
      simp only [positivePoints,mem_filter,rightHalf,mem_points,qform,neg_sq]
      exact ⟨ht.1.1,by omega⟩
    · intro t ht
      simp only [positivePoints,mem_filter,rightHalf,mem_points,qform] at ht
      simp only [rightHalf,mem_filter,mem_points,qform,neg_sq]
      exact ⟨⟨ht.1,by omega⟩,by omega⟩
    · intros; simp
    · intros; simp
  have hf := card_filter_add_card_filter_not (s := rightHalf m) (fun t => t.2 = 0)
  have hg := card_filter_add_card_filter_not (s := (rightHalf m).filter fun t => t.2 ≠ 0)
    (fun t => 0 < t.2)
  have hp : (((rightHalf m).filter fun t => t.2 ≠ 0).filter fun t => 0 < t.2) =
      positivePoints m := by
    ext t
    simp only [mem_filter,positivePoints]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,ne_of_gt h.2⟩,h.2⟩⟩
  rw [hp,he] at hg
  have ha := half_card hm
  have hb := axis_card (m := m) (by omega)
  change _ + ((rightHalf m).filter fun t => t.2 ≠ 0).card = _ at hf
  omega


def active (n : ℕ) : Finset ℤ :=
  (Icc (-(n:ℤ)-1) (n+1)).filter fun x => x ≠ 0 ∧ 0 < shift n x

def fibres (n : ℕ) := (active n).sigma fun x => positivePoints (shift n x).toNat

def score (n : ℕ) : ℤ :=
  ∑ x ∈ active n, (total (shift n x).toNat - axisCount (shift n x).toNat)

theorem score_eq (n : ℕ) : score n = 2*((fibres n).card:ℤ) := by
  rw [score,fibres,card_sigma,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨_,_,hh⟩ := mem_filter.mp hx
  have := shift_mod n x
  exact (positive_card (by omega)).symm

lemma triangle_nonneg (z : ℤ) : 0 ≤ triangular z := by
  have hh : 0 ≤ z*(z+1) := by
    rcases le_or_gt 0 z with h|h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  linarith [double_T z]

lemma rep_active {n : ℕ} {t : ℤ × ℤ × ℤ} (h : Represents n t) : t.1 ∈ active n := by
  have ⟨hx,hy,hz,he⟩ := h
  have hp : 0 < shift n t.1 := by
    rw [formula_of_rep h]
    nlinarith [sq_nonneg (2*t.2.2+1)]
  refine mem_filter.mpr ⟨mem_Icc.mpr ?_,hx,hp⟩
  by_cases h1 : t.1 = -1
  · omega
  have ht : 1 ≤ triangular t.1 := by
    have ht := double_T t.1
    have hh : t.1 ≤ -2 ∨ 1 ≤ t.1 := by omega
    rcases hh with h2|h2 <;> nlinarith
  have hl : t.1^2 ≤ (n:ℤ) := by
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg t.1),triangle_nonneg t.2.2,
      sq_nonneg t.2.1]
  constructor <;> nlinarith [sq_nonneg (n:ℤ)]


abbrev Witness := (_ : ℤ) × Point
def encode (t : ℤ × ℤ × ℤ) : Witness := ⟨t.1,2*t.2.2+1,2*t.2.1⟩

lemma encode_injective : Function.Injective encode := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ ht
  simp [encode] at ht
  simp
  omega

lemma encode_mem {n : ℕ} {t : ℤ × ℤ × ℤ} (h : Represents n t) :
    encode t ∈ fibres n := by
  have he := formula_of_rep h
  have ha := rep_active h
  have hh := (mem_filter.mp ha).2.2
  have hb := h.2.1
  have hc := h.2.2.1
  simp only [encode,fibres,mem_sigma,positivePoints,rightHalf,mem_filter,
    mem_points,qform,Int.toNat_of_nonneg hh.le]
  exact ⟨ha,⟨he.symm,by omega⟩,by omega⟩

lemma encode_onto {n : ℕ} {u : Witness} (hu : u ∈ fibres n) :
    ∃ t, Represents n t ∧ encode t = u := by
  obtain ⟨x,a,b⟩ := u
  simp only [fibres,mem_sigma,positivePoints,rightHalf,mem_filter,mem_points,qform] at hu
  obtain ⟨hx,⟨he,ha⟩,hb⟩ := hu
  obtain ⟨_,hx0,hx1⟩ := mem_filter.mp hx
  rw [Int.toNat_of_nonneg hx1.le] at he
  obtain ⟨t,ht,htx,hta⟩ := of_pair hx0 ha hb he.symm
  have hh := formula_of_rep ht
  rw [htx,hta,←he] at hh
  have htb : 2*t.2.1 = b := by nlinarith [ht.2.1]
  exact ⟨t,ht,by simp [encode,htx,hta,htb]⟩


theorem score_positive (n : ℕ) : 0 < score n ↔ ∃ t, Represents n t := by
  rw [score_eq,show 0 < 2*((fibres n).card:ℤ) ↔ 0 < (fibres n).card by omega,card_pos]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨t,ht,_⟩ := encode_onto hu
    exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨_,encode_mem ht⟩

theorem score_four (n : ℕ) : 4 ≤ score n ↔ DoubleRep n := by
  rw [score_eq,show 4 ≤ 2*((fibres n).card:ℤ) ↔ 1 < (fibres n).card by omega,one_lt_card_iff]
  constructor
  · rintro ⟨u,v,hu,hv,hn⟩
    obtain ⟨t,ht,rfl⟩ := encode_onto hu
    obtain ⟨w,hw,rfl⟩ := encode_onto hv
    exact ⟨t,w,ht,hw,fun h => hn (congrArg encode h)⟩
  · rintro ⟨t,w,ht,hw,hn⟩
    exact ⟨_,_,encode_mem ht,encode_mem hw,encode_injective.ne hn⟩

end
end A270706
#print axioms A270706.score_four
