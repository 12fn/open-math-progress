import R2i
open OMA.S_oeis_a262954
namespace A262954

namespace DivSum

def marks (N : ℕ) := (Prod.mk true '' reps 2 N) ∪ (Prod.mk false '' oriented N)

def rows (m : ℕ) := {y : ℕ | ∃ t : ℕ, y*(y+1)/2 + t^2 = m ∨ y*(y+1)/2 + 8*t^2 = m}

def label (k : Bool × Pt) := (k.2.1.natAbs/2, decide (0 ≤ k.2.1),
  if k.2.2 = 0 then k.1 else decide (0 ≤ k.2.2))

theorem mark_true {N : ℕ} {z : Pt} : (true,z) ∈ marks N ↔ z ∈ reps 2 N := by
  simp [marks]

theorem mark_false {N : ℕ} {z : Pt} : (false,z) ∈ marks N ↔ z ∈ oriented N := by
  simp [marks]

theorem marks_size (N : ℕ) : (marks N).ncard = g 2 N + (oriented N).ncard := by
  have hd : Disjoint (Prod.mk true '' reps 2 N) (Prod.mk false '' oriented N) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,h⟩
    simp at h
  have hf : (oriented N).Finite := (reps_fin (by decide) _).subset fun _ h => h.1
  rw [marks,Set.ncard_union_eq hd ((reps_fin (by decide) N).image _) (hf.image _),
    Set.ncard_image_of_injective _ (by simp [Function.Injective]),
    Set.ncard_image_of_injective _ (by simp [Function.Injective])]
  rfl

theorem tri_sq (y : ℕ) : (2*y+1)^2 = 8*(y*(y+1)/2)+1 := by
  have h := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  nlinarith

theorem label_mem {m : ℕ} {k : Bool × Pt} (hk : k ∈ marks (8*m+1)) :
    (label k).1 ∈ rows m ∧ k.2.1.natAbs%2=1 := by
  rcases k with ⟨b,z⟩
  change z.1.natAbs/2 ∈ rows m ∧ z.1.natAbs%2=1
  have hu := square_cases z.1.natAbs
  have hv := square_cases z.2.natAbs
  have hh := tri_sq (z.1.natAbs/2)
  cases b
  · obtain ⟨hz,hz'⟩ := mark_false.mp hk
    have h := quad_nat hz
    obtain ⟨t,ht⟩ := (Int.natCast_dvd (m := 8)).mp hz'
    rw [ht,mul_pow,one_mul] at h
    norm_num at h
    rw [show 2*(z.1.natAbs/2)+1 = z.1.natAbs by omega] at hh
    exact ⟨⟨t,.inr (by omega)⟩,by omega⟩
  · have h := quad_nat (mark_true.mp hk)
    have h₂ : z.2.natAbs = 2*(z.2.natAbs/2) := by omega
    rw [h₂,mul_pow] at h
    norm_num at h
    rw [show 2*(z.1.natAbs/2)+1 = z.1.natAbs by omega] at hh
    exact ⟨⟨_,.inl (show _ + (z.2.natAbs/2)^2 = _ by omega)⟩,by omega⟩


theorem label_same {m c : ℕ} (hc : 0 < c) {z w : Pt} {b : Bool}
    (hz : z ∈ reps c m) (hw : w ∈ reps c m) (hu : z.1.natAbs=w.1.natAbs)
    (he : label (b,z) = label (b,w)) : z=w := by
  have hz' := quad_nat hz
  have hw' := quad_nat hw
  rw [hu] at hz'
  have h := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    (Nat.eq_of_mul_eq_mul_left hc (Nat.add_left_cancel (hz'.trans hw'.symm)))
  simp only [label,Prod.mk.injEq,decide_eq_decide] at he
  apply Prod.ext
  · omega
  · by_cases h₁ : z.2 = 0
    · omega
    have h₂ : w.2 ≠ 0 := by omega
    rw [if_neg h₁,if_neg h₂,decide_eq_decide] at he
    omega

theorem label_cross {m : ℕ} {z w : Pt}
    (hz : z ∈ reps 2 m) (hw : w ∈ reps 1 m) (hu : z.1.natAbs=w.1.natAbs)
    (he : label (true,z) = label (false,w)) : False := by
  have hz' := quad_nat hz
  have hw' := quad_nat hw
  rw [hu] at hz'
  have h₁ : w.2 = 0 := by
    by_contra hn
    apply sq_ne_eight (show 0 < 2*w.2.natAbs by omega) z.2.natAbs
    rw [mul_pow]
    norm_num
    omega
  rw [h₁] at hw'
  simp at hw'
  have h₂ : z.2 = 0 := by
    have hh : z.2.natAbs^2 = 0 := by omega
    simpa using hh
  simp [label,h₁,h₂] at he

theorem label_inj (m : ℕ) : Set.InjOn label (marks (8*m+1)) := by
  rintro ⟨a,z⟩ hz ⟨b,w⟩ hw he
  have h₁ : z.1.natAbs%2=1 := (label_mem hz).2
  have h₂ : w.1.natAbs%2=1 := (label_mem hw).2
  have h₃ : z.1.natAbs/2=w.1.natAbs/2 := congrArg Prod.fst he
  have hu : z.1.natAbs=w.1.natAbs := by omega
  cases a <;> cases b
  · exact congrArg (Prod.mk false) (label_same (by decide) (mark_false.mp hz).1
      (mark_false.mp hw).1 hu he)
  · exact (label_cross (mark_true.mp hw) (mark_false.mp hz).1 hu.symm he.symm).elim
  · exact (label_cross (mark_true.mp hz) (mark_false.mp hw).1 hu he).elim
  · exact congrArg (Prod.mk true) (label_same (by decide) (mark_true.mp hz) (mark_true.mp hw) hu he)


def plusminus (b : Bool) (u : ℕ) : ℤ := if b then u else -(u:ℤ)

theorem plusminus_spec (b : Bool) (u : ℕ) (hu : 0<u) :
    (plusminus b u).natAbs = u ∧ decide (0 ≤ plusminus b u) = b ∧ plusminus b u ≠ 0 := by
  cases b <;> simp [plusminus,hu.ne']

theorem quad_iff {c m : ℕ} {z : Pt} :
    z ∈ reps c m ↔ z.1.natAbs^2+c*z.2.natAbs^2=m := by
  refine ⟨quad_nat, fun h => ?_⟩
  zify at h
  rw [sq_abs,sq_abs] at h
  exact h

theorem label_hit {m y : ℕ} (hy : y ∈ rows m) (a b : Bool) :
    (y,a,b) ∈ label '' marks (8*m+1) := by
  obtain ⟨t,ht⟩ := hy
  obtain ⟨hu,hs,_⟩ := plusminus_spec a (2*y+1) (by omega)
  have he := tri_sq y
  have hdiv : (2*y+1)/2 = y := by omega
  by_cases h : t=0
  · subst t
    have h₀ : y*(y+1)/2=m := by simpa using ht
    refine ⟨(b,plusminus a (2*y+1),0),?_,by simp [label,hu,hdiv,hs]⟩
    cases b
    · apply mark_false.mpr
      exact ⟨quad_iff.mpr (by simp [hu,he,h₀]),dvd_zero _⟩
    · exact mark_true.mpr (quad_iff.mpr (by simp [hu,he,h₀]))
  rcases ht with ht|ht
  · obtain ⟨hv,hb,hz⟩ := plusminus_spec b (2*t) (by omega)
    refine ⟨(true,plusminus a (2*y+1),plusminus b (2*t)),mark_true.mpr (quad_iff.mpr ?_),
      by simp [label,hu,hdiv,hs,hz,hb]⟩
    simp only [hu,hv,he]
    nlinarith
  · obtain ⟨hv,hb,hz⟩ := plusminus_spec b (8*t) (by omega)
    refine ⟨(false,plusminus a (2*y+1),plusminus b (8*t)),mark_false.mpr ⟨quad_iff.mpr ?_,?_⟩,
      by simp [label,hu,hdiv,hs,hz,hb]⟩
    · simp only [hu,hv,he]
      nlinarith
    · exact (Int.natCast_dvd (m := 8)).mpr ⟨_,hv⟩

theorem rows_formula (m : ℕ) :
    2*sigma 2 (8*m+1) + ((oriented (8*m+1)).ncard:ℤ) = 4*((rows m).ncard:ℤ) := by
  have h : label '' marks (8*m+1) = rows m ×ˢ Set.univ := by
    ext ⟨y,a,b⟩
    constructor
    · rintro ⟨k,hk,he⟩
      rw [← he]
      exact ⟨(label_mem hk).1,Set.mem_univ _⟩
    · exact fun hy => label_hit hy.1 a b
  have hc := congrArg Set.ncard h
  rw [Set.InjOn.ncard_image (label_inj _),marks_size,Set.ncard_prod,Set.ncard_univ,
    Nat.card_eq_fintype_card,show Fintype.card (Bool × Bool) = 4 by decide] at hc
  have := twice_sigma (by omega : (8*m+1)%2=1)
  omega


open Finset

def atX (n x : ℕ) := {y | P n x y}

theorem atX_fin (n x : ℕ) : (atX n x).Finite := by
  exact Set.Finite.preimage (f := Prod.mk x) (Function.Injective.injOn
    (by simp [Function.Injective])) (finitePairs n)

theorem atX_card (n x : ℕ) :
    (atX n x).ncard = {p ∈ (finitePairs n).toFinset | p.1=x}.card := by
  have h : Prod.mk x '' atX n x = ↑{p ∈ (finitePairs n).toFinset | p.1=x} := by
    ext ⟨u,v⟩
    simp [atX,eq_comm,and_comm]
    grind
  rw [← Set.ncard_image_of_injective (atX n x) (show Function.Injective (Prod.mk x : ℕ → ℕ × ℕ)
    by simp [Function.Injective]),h,Set.ncard_coe_finset]

theorem sum_atX (n : ℕ) (s : Finset ℕ) : ∑ x ∈ s, (atX n x).ncard ≤ a n := by
  simp_rw [atX_card]
  rw [sum_card_fiberwise_eq_card_filter]
  apply (card_filter_le _ _).trans
  exact le_of_eq (Set.ncard_eq_toFinset_card _ _).symm

open scoped Classical in
theorem rows_atX {n x : ℕ} (hx : x^4 < n) :
    (rows (n-x^4)).ncard = (atX n x).ncard +
      (if 0 ∈ rows (n-x^4) then 1 else 0) := by
  have he : ∀ y, y ∈ atX n x ↔ 0 < y ∧ y ∈ rows (n-x^4) := by
    intro y
    simp only [atX,P,rows,Set.mem_ofPred_eq]
    apply and_congr_right
    intro _
    exact exists_congr fun z => by omega
  split
  · rename_i h
    have hh : rows (n-x^4) = insert 0 (atX n x) := by
      ext y
      rw [Set.mem_insert_iff,he]
      by_cases hy : y=0
      · simp [hy,h]
      · simp [hy,Nat.pos_of_ne_zero hy]
    rw [hh,Set.ncard_insert_of_notMem (by simp [he]) (atX_fin _ _)]
  · rename_i h
    have hh : rows (n-x^4) = atX n x := by
      ext y
      rw [he]
      exact ⟨fun hy => ⟨Nat.pos_of_ne_zero (by rintro rfl; contradiction),hy⟩,And.right⟩
    simp [hh]


theorem atX_lower {n x : ℕ} (hx : x^4 < n) :
    sigma 1 (res n x) + sigma 2 (res n x) ≤ 4*((atX n x).ncard:ℤ) +
      if n-x^4 = 8*((n-x^4)/8).sqrt^2 then 4 else 0 := by
  unfold res
  have hh := rows_formula (n-x^4)
  have hc := rows_atX hx
  have hs := oriented_sharp (by omega : (8*(n-x^4)+1)%8=1)
  rw [abs_le] at hs
  split
  · split at hc <;> omega
  · rename_i h
    split at hc
    · rename_i h₀
      obtain ⟨t,ht⟩ := h₀
      simp only [zero_mul,Nat.zero_div,zero_add] at ht
      rcases ht with ht|ht
      · have he : ((oriented (8*(n-x^4)+1)).ncard:ℤ)=2*sigma 1 (8*(n-x^4)+1) :=
          by rw [← ht]; exact oriented_full t
        have hpos : 0<t := by by_contra! h'; rw [show t=0 by omega] at ht; simp at ht; omega
        have hx' : 0 < (atX n x).ncard :=
          (Set.ncard_pos (atX_fin n x)).mpr (square_pair hpos (by omega))
        omega
      · exfalso
        apply h
        rw [← ht,Nat.mul_div_cancel_left _ (by decide),
          (Nat.eq_sqrt'.mpr ⟨le_rfl,Nat.pow_lt_pow_left (Nat.lt_succ_self t)
            (by decide)⟩ : t = (t^2).sqrt).symm]
    · omega

theorem atX_upper {n x : ℕ} (hx : x^4 < n) :
    4*((atX n x).ncard:ℤ) ≤ sigma 1 (res n x) + 3*sigma 2 (res n x) := by
  unfold res
  have hh := rows_formula (n-x^4)
  have hc := rows_atX hx
  have hs := oriented_sharp (by omega : (8*(n-x^4)+1)%8=1)
  rw [abs_le] at hs
  split at hc <;> omega


theorem mass_bound (n : ℕ) {s : Finset ℕ} (hs : ∀ x ∈ s, eligible n x) :
    (∑ x ∈ s, (sigma 1 (res n x) + sigma 2 (res n x))) ≤ 4*(a n:ℤ) := by
  have h : (∑ x ∈ s, (sigma 1 (res n x) + sigma 2 (res n x))) ≤
      ∑ x ∈ s, 4*((atX n x).ncard:ℤ) := by
    refine sum_le_sum fun x hx => ?_
    have hh := atX_lower (hs x hx).1
    rwa [if_neg ((hs x hx).2 _),add_zero] at hh
  rw [← mul_sum,← Nat.cast_sum] at h
  have := sum_atX n s
  omega

theorem score_bound (n : ℕ) {s : Finset ℕ} (hs : ∀ x ∈ s, eligible n x) :
    2*score n s + ∑ x ∈ s, middle (res n x) ≤ 2*(a n:ℤ) := by
  have h := mass_bound n hs
  have he (x : ℕ) : sigma 1 (res n x) + sigma 2 (res n x) =
      2*(2*low (res n x)+middle (res n x)) := by
    rw [sigma_both (by unfold res; omega),fold (by unfold res; omega)]
  simp_rw [he] at h
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  rw [score_eq (fun _ h => (hs _ h).1)]
  omega

theorem via_sharp {n : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, eligible n x)
    (he : 2 ≤ score n s) : GoalAt n := by
  by_contra h
  have h₁ := score_bound n hs
  have h₂ := middle_bound h (fun x hx => (hs x hx).1)
  exact h ⟨fun _ => by omega,fun _ => by omega⟩

theorem solve_sharp (hs : ∀ n : ℕ, 1000000 < n → 2 ≤ score n (pool n)) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  intro n hn
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  · exact via_sharp (fun _ h => pool_spec.mp h) (hs n h)

end DivSum
end A262954
