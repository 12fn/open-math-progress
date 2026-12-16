import PowerSum
namespace A270706.Pocket
open Finset Real Filter Smooth Average Curve
open scoped Topology
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open OMA.S_oeis_a270706

def listX (n X : ℕ) : Finset Witness :=
  (side 1 X).sigma fun x => positivePoints (shift n x).toNat

lemma actual {n X : ℕ} (hn : 3*X^4 ≤ n) {u : Witness} (hu : u ∈ listX n X) :
    ∃ t, Represents n t ∧ 1 ≤ t.1 ∧ t.1 ≤ X ∧ encode t = u := by
  have hs : side 1 X ⊆ center X := subset_union_left
  obtain ⟨hx,hp⟩ := mem_sigma.mp hu
  obtain ⟨t,ht,rfl⟩ := encode_onto (n:=n) (u:=u)
    (mem_sigma.mpr ⟨center_active hn (hs hx),hp⟩)
  obtain ⟨i,hi,he⟩ := (loc_mem (Or.inl rfl) _ _).mp hx
  simp [loc,encode] at he
  have := mem_range.mp hi
  exact ⟨t,ht,by omega,by omega,rfl⟩

lemma enough {n X : ℕ} (hn : 3*X^4 ≤ n) (h : 1 < (listX n X).card) :
    ∃ t w, Represents n t ∧ Represents n w ∧ t ≠ w ∧
       1 ≤ t.1 ∧ t.1 ≤ X ∧ 1 ≤ w.1 ∧ w.1 ≤ X := by
  obtain ⟨u,v,hu,hv,hne⟩ := one_lt_card_iff.mp h
  obtain ⟨t,ht,h1,h2,rfl⟩ := actual hn hu
  obtain ⟨w,hw,h3,h4,rfl⟩ := actual hn hv
  exact ⟨t,w,ht,hw,fun e => hne (congrArg encode e),h1,h2,h3,h4⟩

lemma half_list {n X L : ℕ} (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L) :
    half n X ≤ (listX n X).card + Smooth.loss X L := by
  have hs : side 1 X ⊆ center X := subset_union_left
  have he : 2*((listX n X).card:ℤ) =
      ∑ x ∈ side 1 X, (total (shift n x).toNat - axisCount (shift n x).toNat) := by
    rw [listX,card_sigma,Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro x hx
    have := (mem_filter.mp (center_active hn (hs hx))).2.2
    have := shift_mod n x
    exact positive_card (by omega)
  have ha : ∑ x ∈ side 1 X, axisCount (shift n x).toNat ≤ 6*((X/L:ℕ)+1:ℤ) := by
    apply le_trans _ (center_axis hn hl hL)
    apply sum_le_sum_of_subset_of_nonneg hs
    intro x _ _
    unfold axisCount
    split <;> norm_num
  rw [sum_sub_distrib] at he
  have hb : ∑ x ∈ side 1 X, total (shift n x).toNat ≤
      2*((listX n X).card:ℤ) + 6*((X/L:ℕ)+1:ℤ) := by linarith
  have hb' := Int.cast_le (R := ℝ) |>.mpr hb
  rw [side,pointsIn_sum] at hb'
  simp only [start,if_true,zero_add,Int.cast_sum,Int.cast_add, Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat,Int.cast_one] at hb'
  unfold half Smooth.loss remN
  linarith


theorem short_bound {E : Finset ℕ} {D X L K B : ℕ} {u : Finset ℕ}
    (h : ∀ n ∈ E, window n X D) (hn : ∀ n ∈ E, 3*X^4 ≤ n)
    (hl : 10*L^6 ≤ X) (hL : 0 < L) (hx : X ≤ D) (hS : Scope B X)
    (hu : Icc 1 B ⊆ u) (hv : u ⊆ Icc 1 K) (hk : 2 ≤ K) (hK : K ≤ D)
    {g : ℝ} (hg : 0 < g) (hf : ∀ n ∈ E, ((listX n X).card:ℝ) ≤ g)
    (hm : ∀ n ∈ E, 2*g + debit X L K ≤ X*lead D u n) :
    E.card*g^2 ≤ 960^2 * capacity D X B := by
  have hb : 0 < B := by have := hS.hb;omega
  have hc := capacity_pos (show 0 < D by omega) X hS.hb
  rcases E.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,zero_mul]; positivity
  have he' : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr he
  have hh := gap h hx hb hS hu hv hk hK
  have hp := sum_le_sum (s := E) (f := fun _ => g + 3840*K*penalty K)
    (g := fun n => |half n X - X*lead D u n|) (by
      intro n hn'
      have h₁ := hm n hn'
      unfold debit at h₁
      linarith [half_list (hn n hn') hl hL,hf n hn',neg_le_abs (half n X - X*lead D u n)])
  rw [sum_const,nsmul_eq_mul] at hp
  have hv' : E.card*g ≤ 960*Real.sqrt (capacity D X B*E.card) := by linarith
  have hs := pow_le_pow_left₀ (by positivity) hv' 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hs
  apply le_of_mul_le_mul_right _ he'
  linarith

end
end A270706.Pocket
