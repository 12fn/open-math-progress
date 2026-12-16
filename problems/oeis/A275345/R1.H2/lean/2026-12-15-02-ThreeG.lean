import RatioG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma compact_two {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) {j : ℕ} (hj : 1 ≤ j) :
    (1+((x+y-1 : ℕ) : ℝ)/j)*(1+1/(j : ℝ)) ≤ (1+(x : ℝ)/j)*(1+(y : ℝ)/j) := by
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hy' : 1 ≤ (y : ℝ) := by exact_mod_cast hy
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

lemma uncons_positive {s : Multiset ℕ} (hs : ∀ e ∈ s, 1 ≤ e) (hc : 1 ≤ s.card) :
    ∃ e r, s = e ::ₘ r ∧ 1 ≤ e ∧ ∀ i ∈ r, 1 ≤ i := by
  obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hc)
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem he
  exact ⟨e,r,rfl,hs e he,fun i hi => hs i (Multiset.mem_cons_of_mem hi)⟩

lemma sum_pos {s : Multiset ℕ} (hs : ∀ e ∈ s, 1 ≤ e) (hc : 1 ≤ s.card) :
    1 ≤ s.sum := by
  obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hc)
  exact (hs e he).trans (Multiset.le_sum_of_mem he)

lemma three_lower {s : Multiset ℕ} (hs : ∀ e ∈ s, 1 ≤ e) (hc : 3 ≤ s.card)
    {j : ℕ} (hj : 1 ≤ j) :
    (1+((s.sum-2 : ℕ) : ℝ)/j)*(1+1/(j : ℝ))^2 ≤ growth s j := by
  obtain ⟨x,s,rfl,hx,hxs⟩ := uncons_positive hs (by omega)
  rw [Multiset.card_cons] at hc
  obtain ⟨y,s,rfl,hy,hys⟩ := uncons_positive hxs (by omega)
  rw [Multiset.card_cons] at hc
  have hz := sum_pos hys (by omega)
  rw [Multiset.sum_cons, Multiset.sum_cons, growth_cons,growth_cons,
    show x+(y+s.sum)-2 = x+(y+s.sum-1)-1 by omega, sq, ← mul_assoc]
  have h1 := compact_two hx (show 1 ≤ y+s.sum-1 by omega) hj
  refine le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (compact_two hy hz hj).trans (mul_le_mul_of_nonneg_left (growth_min _ _) (by positivity))


variable {s t : Multiset ℕ} {a b k l : ℕ} {u : ℝ}

lemma MatchAt.two_parts (h : MatchAt (a ::ₘ s) t u) (hs : s.sum ≤ 2) :
    t.card = 2 := by
  have ht := h.flip.multi
  by_contra he
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  have hlow := three_lower h.ht (by omega) hj
  rw [← h.hd,Multiset.sum_cons] at hlow
  have hm := h.multi
  rw [Multiset.card_cons] at hm
  have hx := h.hs a (Multiset.mem_cons_self _ _)
  have hs' := sum_pos (s := s) (fun i hi => h.hs i (Multiset.mem_cons_of_mem hi)) (by omega)
  apply hgt.not_ge
  rw [growth_cons]
  refine (mul_le_mul_of_nonneg_left (growth_max s j) (by positivity)).trans (le_trans ?_ hlow)
  rcases show s.sum = 1 ∨ s.sum = 2 by omega with hr|hr
  · rw [hr,pow_one,show a+1-2 = a-1 by omega, Nat.cast_sub hx,Nat.cast_one]
    have ha : 1 ≤ (a : ℝ) := by exact_mod_cast hx
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (j : ℝ) by positivity)]
  · rw [hr,Nat.add_sub_cancel]

lemma growth_pair_compare (h : MatchAt ({a,k} : Multiset ℕ) {b,l} u) : b*l < a*k := by
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  have he : a+k = b+l := by simpa using h.hd
  have he' : (a : ℝ)+k = b+l := by exact_mod_cast he
  simp [growth] at hgt
  field_simp at hgt
  exact_mod_cast (show (b : ℝ)*l < a*k by linarith [congrArg (fun z : ℝ => z*j) he'])

lemma MatchAt.no_pairs (h : MatchAt s t u) (hs : s.card = 2) (ht : t.card = 2) : False := by
  obtain ⟨a,k,rfl⟩ := Multiset.card_eq_two.mp hs
  obtain ⟨b,l,rfl⟩ := Multiset.card_eq_two.mp ht
  exact (growth_pair_compare h).asymm (growth_pair_compare h.flip)

lemma MatchAt.two_tail (h : MatchAt (a ::ₘ s) t u) (hs : s.sum ≤ 2) :
    s = {1,1} ∧ ∃ b k, t = {b,k} ∧ k ≤ b := by
  have ht := h.two_parts hs
  have hm := h.multi
  have hn : (a ::ₘ s).card ≠ 2 := fun hc => h.no_pairs hc ht
  rw [Multiset.card_cons] at hm hn
  have hp : ∀ i ∈ s, 1 ≤ i := fun i hi => h.hs i (Multiset.mem_cons_of_mem hi)
  obtain ⟨x,s,rfl,hx,hxs⟩ := uncons_positive hp (by omega)
  rw [Multiset.card_cons] at hm hn
  obtain ⟨y,s,rfl,hy,hys⟩ := uncons_positive hxs (by omega)
  rw [Multiset.sum_cons, Multiset.sum_cons] at hs
  have h0 : s = 0 := by
    by_contra hn
    have := sum_pos hys (Multiset.card_pos.mpr hn)
    omega
  obtain rfl : x = 1 := by omega
  obtain rfl : y = 1 := by omega
  refine ⟨by rw [h0]; rfl,?_⟩
  obtain ⟨b,k,rfl⟩ := Multiset.card_eq_two.mp ht
  rcases le_total k b with hl|hl
  · exact ⟨b,k,rfl,hl⟩
  · exact ⟨k,b,Multiset.pair_comm _ _,hl⟩


lemma MatchAt.crossing_pair (h : MatchAt ({a,1,1} : Multiset ℕ) {b,k} u) (hk : k ≤ b) :
    a+2=b+k ∧ 3 ≤ k ∧ (k=3 ∨ k=4 ∧ b ≤ 6) := by
  have he : a+2 = b+k := by simpa using h.hd
  have he' : (a : ℝ)+2 = b+k := by exact_mod_cast he
  have hlow : 2*a+1 < b*k := by
    obtain ⟨j,hj,hgt⟩ := h.flip.growth_cross
    simp [growth] at hgt
    field_simp at hgt
    have ha : 0 ≤ (a : ℝ) := by positivity
    have hj' : 0 < (j : ℝ) := by positivity
    have ht : (2*(a : ℝ)+1)*j < (b : ℝ)*k*j := by
      linarith [congrArg (fun z : ℝ => z*j^2) he']
    exact_mod_cast (lt_of_mul_lt_mul_right ht hj'.le)
  have hhigh : b*k < 3*a+1 := by
    obtain ⟨j,hj,hgt⟩ := h.growth_cross
    simp [growth] at hgt
    field_simp at hgt
    have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have ht : (b : ℝ)*k*j < (3*(a : ℝ)+1)*j := by
      linarith [congrArg (fun z : ℝ => z*j^2) he',
        mul_le_mul_of_nonneg_left hj' (show 0 ≤ (a : ℝ) by positivity)]
    exact_mod_cast (lt_of_mul_lt_mul_right ht (by positivity))
  have hk' := h.ht k (by simp)
  have h3 : 3 ≤ k := by
    by_contra! hg
    interval_cases k <;> omega
  refine ⟨he,h3,?_⟩
  rcases h3.eq_or_lt with h3|h3
  · exact Or.inl h3.symm
  right
  have hl : k ≤ 4 := by
    by_contra! h5
    nlinarith [Nat.mul_le_mul (show 5 ≤ b by omega) h5,
      Nat.mul_le_mul (show 5 ≤ b by omega) (show 0 ≤ k-5 by omega),
      Nat.sub_add_cancel h5]
  obtain rfl : k = 4 := by omega
  exact ⟨rfl,by omega⟩

end
end Granvik
