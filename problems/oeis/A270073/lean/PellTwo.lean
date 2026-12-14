import RootBase
namespace FourSquareRefinement.Seven

lemma centerSigned (a b : ℤ) (ha : a≠0) :
    ∃ k : ℤ, -|a| ≤ 2*(b-a*k) ∧ 2*(b-a*k) ≤ |a| := by
  obtain ⟨k,hk,hk'⟩ := center |a| b (abs_pos.mpr ha)
  rcases le_total 0 a with h|h
  · exact ⟨k,by rw [abs_of_nonneg h] at *; exact ⟨hk,hk'⟩⟩
  · exact ⟨-k,by rw [abs_of_nonpos h] at *; rw [mul_neg]; simp only [neg_mul] at *; exact ⟨hk,hk'⟩⟩

lemma pellReduce (a b c u v : ℤ) (ha : a≠0) (hd : a*c=b^2-2) :
    ∃ x y : ℤ, a*u^2+2*b*u*v+c*v^2 = 2*x^2-y^2 := by
  obtain ⟨k,hk,hk'⟩ := centerSigned a b ha
  let r := b-a*k
  let s := c-2*b*k+a*k^2
  have hs : a*s = r^2-2 := by unfold r s; linear_combination hd
  have ht : a*u^2+2*b*u*v+c*v^2 = a*(u+k*v)^2+2*r*(u+k*v)*v+s*v^2 := by
    unfold r s
    ring
  rw [ht]
  change -|a| ≤ 2*r at hk
  change 2*r ≤ |a| at hk'
  by_cases h : |a|=1
  · have hr : r=0 := by omega
    rw [hr] at hs ⊢
    rcases abs_eq_abs.mp (show |a|=|(1:ℤ)| by simpa using h) with ha'|ha'
    · have he : s= -2 := by rw [ha'] at hs; linarith
      exact ⟨u+k*v+v,u+k*v+2*v,by rw [ha',he]; ring⟩
    · have he : s=2 := by rw [ha'] at hs; linarith
      exact ⟨v,u+k*v,by rw [ha',he]; ring⟩
  have h₁ : 2 ≤ |a| := by have := abs_pos.mpr ha; omega
  have h₂ : 4*r^2 ≤ |a|^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]
  have hs' : s≠0 := by
    intro hz
    rw [hz] at hs
    rcases lt_or_ge r (-1) with hh|hh
    · nlinarith
    rcases lt_or_ge 1 r with hh|hh <;> nlinarith
  have hl : |s| < |a| := by
    apply lt_of_mul_lt_mul_left _ (abs_nonneg a)
    rw [← abs_mul,hs,abs_lt]
    constructor <;> nlinarith [sq_nonneg r]
  obtain ⟨x,y,he⟩ := pellReduce s r a v (u+k*v) hs' (by rw [mul_comm,hs])
  exact ⟨x,y,by rw [← he]; ring⟩
termination_by a.natAbs
decreasing_by
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hl
  omega

lemma pellTwo {n : ℕ} (hn : 0<n) (hr : IsSquare (2:ZMod n)) :
    ∃ x y : ℤ, 0 < x ∧ (n:ℤ)=2*x^2-y^2 := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,hr⟩ := hr
  have hd : (n:ℤ) ∣ (r.val:ℤ)^2-2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,sq,← hr,sub_self]
  obtain ⟨c,hc⟩ := hd
  obtain ⟨x,y,he⟩ := pellReduce n r.val c 1 0 (by omega) hc.symm
  simp only [one_pow,mul_one,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at he
  have hx : x≠0 := by
    intro hz
    rw [hz] at he
    nlinarith [show 0 < (n:ℤ) by omega,sq_nonneg y]
  exact ⟨|x|,y,abs_pos.mpr hx,by rwa [sq_abs]⟩

end FourSquareRefinement.Seven
