import SmallDir
namespace FourSquareRefinement.Sieve
variable {p : ℕ} [Fact p.Prime]
lemma factor {m : ℕ} (h : ¬IsSquare (m:ZMod p)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ ¬IsSquare (q:ZMod p) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm : 1 < m := by
      by_contra! hl
      interval_cases m <;> apply h
      · exact ⟨0,by simp⟩
      · exact ⟨1,by simp⟩
    have hp := Nat.minFac_prime hm.ne'
    obtain ⟨k,hk⟩ := Nat.minFac_dvd m
    by_cases he : IsSquare (m.minFac:ZMod p)
    · have hl : k < m := by nlinarith [hp.two_le]
      have hn : ¬IsSquare (k:ZMod p) := by
        intro h'
        apply h
        have hmk := he.mul h'
        rw [hk,Nat.cast_mul]
        exact hmk
      obtain ⟨q,hq,hq',hns⟩ := ih k hl hn
      exact ⟨q,hq,dvd_trans hq' (by rw [hk]; exact dvd_mul_left _ _),hns⟩
    exact ⟨_,hp,Nat.minFac_dvd m,he⟩

def Eligible (p q : ℕ) : Prop :=
  q.Prime ∧ IsSquare (-1:ZMod q) ∧ ¬IsSquare (q:ZMod p)

lemma inert {q : ℕ} [Fact q.Prime] {x y : ℤ} (hq : ¬IsSquare (-1:ZMod q))
    (hd : (q:ℤ) ∣ x^2+y^2) : (q:ℤ) ∣ x ∧ (q:ℤ) ∣ y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hy : (y:ZMod q)=0 := by
    by_contra h
    apply hq
    refine ⟨(x:ZMod q)/y,?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 h)]
    linear_combination -hd
  rw [hy] at hd
  simp at hd
  exact ⟨hd,hy⟩

lemma normFactor (x y : ℤ) (h : ¬IsSquare ((x^2+y^2:ℤ):ZMod p)) :
    ∃ q : ℕ, Eligible p q ∧ (q:ℤ) ∣ x^2+y^2 := by
  have hp : 0<x^2+y^2 := by
    by_contra! hl
    have hz : x^2+y^2=0 := le_antisymm hl (by positivity)
    exact h ⟨0,by simp [hz]⟩
  obtain ⟨q,hq,hd,hs⟩ := factor (p:=p) (m:=(x^2+y^2).natAbs) (by
    rwa [← Int.cast_natCast,Int.natAbs_of_nonneg hp.le])
  have hd' : (q:ℤ) ∣ x^2+y^2 := Int.natCast_dvd.mpr hd
  by_cases he : IsSquare (-1:ZMod q)
  · exact ⟨q,⟨hq,he,hs⟩,hd'⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := inert he hd'
  have hm : x^2+y^2=(q:ℤ)^2*(a^2+b^2) := by rw [ha,hb]; ring
  have hns : ¬IsSquare ((a^2+b^2:ℤ):ZMod p) := by
    intro ht
    apply h
    rw [hm,Int.cast_mul,Int.cast_pow]
    exact (IsSquare.sq _).mul ht
  have hl : a^2+b^2<x^2+y^2 := by
    have hq' : (2:ℤ) ≤ q := by exact_mod_cast hq.two_le
    have ht : 0<a^2+b^2 := pos_of_mul_pos_right (hm ▸ hp) (sq_nonneg _)
    nlinarith [mul_pos (show 0 < (q:ℤ)^2-1 by nlinarith) ht]
  obtain ⟨r,hr,hr'⟩ := normFactor a b hns
  exact ⟨r,hr,by rw [hm]; exact dvd_mul_of_dvd_right hr' _⟩
termination_by (x^2+y^2).toNat
decreasing_by omega

end FourSquareRefinement.Sieve
