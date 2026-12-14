import Motion
namespace FourSquareRefinement.Frame

lemma plusSmall (p : Frame) (h : p.posF = 0) (hs : 0 ≤ p.s) (ht : p.t ≤ 0)
    (hm : ∀ j : Change, p.s.natAbs ≤ (p.change j).s.natAbs) :
    p.a = 0 ∧ p.d = 0 ∧ p.s = -p.t := by
  unfold posF at h
  have ht' : -p.t ≤ p.s := by
    by_contra! hh
    nlinarith [sq_nonneg p.a,sq_nonneg p.d]
  let u := p.s+p.t
  have hu : 0 ≤ u := by unfold u; omega
  have hus : u ≤ p.s := by unfold u; omega
  have he : p.a^2 + 6*p.d^2 = 4*p.s*u - 2*u^2 := by
    unfold u
    linear_combination h
  have hb : 3*|p.d| ≤ p.s := by
    have h₁ : 3*p.d ≤ 2*p.s := by nlinarith [sq_nonneg p.a,sq_nonneg p.t]
    have h₂ : -3*p.d ≤ 2*p.s := by nlinarith [sq_nonneg p.a,sq_nonneg p.t]
    have h₃ := hm .plus
    have h₄ := hm .minus
    simp only [change] at h₃ h₄
    rw [← Int.natCast_natAbs]
    omega
  have ha : |p.a| ≤ u := by
    have h₁ : p.a ≤ p.s+u := by
      nlinarith [sq_nonneg (p.s-u),sq_nonneg p.d]
    have h₂ : -p.a ≤ p.s+u := by
      nlinarith [sq_nonneg (p.s-u),sq_nonneg p.d]
    have h₃ := hm (.shear 1)
    have h₄ := hm (.shear (-1))
    norm_num [change] at h₃ h₄
    rw [← Int.natCast_natAbs]; unfold u at *
    omega
  have hd : |p.d| ≤ u := by
    have h₁ : 6*p.d ≤ p.s+6*u := by
      nlinarith [sq_nonneg (p.s-6*u),sq_nonneg p.a,sq_nonneg u]
    have h₂ : -6*p.d ≤ p.s+6*u := by
      nlinarith [sq_nonneg (p.s-6*u),sq_nonneg p.a,sq_nonneg u]
    have h₃ := hm (.drift 1)
    have h₄ := hm (.drift (-1))
    norm_num [change] at h₃ h₄
    rw [← Int.natCast_natAbs]; unfold u at *
    omega
  have ha' : p.a^2 ≤ u^2 := by rw [← sq_abs p.a]; gcongr
  have hz : u=0 := by
    by_contra hz
    rcases le_total (3*u) p.s with h'|h'
    · have hd' : p.d^2 ≤ u^2 := by rw [← sq_abs p.d]; gcongr
      nlinarith [sq_pos_of_ne_zero hz]
    · have hd' : (3*|p.d|)^2 ≤ p.s^2 := by gcongr
      rw [mul_pow,sq_abs] at hd'
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hus),
        sq_pos_of_ne_zero hz]
  simp only [← Int.natCast_natAbs] at ha hd
  unfold u at *
  omega


lemma plusAlign (p : Frame) (h : p.posF = 0) (hn : p.NZ) :
    ∃ w : List Change, let q := p.walk w
                      q.a = 0 ∧ q.d = 0 ∧ q.s = q.t ∧ q.s ≠ 0 := by
  obtain ⟨w,hw⟩ := minWord (fun w => (p.walk w).s.natAbs)
  have norm : ∃ l : List Change, 0 ≤ (p.walk l).s ∧ (p.walk l).t ≤ 0 ∧
      (p.walk l).s.natAbs = (p.walk w).s.natAbs := by
    rcases le_total 0 (p.walk w).s with hs|hs <;>
      rcases le_total (p.walk w).t 0 with ht|ht
    · exact ⟨w,hs,ht,rfl⟩
    · exact ⟨w ++ [.negT],by rw [walkAppend]; exact ⟨hs,neg_nonpos.mpr ht,rfl⟩⟩
    · exact ⟨w ++ [.negS],by rw [walkAppend]; simp only [walk,change]; omega⟩
    · exact ⟨w ++ [.negS,.negT],by rw [walkAppend]; simp only [walk,change]; omega⟩
  obtain ⟨l,hs,ht,hml⟩ := norm
  have hm (j : Change) : (p.walk l).s.natAbs ≤ ((p.walk l).change j).s.natAbs := by
    have hw' := hw (l ++ [j])
    rw [walkAppend] at hw'
    exact hml.trans_le hw'
  obtain ⟨ha,hd,he⟩ := plusSmall (p.walk l) ((walkF p l).trans h) hs ht hm
  have hne := walkNZ hn l
  unfold NZ at hne
  refine ⟨l ++ [.negT],?_⟩
  rw [walkAppend]
  simp only [walk,change]
  omega

def posStart (a d k : ℤ) : Frame := ⟨a,k,d,k⟩

theorem plusLine (p : Frame) {r s : ℤ} (h : p.posF = r^2+6*s^2) :
    ∃ a b k : ℤ, ∃ w : List Change, p.posF = a^2+6*b^2 ∧ (posStart a b k).walk w = p := by
  obtain ⟨v,hv,hf,hp⟩ := plusWitness p h
  obtain ⟨w,hw⟩ := plusAlign v hf hv
  let q := p.walk w
  let u := v.walk w
  have ho : q.plusDot u = 0 := (walkDot p v w).trans hp
  change u.a = 0 ∧ u.d = 0 ∧ u.s = u.t ∧ u.s ≠ 0 at hw
  have he : q.s = q.t := by
    apply mul_left_cancel₀ hw.2.2.2
    unfold plusDot at ho
    rw [hw.1,hw.2.1,← hw.2.2.1] at ho
    linarith
  have hq : posStart q.a q.d q.s = q := by
    exact congrArg (fun t => Frame.mk q.a q.s q.d t) he
  refine ⟨q.a,q.d,q.s,w.reverse.map revChange,?_,?_⟩
  · rw [← walkF p w]
    change q.posF = _
    unfold posF
    rw [he]
    ring
  rw [hq]
  exact walkInverse p w

end FourSquareRefinement.Frame
