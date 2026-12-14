import Motion
namespace FourSquareRefinement.Frame

def ht (p : Frame) := p.a.natAbs+p.s.natAbs

lemma minusSmall (p : Frame) (h : p.F = 0) (hn : p.NZ)
    (ht' : |p.t| ≤ |p.d|) (hm : ∀ j : Move, p.ht ≤ (p.step j).ht) :
    p.s = 0 ∧ |p.a| = 2*|p.d| ∧ |p.t| = |p.d| ∧ p.a ≠ 0 := by
  have h1 := hm .plus
  have h2 := hm .minus
  have h3 := hm .up
  have h4 := hm .down
  simp only [ht,step] at h1 h2 h3 h4
  have ha : 2*|p.d| ≤ |p.a| ∨ |p.a| ≤ |p.d| := by simp only [← Int.natCast_natAbs] at *; omega
  have hs : |p.d| ≤ |p.s| ∨ 3*|p.s| ≤ |p.d| := by simp only [← Int.natCast_natAbs] at *; omega
  clear h1 h2 h3 h4 hm
  have he : |p.a|^2+6*|p.s|^2 = 2*|p.d|^2+2*|p.t|^2 := by
    simp only [sq_abs]; unfold F at h; linarith
  have htd : |p.t|^2 ≤ |p.d|^2 := by gcongr
  have hd : |p.d| ≠ 0 := by
    intro hd
    have ht0 : |p.t| = 0 := by simp only [← Int.natCast_natAbs] at *; omega
    have h0 : |p.a|^2 + 6*|p.s|^2 = 0 := by rw [he,hd,ht0]; norm_num
    have ha0 : |p.a|=0 := by nlinarith [sq_nonneg |p.s|]
    have hs0 : |p.s|=0 := by nlinarith [sq_nonneg |p.a|]
    unfold NZ at hn; simp only [← Int.natCast_natAbs] at *; omega
  rcases ha with ha|ha
  · have hq : (2*|p.d|)^2 ≤ |p.a|^2 := by gcongr
    have hs0 : |p.s|=0 := by nlinarith
    have heq : |p.t|^2 = |p.d|^2 := by nlinarith
    have ht0 : |p.t| = |p.d| := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h|h <;> simp only [← Int.natCast_natAbs] at * <;> omega
    have heq' : |p.a|^2 = (2*|p.d|)^2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq' with h|h <;> simp only [← Int.natCast_natAbs] at * <;> omega
  have hq : |p.a|^2 ≤ |p.d|^2 := by gcongr
  rcases hs with hs|hs
  · have hq' : |p.d|^2 ≤ |p.s|^2 := by gcongr
    nlinarith [sq_pos_of_ne_zero hd,sq_nonneg |p.a|]
  · have hq' : (3*|p.s|)^2 ≤ |p.d|^2 := by gcongr
    nlinarith [sq_pos_of_ne_zero hd,sq_nonneg |p.t|]


lemma minusAlign (p : Frame) (h : p.F = 0) (hn : p.NZ) :
    ∃ w : List Move, let q := p.act w
                    q.s = 0 ∧ q.a = 2*q.d ∧ q.t = q.d ∧ q.d ≠ 0 := by
  obtain ⟨w,hw⟩ := minWord (fun w => (p.act w).ht)
  have first : ∃ l : List Move, |(p.act l).t| ≤ |(p.act l).d| ∧
      (p.act l).ht = (p.act w).ht := by
    rcases le_total |(p.act w).t| |(p.act w).d| with he|he
    · exact ⟨w,he,rfl⟩
    · refine ⟨w ++ [.exchange],?_,?_⟩ <;> rw [actAppend]
      · exact he
      · rfl
  obtain ⟨l,hl,hmin⟩ := first
  let q := p.act l
  have hm (j : Move) : q.ht ≤ (q.step j).ht := by
    have hw' := hw (l ++ [j])
    rw [actAppend] at hw'
    exact hmin.trans_le hw'
  obtain ⟨hs,ha,ht',hne⟩ := minusSmall q ((actF p l).trans h) (actNZ hn l) hl hm
  have ha' : q.a = 2*q.d ∨ q.a = -(2*q.d) := by
    rw [show 2*|q.d| = |2*q.d| by rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]] at ha
    exact abs_eq_abs.mp ha
  have ht'' := abs_eq_abs.mp ht'
  suffices ex : ∃ z : List Move, let y := q.act z
                                y.s = 0 ∧ y.a = 2*y.d ∧ y.t = y.d ∧ y.d ≠ 0 by
    obtain ⟨z,hz⟩ := ex
    exact ⟨l ++ z,by rw [actAppend]; exact hz⟩
  rcases ha' with ha'|ha' <;> rcases ht'' with ht''|ht''
  · exact ⟨[],by simp only [act]; omega⟩
  · exact ⟨[.exchange,.negate,.exchange],by simp only [act,step]; omega⟩
  · exact ⟨[.negate,.exchange,.negate],by simp only [act,step]; omega⟩
  · exact ⟨[.negate],by simp only [act,step]; omega⟩

def negStart (r s k : ℤ) : Frame := ⟨r+2*k,s,r+k,k⟩

theorem minusLine (p : Frame) {r s : ℤ} (h : p.F = 6*s^2-r^2) :
    ∃ a b k : ℤ, ∃ w : List Move, p.F = 6*b^2-a^2 ∧ (negStart a b k).act w = p := by
  obtain ⟨v,hv,hf,hp⟩ := minusWitness p h
  obtain ⟨w,hw⟩ := minusAlign v hf hv
  let q := p.act w
  let u := v.act w
  have ho : q.minusDot u = 0 := (actDot p v w).trans hp
  change u.s = 0 ∧ u.a = 2*u.d ∧ u.t = u.d ∧ u.d ≠ 0 at hw
  have he : q.a = q.d+q.t := by
    apply mul_left_cancel₀ hw.2.2.2
    unfold minusDot at ho
    rw [hw.1,hw.2.1,hw.2.2.1] at ho
    linarith
  have hq : negStart (q.d-q.t) q.s q.t = q := by
    change Frame.mk _ _ _ _ = _
    rw [show q.d-q.t+2*q.t = q.a by omega,show q.d-q.t+q.t=q.d by omega]
  refine ⟨q.d-q.t,q.s,q.t,w.reverse.map revStep,?_,?_⟩
  · rw [← actF p w]
    change q.F = _
    unfold F
    rw [he]
    ring
  rw [hq]
  exact actInverse p w

end FourSquareRefinement.Frame
