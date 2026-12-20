import Uniform

namespace Cup.Large

/-! A square-root choice of level above the second cutoff. The slack in w
allows a simpler bound than a logarithmic level. -/

lemma growth (n : ℕ) (hn : 32 ≤ n) : 16000*(n+1)*(n+1) ≤ 2^(n-4) := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [show n+1-4=n-4+1 by omega,pow_succ]
    nlinarith

lemma big_bounds {w L s : ℕ} (hw : 2^46 ≤ w)
    (e : L = w.sqrt / 10) (hs : 3 ≤ s) (hl : 2*s ≤ L) :
    32770 ≤ L ∧ 100*L*L ≤ w ∧ 30*w*w ≤ mass L ∧
    40*w*(15*2^(s-3)) ≤ mass L := by
  have hsq := Nat.sqrt_le w
  have hu : w < (w.sqrt+1)*(w.sqrt+1) := Nat.lt_succ_sqrt w
  have h1 : 327700 ≤ w.sqrt := by
    by_contra! hn
    have he := Nat.mul_le_mul (show w.sqrt+1 ≤ 327700 by omega) (show w.sqrt+1 ≤ 327700 by omega)
    omega
  have h2 : 100*L*L ≤ w := by
    have h := Nat.mul_le_mul (show 10*L ≤ w.sqrt by omega) (show 10*L ≤ w.sqrt by omega)
    nlinarith only [hsq,h]
  have he : 40*w ≤ 2^(L/2-4) := by
    have b : w.sqrt+1 ≤ 20*(L/2+1) := by omega
    have c := Nat.mul_le_mul b b
    nlinarith only [c,hu,growth (L/2) (by omega)]
  refine ⟨by omega,h2,?_,?_⟩
  · have b := Nat.mul_le_mul he he
    rw [← pow_add] at b
    have f := Nat.pow_le_pow_right (by decide : 0 < 2) (show L/2-4+(L/2-4) ≤ L-4 by omega)
    unfold mass
    nlinarith only [b,f,Nat.zero_le (w*w)]
  · have b := Nat.mul_le_mul_right (15*2^(s-3)) he
    rw [mul_left_comm (2^_) 15,← pow_add] at b
    exact b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Explicit level for the uniform construction. -/
def level (w : ℕ) := if w < 2^20 then 45 else if w < 2^46 then 100 else w.sqrt / 10

lemma small45 {w : ℕ} (h : 65536 ≤ w) (hw : w < 2^20)
    (d0 : Rich 90 12 5) (d1 : Rich 89 12 5) : Resources w 45 12 5 := by
  have b := Nat.mul_le_mul (show w ≤ 2^20 by omega) (show w ≤ 2^20 by omega)
  refine ⟨h,by omega,by decide,?_,?_,by omega,by omega,d0,d1⟩
  · rw [mul_assoc]; unfold mass; omega
  · unfold mass; norm_num; omega

lemma small100 {w : ℕ} (h : 2^20 ≤ w) (hw : w < 2^46)
    (d0 : Rich 200 14 10) (d1 : Rich 199 14 10) : Resources w 100 14 10 := by
  have b := Nat.mul_le_mul (show w ≤ 2^46 by omega) (show w ≤ 2^46 by omega)
  refine ⟨by omega,by omega,by decide,?_,?_,by omega,by omega,d0,d1⟩
  · rw [mul_assoc]; unfold mass; omega
  · unfold mass; norm_num; omega

theorem tower {w : ℕ} (hw : 2^46 ≤ w)
    (ih : ∀ v, 65536 ≤ v → v < w → 4*level v ≤ v ∧ Balanced v (level v)) :
    ∃ s F, Resources w (level w) s F := by
  let L := level w
  have leq : L = w.sqrt / 10 := by simp only [L,level,if_neg (show ¬ w < 2^20 by omega),if_neg (not_lt.mpr hw)]
  have hL : 32770 ≤ L := by
    have e : w < (w.sqrt+1)*(w.sqrt+1) := Nat.lt_succ_sqrt w
    by_contra! hn
    have b : w.sqrt+1 ≤ 327700 := by omega
    have := Nat.mul_le_mul b b
    omega
  have hLL := (big_bounds hw leq (s := 3) le_rfl (by omega)).2.1
  have large : 4*L ≤ w := by nlinarith
  obtain ⟨a,aa⟩ := ih (2*L) (by omega) (by omega)
  obtain ⟨b,bb⟩ := ih (2*L-1) (by omega) (by omega)
  let s := max (level (2*L)) (level (2*L-1))
  have hs : 3 ≤ s := aa.rich.1.trans (le_max_left _ _)
  have hh : 2*s ≤ L := by unfold s;omega
  obtain ⟨_,_,room,groups⟩ := big_bounds hw leq hs hh
  refine ⟨s,10,?_,large,?_,room,groups,?_,?_,aa.rich.lift (le_max_left _ _),bb.rich.lift (le_max_right _ _)⟩
  · omega
  · change s < L; omega
  · change 2*(2*L)*(2*L)+17 ≤ w/2
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    nlinarith
  · change 3*(10*(2*L)*(2*L)) ≤ 2*(w-1)
    have : w-1+1=w := by omega
    nlinarith

end Cup.Large
