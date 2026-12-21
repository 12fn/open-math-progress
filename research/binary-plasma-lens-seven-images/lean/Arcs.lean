import Bounds

noncomputable section
namespace Plasma
open Set

-- k = 1 means lower branch, k = -1 upper. s and t select half axes.
def piece (k s t : ℝ) := {p : Pt | K (U p) (D p) = 0 ∧
   0 ≤ k*(10*U p-D p) ∧ 0 ≤ s*p.1 ∧ 0 ≤ t*p.2}

lemma lowRange (B : Brackets) {p : Pt} {s t : ℝ} (h : p ∈ piece 1 s t) :
    U p ∈ Icc B.a B.b := by
  obtain ⟨hz,hs,_⟩ := h
  have hu := umin p
  have l : L (U p) ≤ D p := by linarith [dlow p, sq_nonneg p.2]
  have hh : U p ≤ 36 := by
    by_contra! he
    unfold L at l
    nlinarith
  apply (xtest1 B hu hh).mp
  rw [slope hz]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
    (lowSign hu hz (dpos p).le (by linarith) (lpos _).le (by linarith)).le

lemma highRange (B : Brackets) {p : Pt} {s t : ℝ} (h : p ∈ piece (-1) s t) :
    U p ∈ Icc B.e B.c := by
  obtain ⟨hz,hs,_⟩ := h
  have hu := umin p
  have l : L (U p) ≤ D p := by linarith [dlow p, sq_nonneg p.2]
  have r : D p ≤ U p^2 := by linarith [dhigh p, sq_nonneg p.1]
  refine ⟨(ytest B hu).mp ?_, ?_⟩
  · rw [slope hz]
    exact mul_nonneg (by linarith) (highSign hu hz (dpos p).le (by linarith) (by linarith)).le
  · by_cases he : 36 ≤ U p
    · apply (xtest2 B he).mp
      rw [slope hz]
      have hh : 10*U p ≤ L (U p) := by unfold L; nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (highSign hu hz (dpos p).le (by linarith) hh).le
    · linarith [B.hc.1]

lemma liftPoint {u z k s t : ℝ} (hs : s^2=1) (ht : t^2=1)
    (hl : L u ≤ z) (hr : z ≤ u^2) (hz : K u z=0) (hk : 0 ≤ k*(10*u-z)) :
    ∃ p ∈ piece k s t, U p = u ∧ D p = z := by
  let p : Pt := (s*Real.sqrt (u^2-z)/6,t*Real.sqrt (z-L u)/6)
  have x : p.1^2=(u^2-z)/36 := by
    change (s*Real.sqrt (u^2-z)/6)^2 = _
    rw [div_pow,mul_pow,hs,Real.sq_sqrt (sub_nonneg.mpr hr)]; ring
  have y : p.2^2=(z-L u)/36 := by
    change (t*Real.sqrt (z-L u)/6)^2 = _
    rw [div_pow,mul_pow,ht,Real.sq_sqrt (sub_nonneg.mpr hl)]; ring
  have hu : U p = u := by unfold U; rw [x,y]; unfold L; ring
  have hd : D p = z := by unfold D; rw [hu,x]; ring
  refine ⟨p,?_,hu,hd⟩
  change K (U p) (D p)=0 ∧ _
  rw [hu,hd]
  refine ⟨hz,hk,?_,?_⟩
  · change 0 ≤ s*(s*Real.sqrt (u^2-z)/6)
    rw [← mul_div_assoc, ← mul_assoc, ← sq, hs]; positivity
  · change 0 ≤ t*(t*Real.sqrt (z-L u)/6)
    rw [← mul_div_assoc, ← mul_assoc, ← sq, ht]; positivity

lemma lowImage (B : Brackets) {s t : ℝ} (hs : s^2=1) (ht : t^2=1) :
    U '' piece 1 s t = Icc B.a B.b := by
  ext u
  constructor
  · rintro ⟨p,h,rfl⟩; exact lowRange B h
  intro h
  have hu : 10 ≤ u := by linarith [h.1,B.ha.1]
  have hh : u ≤ 36 := by linarith [h.2,B.hb.2]
  have l : L u ≤ 10*u := by unfold L; nlinarith
  have co : Continuous (K u) := by unfold K; fun_prop
  obtain ⟨z,⟨hz,he⟩,hk⟩ := intermediate_value_Icc' l co.continuousOn
    (show 0 ∈ Icc (K u (10*u)) (K u (L u)) from ⟨(sep u hu).le,(xtest1 B hu hh).mpr h⟩)
  obtain ⟨p,hp,e,_⟩ := liftPoint (k:=1) hs ht hz (by nlinarith) hk (by linarith)
  exact ⟨p,hp,e⟩

lemma highImage (B : Brackets) {s t : ℝ} (hs : s^2=1) (ht : t^2=1) :
    U '' piece (-1) s t = Icc B.e B.c := by
  ext u
  constructor
  · rintro ⟨p,h,rfl⟩; exact highRange B h
  intro h
  have hu : 10 ≤ u := by linarith [h.1,B.he.1]
  let w := max (10*u) (L u)
  have hw : w ≤ u^2 := by unfold w L; exact max_le (by nlinarith) (by linarith)
  have he : K u w ≤ 0 := by
    by_cases hn : u ≤ 36
    · unfold w; rw [max_eq_left (show L u ≤ 10*u by unfold L; nlinarith)]
      exact (sep u hu).le
    · unfold w; rw [max_eq_right (show 10*u ≤ L u by unfold L; nlinarith)]
      exact (xtest2 B (by linarith)).mpr h.2
  have co : Continuous (K u) := by unfold K; fun_prop
  obtain ⟨z,⟨hz,hr⟩,hk⟩ := intermediate_value_Icc hw co.continuousOn
    (show 0 ∈ Icc (K u w) (K u (u^2)) from ⟨he,(ytest B hu).mpr h.1⟩)
  obtain ⟨hl,hd⟩ := max_le_iff.mp hz
  obtain ⟨p,hp,e,_⟩ := liftPoint (k:=-1) hs ht hd hr hk (by linarith)
  exact ⟨p,hp,e⟩

lemma closedPiece (k s t : ℝ) : IsClosed (piece k s t) := by
  exact (isClosed_eq (show Continuous (fun p => K (U p) (D p)) by unfold K D U; fun_prop)
    (continuous_const (y:= (0:ℝ)))).inter ((isClosed_le (continuous_const (y:= (0:ℝ)))
      (show Continuous (fun p => k*(10*U p-D p)) by unfold D U; fun_prop)).inter
      ((isClosed_le (continuous_const (y:= (0:ℝ)))
        (show Continuous (fun p : Pt => s*p.1) by fun_prop)).inter
       (isClosed_le (continuous_const (y:= (0:ℝ)))
        (show Continuous (fun p : Pt => t*p.2) by fun_prop))))

lemma injPiece {k s t : ℝ} (hk : k^2=1) (hs : s^2=1) (ht : t^2=1) :
    InjOn U (piece k s t) := by
  rintro p ⟨hp,h1,h2,h3⟩ q ⟨hq,h4,h5,h6⟩ e
  rw [e] at hp h1
  have hd := sameRoot (umin q) hk hq hp (dpos q).le (dpos p).le h4 h1
  have x := dhigh p
  have y := dlow p
  rw [e,hd] at x y
  have aux {c a b : ℝ} (hc : c^2=1) (ha : 0 ≤ c*a) (hb : 0 ≤ c*b) (h : a^2=b^2) : a=b := by
    have he : (c*a)^2=(c*b)^2 := by rw [mul_pow,mul_pow,h]
    apply mul_left_cancel₀ (show c ≠ 0 by intro f; rw [f] at hc; norm_num at hc)
    nlinarith
  exact Prod.ext (aux hs h2 h5 (by linarith [dhigh q])) (aux ht h3 h6 (by linarith [dlow q]))

lemma arc {k s t a b : ℝ} (hk : k^2=1) (hs : s^2=1) (ht : t^2=1)
    (h : U '' piece k s t = Icc a b) : IsPreconnected (piece k s t) := by
  have co : Continuous U := by unfold U; fun_prop
  have cp : IsCompact (piece k s t) := by
    refine (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-b) b ×ˢ Icc (-b) b)).of_isClosed_subset (closedPiece _ _ _) ?_
    intro p hp
    have he : U p ∈ Icc a b := h ▸ mem_image_of_mem U hp
    have hb := he.2
    unfold U at hb
    exact ⟨⟨by nlinarith [sq_nonneg (p.1+1),sq_nonneg p.2],
             by nlinarith [sq_nonneg (p.1-1),sq_nonneg p.2]⟩,
           ⟨by nlinarith [sq_nonneg (p.2+1),sq_nonneg p.1],
             by nlinarith [sq_nonneg (p.2-1),sq_nonneg p.1]⟩⟩
  rw [isPreconnected_closed_iff]
  rintro l r hl hr sub ⟨p,hp,pl⟩ ⟨q,hq,qr⟩
  have im : IsPreconnected (U '' piece k s t) := h.symm ▸ isPreconnected_Icc
  have cover : U '' piece k s t ⊆ U '' (piece k s t ∩ l) ∪ U '' (piece k s t ∩ r) := by
    rintro _ ⟨x,hx,rfl⟩
    rcases sub hx with e|e
    · exact Or.inl ⟨x,⟨hx,e⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hx,e⟩,rfl⟩
  obtain ⟨_,_,⟨x,⟨hx,xl⟩,rfl⟩,⟨y,⟨hy,yr⟩,e⟩⟩ :=
    isPreconnected_closed_iff.mp im _ _ ((cp.inter_right hl).image co).isClosed
      ((cp.inter_right hr).image co).isClosed cover
      ⟨U p,⟨p,hp,rfl⟩,p,⟨hp,pl⟩,rfl⟩ ⟨U q,⟨q,hq,rfl⟩,q,⟨hq,qr⟩,rfl⟩
  exact ⟨x,hx,xl,(injPiece hk hs ht hy hx e) ▸ yr⟩
end Plasma
