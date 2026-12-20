import Vertices
namespace Pent
open Role Idx
noncomputable section
variable {q t v : ℝ} {p r : Piece}

theorem negate_sep {a b c : ℝ} (h : sep q p r a b c) :
    sep q r p (-a) (-b) (-c) := by
  intro i j
  have ht := h j i
  unfold level at *
  linarith

theorem normalize_sep {a b c : ℝ} (hp : fits q p) (hr : fits q r) (hs : sep q p r a b c)
    (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c) :
    ∃ t, unit t ∧ sep q p r 0 t 1 := by
  have ht := sub_pos.mpr hac
  refine ⟨(b-a)/(c-a), ⟨div_nonneg (sub_nonneg.mpr hab) ht.le,
    (div_le_one ht).mpr (by linarith)⟩, fun i j => ?_⟩
  have hu (u : Pt) (h : total u = 1) :
      (c-a)*level 0 ((b-a)/(c-a)) 1 u = level a b c u - a := by
    unfold level
    unfold total at h
    field_simp
    linear_combination -a*h
  apply le_of_mul_le_mul_left _ ht
  rw [hu _ (hp.2.2 i).1,hu _ (hr.2.2 j).1]
  linarith only [hs i j]
  
theorem along (q : ℝ) (p : Piece) (t : ℝ) (i : Idx) :
    level 0 t 1 (vertex q p i) = p.x * score q A p.s p.z t i +
      t*p.offset.2.1 + p.offset.2.2 := by
  rw [score_A]
  simp only [vertex,level]; ring
theorem against (q : ℝ) (p : Piece) (t : ℝ) (i : Idx) :
    total (vertex q p i) - level 0 t 1 (vertex q p i) =
      p.x * score q B p.s p.z t i + (1-t)*p.offset.2.1 + p.offset.1 := by
  rw [score_B]
  simp only [vertex,level,total]; ring

deriving instance DecidableEq for Idx
instance : Fintype Idx := ⟨{v0,v1,v2,v3,v4}, by intro i; cases i <;> simp⟩

theorem largest (f : Idx → ℝ) : ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ f ⟨v0,Finset.mem_univ _⟩
  exact ⟨i,fun j => h j (Finset.mem_univ _)⟩

theorem flip_unit (h : unit t) : unit (1-t) :=
  ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
theorem flip_d (q z : ℝ) : d q (1-z) = d q z := by
  unfold d sq; congr 1; ring

theorem sorted (hp : fits q p) (hr : fits q r) (ht : unit t)
    (hs : sep q p r 0 t 1) :
    Feasible q (length q p + length q r) := by
  obtain ⟨i,hi⟩ := largest (score q A p.s p.z t)
  obtain ⟨j,hj⟩ := largest (score q B r.s r.z t)
  let l := score q A p.s p.z t i
  let u := score q B r.s r.z t j
  obtain ⟨_,hp1,hp2,hpx⟩ := margins hp
  obtain ⟨hr0,hr1,_,hrx⟩ := margins hr
  have budget : p.x*l+r.x*u ≤ 1 := by
    have h1 := along q p t i
    have h2 := against q r t j
    rw [(hr.2.2 j).1] at h2
    unfold l u
    linarith only [hs i j,h1,h2,hp2,hr0,mul_nonneg ht.1 hp1,mul_nonneg (flip_unit ht).1 hr1]
  rcases le_total (l*d q r.z) (u*d q p.z) with h|h
  · exact ⟨p.s,r.s,p.z,r.z,t,p.x,r.x,l,u,hp.1,hr.1,ht,hp.2.1,hpx,hr.2.1,hrx,
      hi,hj,h,budget,by unfold length; ring⟩
  · refine ⟨mirror r.s,mirror p.s,1-r.z,1-p.z,1-t,r.x,p.x,u,l,flip_unit hr.1,flip_unit hp.1,
      flip_unit ht,hr.2.1,hrx,hp.2.1,hpx,?_,?_,by simpa only [flip_d] using h,
      by linarith,by simp only [length,flip_d]; ring⟩
    · intro k
      rw [score_A,mirror_full]
      simpa only [score_B,u] using hj (rev k)
    · intro k
      rw [score_B,mirror_full,sub_sub_cancel]
      simpa only [score_A,l] using hi (rev k)

theorem ordered {a b c : ℝ} (hp : fits q p) (hr : fits q r) (hs : sep q p r a b c)
    (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c) :
    Feasible q (length q p + length q r) := by
  obtain ⟨_,ht,h⟩ := normalize_sep hp hr hs hab hbc hac
  exact sorted hp hr ht h

theorem reduce (hv : Packing q v) : Feasible q v := by
  obtain ⟨p,r,a,b,c,hp,hr,ne,hs,rfl⟩ := hv
  have aux : ¬(a=b ∧ b=c) := by tauto
  clear ne
  have rot := turn_sep hs
  have rot2 := turn_sep rot
  have hp' := turn_fits hp
  have hr' := turn_fits hr
  have hp'' := turn_fits hp'
  have hr'' := turn_fits hr'
  rcases le_total a b with ab|ba
  · rcases le_total b c with bc|cb
    · have ho := ordered hp hr hs ab bc (by grind); exact ho
    rcases le_total c a with ca|ac
    · have ho := ordered hp'' hr'' rot2 ca ab (by grind); exact ho
    · rw [add_comm]
      have ho := ordered hr' hp' (negate_sep rot) (by linarith) (by linarith) (by grind); exact ho
  · rcases le_total a c with ac|ca
    · rw [add_comm]
      have ho := ordered hr'' hp'' (negate_sep rot2) (by linarith) (by linarith) (by grind); exact ho
    rcases le_total b c with bc|cb
    · have ho := ordered hp' hr' rot bc ca (by grind); exact ho
    · rw [add_comm]
      have ho := ordered hr hp (negate_sep hs) (by linarith) (by linarith) (by grind); exact ho

theorem lift_packing (h : Root q) (hv : Feasible q v) : Packing q v := by
  obtain ⟨s,u,z,w,t,x,y,l,m,hz,hw,_,hx,bx,hy,by',hl,hm,_,budget,rfl⟩ := hv
  let p : Piece := ⟨s,z,x,(1-x,0,0)⟩
  let r : Piece := ⟨u,w,y,(0,0,1-y)⟩
  have hp : fits q p := make_fits h hz hx (sub_nonneg.mpr bx) le_rfl le_rfl (by simp [total,p])
  have hr : fits q r := make_fits h hw hy le_rfl le_rfl (sub_nonneg.mpr by') (by simp [total,r])
  refine ⟨p,r,0,t,1,hp,hr,by grind,
    ?_,by simp only [length,p,r]; ring⟩
  intro i j
  have h1 := along q p t i
  have h2 := against q r t j
  rw [(hr.2.2 j).1] at h2
  simp only [p,r,mul_zero,add_zero] at h1 h2 ⊢
  linarith only [h1,h2,budget,mul_le_mul_of_nonneg_left (hl i) hx.le,
    mul_le_mul_of_nonneg_left (hm j) hy.le]

theorem packing_optimum (q : ℝ) (h : Root q) :
    IsGreatest {v | Packing q v} (target q) :=
  ⟨lift_packing h h.attain,fun _ hv => h.upper (reduce hv)⟩

#print axioms packing_optimum
end
end Pent
