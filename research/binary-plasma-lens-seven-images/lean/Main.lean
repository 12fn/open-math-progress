import Images
import Arcs

noncomputable section
namespace Plasma
open Set

lemma joinY (k s : ℝ) : piece k s 0 = piece k s 1 ∪ piece k s (-1) := by
  ext p
  simp only [piece,mem_ofPred_eq,mem_union,zero_mul,one_mul,neg_one_mul]
  constructor
  · rintro ⟨a,b,c,_⟩
    rcases le_total 0 p.2 with h|h
    · exact Or.inl ⟨a,b,c,h⟩
    · exact Or.inr ⟨a,b,c,by linarith⟩
  · rintro (⟨a,b,c,_⟩|⟨a,b,c,_⟩) <;> exact ⟨a,b,c,le_rfl⟩

lemma joinX (k : ℝ) : piece k 0 0 = piece k 1 0 ∪ piece k (-1) 0 := by
  ext p
  simp only [piece,mem_ofPred_eq,mem_union,zero_mul,one_mul,neg_one_mul]
  constructor
  · rintro ⟨a,b,_,_⟩
    rcases le_total 0 p.1 with h|h
    · exact Or.inl ⟨a,b,h,le_rfl⟩
    · exact Or.inr ⟨a,b,by linarith,le_rfl⟩
  · rintro (⟨a,b,_⟩|⟨a,b,_⟩) <;> exact ⟨a,b,le_rfl,le_rfl⟩

lemma glueY {k s u : ℝ} (hs : s^2=1) (hu : 10 ≤ u) (hz : q u=0)
    (hk : 0 ≤ k*(10*u-L u))
    (h : ∀ t : ℝ, t^2=1 → IsPreconnected (piece k s t)) :
    IsConnected (piece k s 0) := by
  obtain ⟨p,hp,e,f⟩ := liftPoint hs (by norm_num : (1:ℝ)^2=1) (le_refl (L u))
    (by unfold L; linarith : L u ≤ u^2) (by rw [axisX,hz,mul_zero]) hk
  have y := dlow p
  rw [e,f] at y
  have h' : p ∈ piece k s (-1) :=
    ⟨hp.1,hp.2.1,hp.2.2.1,by nlinarith⟩
  rw [joinY]
  exact ⟨⟨p,Or.inl hp⟩,IsPreconnected.union p hp h' (h 1 (by norm_num)) (h (-1) (by norm_num))⟩

lemma lowConnected (B : Brackets) {s : ℝ} (hs : s^2=1) : IsConnected (piece 1 s 0) := by
  apply glueY hs (by linarith [B.ha.1] : 10 ≤ B.a) B.qa
  · unfold L; nlinarith [B.ha.1,B.ha.2]
  · exact fun _ ht => arc (by norm_num) hs ht (lowImage B hs ht)

lemma highConnected (B : Brackets) : IsConnected (piece (-1) 0 0) := by
  have h (s : ℝ) (hs : s^2=1) : IsConnected (piece (-1) s 0) := by
    apply glueY hs (by linarith [B.hc.1] : 10 ≤ B.c) B.qc
    · unfold L; nlinarith [B.hc.1]
    · exact fun _ ht => arc (by norm_num) hs ht (highImage B hs ht)
  have he := B.he.1
  obtain ⟨p,hp,e,f⟩ := liftPoint (k:=-1) (by norm_num : (1:ℝ)^2=1) (by norm_num : (1:ℝ)^2=1)
    (show L B.e ≤ B.e^2 by unfold L; linarith) le_rfl (by rw [axisY,B.ge,mul_zero]) (by nlinarith)
  have x := dhigh p
  rw [e,f] at x
  have h1 : p ∈ piece (-1) 1 0 := ⟨hp.1,hp.2.1,hp.2.2.1,by simp⟩
  have h2 : p ∈ piece (-1) (-1) 0 := ⟨hp.1,hp.2.1,by nlinarith,by simp⟩
  rw [joinX]
  exact ⟨⟨p,Or.inl h1⟩,IsPreconnected.union p h1 h2
    (h 1 (by norm_num)).2 (h (-1) (by norm_num)).2⟩

lemma disjLow : Disjoint (piece 1 1 0) (piece 1 (-1) 0) := by
  rw [disjoint_left]
  rintro p ⟨h,k,x,_⟩ ⟨_,_,x',_⟩
  have y : p.1=0 := by linarith
  have z := dhigh p
  rw [y] at z
  have m := umin p
  have he : D p = 10*U p := by nlinarith
  rw [he] at h
  exact (sep _ m).ne h

lemma disjHigh (s : ℝ) : Disjoint (piece 1 s 0) (piece (-1) 0 0) := by
  rw [disjoint_left]
  rintro p ⟨h,k,_⟩ ⟨_,k',_⟩
  have he : D p = 10*U p := by linarith
  rw [he] at h
  exact (sep _ (umin p)).ne h

lemma cover : crit = piece 1 1 0 ∪ piece 1 (-1) 0 ∪ piece (-1) 0 0 := by
  rw [← joinX]
  ext p
  rw [critical]
  constructor
  · intro h
    rcases le_total (D p) (10*U p) with e|e
    · exact Or.inl ⟨h,by linarith,by simp,by simp⟩
    · exact Or.inr ⟨h,by linarith,by simp,by simp⟩
  · rintro (h|h) <;> exact h.1

lemma whole {a b : Set Pt} (ha : IsClosed a) (hb : IsClosed b)
    (h : IsConnected a) (hd : Disjoint a b) (e : crit=a ∪ b) {p : Pt} (hp : p ∈ a) :
    connectedComponentIn crit p = a := by
  have sub : a ⊆ crit := by rw [e]; exact subset_union_left
  refine Subset.antisymm ?_ (h.2.subset_connectedComponentIn hp sub)
  have hh' : connectedComponentIn crit p ⊆ a ∪ b := (connectedComponentIn_subset crit p).trans e.subset
  have empty : connectedComponentIn crit p ∩ (a ∩ b) = ∅ := by
    rw [disjoint_iff_inter_eq_empty.mp hd, inter_empty]
  exact (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
    a b ha hb hh' empty).resolve_right fun f =>
      disjoint_left.mp hd hp (f (mem_connectedComponentIn (sub hp)))

lemma three {a b c : Set Pt} (ha : IsClosed a) (hb : IsClosed b) (hc : IsClosed c)
    (ca : IsConnected a) (cb : IsConnected b) (cc : IsConnected c)
    (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c) (e : crit=a ∪ b ∪ c) :
    loops.ncard=3 := by
  have fa := fun {p : Pt} (h : p ∈ a) => whole ha (hb.union hc) ca
    (disjoint_union_right.mpr ⟨ab,ac⟩) (by rw [e,union_assoc]) h
  have fb := fun {p : Pt} (h : p ∈ b) => whole hb (ha.union hc) cb
    (disjoint_union_right.mpr ⟨ab.symm,bc⟩) (by rw [e,union_comm a b,union_assoc]) h
  have fc := fun {p : Pt} (h : p ∈ c) => whole hc (ha.union hb) cc
    (disjoint_union_right.mpr ⟨ac.symm,bc.symm⟩) (by rw [e,union_comm _ c]) h
  obtain ⟨x,hx⟩ := ca.1
  obtain ⟨y,hy⟩ := cb.1
  obtain ⟨z,hz⟩ := cc.1
  refine ncard_eq_three.mpr ⟨a,b,c,?_,?_,?_,?_⟩
  · exact fun f => disjoint_left.mp ab hx (f ▸ hx)
  · exact fun f => disjoint_left.mp ac hx (f ▸ hx)
  · exact fun f => disjoint_left.mp bc hy (f ▸ hy)
  ext t
  simp only [loops,mem_image,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [e] at hp
    rcases hp with (h|h)|h
    · exact Or.inl (fa h)
    · exact Or.inr (Or.inl (fb h))
    · exact Or.inr (Or.inr (fc h))
  · rintro (rfl|rfl|rfl)
    · exact ⟨x,by rw [e];exact Or.inl (Or.inl hx),fa hx⟩
    · exact ⟨y,by rw [e];exact Or.inl (Or.inr hy),fb hy⟩
    · exact ⟨z,by rw [e];exact Or.inr hz,fc hz⟩

theorem contourCount : loops.ncard = 3 := by
  obtain ⟨B⟩ := brackets
  exact three (closedPiece _ _ _) (closedPiece _ _ _) (closedPiece _ _ _)
    (lowConnected B (by norm_num)) (lowConnected B (by norm_num)) (highConnected B)
    disjLow (disjHigh _) (disjHigh _) cover

theorem counterexample : imgs.ncard = 7 ∧ loops.ncard = 3 ∧
    (∀ p ∈ imgs, J p ≠ 0) ∧ loops.ncard + 2 < imgs.ncard := by
  exact ⟨imageCount,contourCount,fun _ h => regular h,by rw [imageCount,contourCount]; norm_num⟩

#print axioms counterexample
end Plasma
