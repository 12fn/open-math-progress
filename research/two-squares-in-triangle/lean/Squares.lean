import Box

namespace Packing
noncomputable section

structure Square where
  o : Pt
  e : Pt
  s : ℝ
  unit : N e = 1
  pos : 0 < s

def frame (e a : Pt) : Pt := (dot e a, det e a)

def Square.body (S : Square) : Set Pt :=
  {z | |dot S.e (z-S.o)| ≤ S.s/2 ∧ |det S.e (z-S.o)| ≤ S.s/2}

variable (S : Square)

lemma Square.interior_center : S.o ∈ interior S.body := by
  let U : Set Pt := {z | |dot S.e (z-S.o)| < S.s/2 ∧ |det S.e (z-S.o)| < S.s/2}
  have hu : IsOpen U := by
    apply IsOpen.inter
    · refine isOpen_lt (f := fun z : Pt => |dot S.e (z-S.o)|) ?_ (continuous_const (y := S.s/2))
      unfold dot
      fun_prop
    · refine isOpen_lt (f := fun z : Pt => |det S.e (z-S.o)|) ?_ (continuous_const (y := S.s/2))
      unfold det
      fun_prop
  have hs : U ⊆ S.body := fun _ h => ⟨h.1.le,h.2.le⟩
  apply interior_maximal hs hu
  simpa [U,dot,det] using S.pos

lemma Square.convex : Convex ℝ S.body := by
  intro p hp z hz a b ha hb hab
  have lin (x y : ℝ) (hx : |x| ≤ S.s/2) (hy : |y| ≤ S.s/2) :
      |a*x+b*y| ≤ S.s/2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun t => t*S.s) hab]
  have he : a • p + b • z - S.o = a • (p-S.o) + b • (z-S.o) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  change |dot _ _| ≤ _ ∧ |det _ _| ≤ _
  rw [he]
  have h1 := lin _ _ hp.1 hz.1
  have h2 := lin _ _ hp.2 hz.2
  simp only [dot,det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h1 h2 ⊢
  constructor
  · convert h1 using 2
    ring
  · convert h2 using 2
    ring

lemma dot_neg (d z : Pt) : dot (-d) z = -dot d z := by simp [dot]; ring

def Sep (A B : Square) (d : Pt) : Prop :=
  ∀ p ∈ A.body, ∀ z ∈ B.body, dot d z ≤ dot d p

lemma separate {A B : Square} (h : Disjoint (interior A.body) (interior B.body)) :
    ∃ d : Pt, d ≠ 0 ∧ Sep A B d := by
  have ha : (interior A.body).Nonempty := ⟨_,A.interior_center⟩
  have hb : (interior B.body).Nonempty := ⟨_,B.interior_center⟩
  have hd : Disjoint (interior B.body) A.body := by
    have ht : interior A.body ⊆ (interior B.body)ᶜ := fun _ hx hy => Set.disjoint_left.mp h hx hy
    have hh := closure_minimal ht isOpen_interior.isClosed_compl
    rw [A.convex.closure_interior_eq_closure_of_nonempty_interior ha] at hh
    exact Set.disjoint_left.mpr fun _ hx hy => hh (subset_closure hy) hx
  obtain ⟨f,u,hf,hl,hr⟩ := geometric_hahn_banach_of_nonempty_interior B.convex A.convex
    hd hb (ha.mono interior_subset)
  let d : Pt := (f (1,0), f (0,1))
  have he (z : Pt) : f z = dot d z := by
    calc
      _ = f (z.1 • (1,0) + z.2 • (0,1)) := by congr 1; ext <;> simp
      _ = _ := by rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul,dot,d]; ring
  refine ⟨d, ?_, fun p hp z hz => ?_⟩
  · intro e
    apply hf
    apply ContinuousLinearMap.ext
    intro z
    rw [he,e]
    simp [dot]
  · rw [← he,← he]
    exact (hl _ hz).trans (hr _ hp)

lemma Triple.frame {a b c : Pt} (h : Triple a b c) :
    Triple (Packing.frame S.e a) (Packing.frame S.e b) (Packing.frame S.e c) := by
  have hN (z : Pt) (hz : N z = 1) : N (Packing.frame S.e z) = 1 := by
    calc
      _ = N S.e * N z := by simp only [N,Packing.frame,dot,det]; ring
      _ = 1 := by rw [S.unit,hz,mul_one]
  refine ⟨hN a h.ha,hN b h.hb,hN c h.hc,?_⟩
  have he : c = -(a+b) := eq_neg_of_add_eq_zero_right h.zero
  rw [he]
  ext <;> simp [Packing.frame,dot,det] <;> ring

lemma frame_add (e u v : Pt) (x : ℝ) :
    frame e (u+x • v) = frame e u + x • frame e v := by
  ext <;> simp [frame,dot,det] <;> ring

lemma frame_neg (e u : Pt) : frame e (-u) = -frame e u := by
  ext <;> simp [frame,dot,det] <;> ring

-- Support is attained at a corner, in every direction, ties included.
lemma Square.extreme (d : Pt) :
    ∃ p ∈ S.body, dot d p = dot d S.o + S.s/2 * L (frame S.e d) := by
  have choose (a : ℝ) : ∃ b : ℝ, |b| = S.s/2 ∧ a*b = S.s/2 * |a| := by
    have hs := S.pos
    rcases le_total 0 a with h|h
    · exact ⟨S.s/2,abs_of_pos (by linarith),by rw [abs_of_nonneg h,mul_comm]⟩
    · exact ⟨-(S.s/2),by rw [abs_neg,abs_of_pos (by linarith)],by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨x,hx,ex⟩ := choose (dot S.e d)
  obtain ⟨y,hy,ey⟩ := choose (det S.e d)
  let v : Pt := (x*S.e.1-y*S.e.2,x*S.e.2+y*S.e.1)
  refine ⟨S.o+v,?_,?_⟩
  · have he : dot S.e v = x * N S.e ∧ det S.e v = y * N S.e := by
      simp only [v,dot,det,N]
      constructor <;> ring
    change |dot _ _| ≤ _ ∧ |det _ _| ≤ _
    rw [add_sub_cancel_left,he.1,he.2,S.unit,mul_one,mul_one,hx,hy]
    exact ⟨le_rfl,le_rfl⟩
  · have he : dot d (S.o+v) = dot d S.o + dot S.e d*x + det S.e d*y := by
      simp only [v,dot,det,Prod.fst_add,Prod.snd_add]
      ring
    rw [he,ex,ey]
    simp only [L,frame]
    ring

lemma Square.low (d : Pt) :
    ∃ p ∈ S.body, dot d p = dot d S.o - S.s/2 * L (frame S.e d) := by
  obtain ⟨p,hp,he⟩ := S.extreme (-d)
  rw [dot_neg,dot_neg,frame_neg,Lneg] at he
  exact ⟨p,hp,by linarith⟩
