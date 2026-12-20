import Squares

namespace Packing
noncomputable section

def U : Pt := (0,-1)
def V : Pt := (r/2,1/2)
def W : Pt := (-r/2,1/2)

def triangle : Set Pt :=
  {p | dot U p ≤ r/6 ∧ dot V p ≤ r/6 ∧ dot W p ≤ r/6}

def Packed (A B : Square) : Prop :=
  A.body ⊆ triangle ∧ B.body ⊆ triangle ∧ Disjoint (interior A.body) (interior B.body)

def Wall (A : Square) (a : Pt) := ∀ p ∈ A.body, dot a p ≤ r/6

def Normal (a : Pt) := a = U ∨ a = V ∨ a = W

structure Walls (A B : Square) (a b c : Pt) : Prop where
  tri : Triple a b c
  normals : Normal a ∧ Normal b ∧ Normal c
  first : Wall A a ∧ Wall A b ∧ Wall A c
  second : Wall B a ∧ Wall B b ∧ Wall B c

variable {A B : Square} {a b c d : Pt}

lemma start (h : Packed A B) : Walls A B U V W := by
  have t : Triple U V W := by
    constructor
    · norm_num [U,N]
    · simp only [V,N]; linarith [rsq]
    · simp only [W,N]; linarith [rsq]
    · ext <;> simp [U,V,W] <;> ring
  exact ⟨t, ⟨Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩, ⟨fun _ hp => (h.1 hp).1,fun _ hp => (h.1 hp).2.1,fun _ hp => (h.1 hp).2.2⟩,
    ⟨fun _ hp => (h.2.1 hp).1,fun _ hp => (h.2.1 hp).2.1,fun _ hp => (h.2.1 hp).2.2⟩⟩

lemma Walls.cyc (h : Walls A B a b c) : Walls A B b c a :=
  ⟨h.tri.cyc,⟨h.normals.2.1,h.normals.2.2,h.normals.1⟩,
   ⟨h.first.2.1,h.first.2.2,h.first.1⟩,⟨h.second.2.1,h.second.2.2,h.second.1⟩⟩

lemma Walls.flip (h : Walls A B a b c) : Walls A B c b a :=
  ⟨h.tri.flip,⟨h.normals.2.2,h.normals.2.1,h.normals.1⟩,
   ⟨h.first.2.2,h.first.2.1,h.first.1⟩,⟨h.second.2.2,h.second.2.1,h.second.1⟩⟩

lemma Walls.swap (h : Walls A B a b c) : Walls B A a b c := ⟨h.tri,h.normals,h.second,h.first⟩

lemma Wall.cost (h : Wall A a) :
    dot a A.o + A.s/2 * L (frame A.e a) ≤ r/6 := by
  obtain ⟨p,hp,he⟩ := A.extreme a
  rw [← he]
  exact h _ hp

lemma Walls.bound (h : Walls A B a b c) : A.s ≤ q := by
  have hs : dot a A.o + dot b A.o + dot c A.o = 0 := by
    rw [eq_neg_of_add_eq_zero_right h.tri.zero,dot_neg]
    simp only [dot,Prod.fst_add,Prod.snd_add]
    ring
  apply le_of_mul_le_mul_right _ (show 0 < 2+r by linarith [rpos])
  rw [qr]
  linarith [h.first.1.cost,h.first.2.1.cost,h.first.2.2.cost,
    mul_le_mul_of_nonneg_left (cap (Triple.frame A h.tri)) A.pos.le]

lemma corner {x : ℝ} (ha : Wall A a) (hb : Wall A b) (hx : 0 ≤ x) :
    ∃ p ∈ A.body, 2*dot (a+x • b) p + A.s * fee (frame A.e a) (frame A.e b) x ≤
      (1+x)*r/3 := by
  obtain ⟨p,hp,he⟩ := A.low (a+x • b)
  have he' : dot (a+x • b) A.o = dot a A.o + x * dot b A.o := by
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  refine ⟨p,hp,?_⟩
  rw [he,he',frame_add]
  unfold fee
  linarith [ha.cost,mul_le_mul_of_nonneg_left hb.cost hx]

lemma opp (h : Triple a b c) (x : ℝ) : c+(1-x) • b = -(a+x • b) := by
  rw [eq_neg_of_add_eq_zero_right h.zero, sub_smul, one_smul]
  abel

lemma sum_cost {x : ℝ} (h : Walls A B a b c) (hs : Sep A B (a+x • b))
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    A.s * fee (frame A.e a) (frame A.e b) x +
      B.s * fee (frame B.e c) (frame B.e b) (1-x) ≤ r := by
  obtain ⟨p,hp,he⟩ := corner h.first.1 h.first.2.1 hx
  obtain ⟨z,hz,hf⟩ := corner h.second.2.2 h.second.2.1 (sub_nonneg.mpr hx')
  rw [opp h.tri,dot_neg] at hf
  linarith [hs p hp z hz]

def SidePair (A B : Square) : Prop :=
  (A.s = q ∧ B.s = q^2) ∨ (B.s = q ∧ A.s = q^2)

lemma half {x : ℝ} (h : Walls A B a b c) (hs : Sep A B (a+x • b))
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (big : q+q^2 ≤ A.s+B.s) :
    x = 0 ∧ A.s = q ∧ B.s = q^2 := by
  have ha := Triple.frame A h.tri
  have hb := Triple.frame B h.tri.flip
  exact sharp A.pos.le B.pos.le h.bound hx (fee_near ha hx hx' le_rfl)
    (fee_near hb hx hx' (show x ≤ 1-x by linarith)) (fee_far hb hx)
    (sum_cost h hs hx (by linarith)) big

def Cut (A B : Square) : Prop :=
  A.s = q ∧ B.s = q^2 ∧ ∃ a b c, Walls A B a b c ∧ Sep A B a

lemma sector {x : ℝ} (h : Walls A B a b c) (hs : Sep A B (a+x • b))
    (hx : 0 ≤ x) (hx' : x ≤ 1) (big : q+q^2 ≤ A.s+B.s) : Cut A B ∨ Cut B A := by
  rcases le_total x (1/2) with ht|ht
  · obtain ⟨hx0,ha,hb⟩ := half h hs hx ht big
    exact Or.inl ⟨ha,hb,a,b,c,h,by simpa [hx0] using hs⟩
  · have hs' : Sep B A (c+(1-x) • b) := by
      rw [opp h.tri]
      intro z hz p hp
      rw [dot_neg,dot_neg]
      exact neg_le_neg (hs p hp z hz)
    obtain ⟨hx0,ha,hb⟩ := half h.flip.swap hs' (by linarith) (by linarith) (by linarith)
    exact Or.inr ⟨ha,hb,c,b,a,h.flip.swap,by simpa [hx0] using hs'⟩

-- Subtract the least coefficient of the three normals, scale by the spread.
lemma ordered {i j k : ℝ} (h : Walls A B a b c) (hs : Sep A B d) (hd : d ≠ 0)
    (big : q+q^2 ≤ A.s+B.s) (he : d = i • a+j • b+k • c)
    (hi : j ≤ i) (hj : k ≤ j) : Cut A B ∨ Cut B A := by
  have hd' : d = (i-k) • a + (j-k) • b := by
    rw [he,eq_neg_of_add_eq_zero_right h.tri.zero,smul_neg,smul_add,sub_smul,sub_smul]
    abel
  have hk : 0 < i-k := by
    by_contra! ht
    rw [show i-k = 0 by linarith,show j-k = 0 by linarith] at hd'
    exact hd (by simpa using hd')
  let x := (j-k)/(i-k)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hj) hk.le
  have hx' : x ≤ 1 := (div_le_one hk).mpr (by linarith)
  have he' : d = (i-k) • (a + x • b) := by
    rw [smul_add,smul_smul,show (i-k)*x = j-k by unfold x; field_simp]
    exact hd'
  apply sector h _ hx hx' big
  intro p hp z hz
  have hh := hs p hp z hz
  have mul (v : Pt) : dot d v = (i-k)*dot (a+x • b) v := by
    rw [he']
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [mul,mul] at hh
  exact le_of_mul_le_mul_left hh hk

theorem equality_cut (h : Packed A B) (big : q+q^2 ≤ A.s+B.s) : Cut A B ∨ Cut B A := by
  obtain ⟨v,hv,hs⟩ := separate h.2.2
  let i := v.1/r-v.2
  let j := 2*v.1/r
  let k : ℝ := 0
  have he : v = i • U+j • V+k • W := by
    have hr := rpos
    ext <;> simp [i,j,k,U,V,W] <;> field_simp; ring
  have hw := start h
  rcases le_total j i with hij|hji
  · rcases le_total k j with hjk|hkj
    · exact ordered hw hs hv big he hij hjk
    · rcases le_total k i with hik|hki
      · exact ordered hw.cyc.flip hs hv big (by rw [he]; abel) hik hkj
      · exact ordered hw.cyc.cyc hs hv big (by rw [he]; abel) hki hij
  · rcases le_total k i with hik|hki
    · exact ordered hw.flip.cyc hs hv big (by rw [he]; abel) hji hik
    · rcases le_total k j with hjk|hkj
      · exact ordered hw.cyc hs hv big (by rw [he]; abel) hjk hki
      · exact ordered hw.flip hs hv big (by rw [he]; abel) hkj hji

theorem equality_sides (h : Packed A B) (big : q+q^2 ≤ A.s+B.s) : SidePair A B := by
  rcases equality_cut h big with h'|h'
  · exact Or.inl ⟨h'.1,h'.2.1⟩
  · exact Or.inr ⟨h'.1,h'.2.1⟩

theorem upper (h : Packed A B) : A.s+B.s ≤ 18 - 10 * Real.sqrt 3 := by
  rw [← qval]
  rcases le_total (A.s+B.s) (q+q^2) with hl|hg
  · exact hl
  · rcases equality_sides h hg with h'|h' <;> linarith

/-- A maximum support value, attained by Square.extreme. -/
def top (A : Square) (a : Pt) := dot a A.o + A.s/2 * L (frame A.e a)

lemma tight {u : ℝ} (h : Triple a b c) (ha : top A a ≤ u) (hb : top A b ≤ r/6)
    (hc : top A c ≤ r/6) (he : A.s*(2+r) = 2*u + 2*r/3) :
    top A a = u ∧ top A b = r/6 ∧ top A c = r/6 ∧
      Aligned (frame A.e a) (frame A.e b) (frame A.e c) := by
  have hs : dot a A.o + dot b A.o + dot c A.o = 0 := by
    rw [eq_neg_of_add_eq_zero_right h.zero,dot_neg]
    simp only [dot,Prod.fst_add,Prod.snd_add]
    ring
  obtain ⟨hlo,hal⟩ := cap_full (Triple.frame A h)
  have cost := mul_le_mul_of_nonneg_left hlo A.pos.le
  unfold top at *
  refine ⟨by linarith,by linarith,by linarith,hal ?_⟩
  apply le_antisymm _ hlo
  apply le_of_mul_le_mul_left _ A.pos
  linarith

def Layout (A B : Square) : Prop :=
  A.s = q ∧ B.s = q^2 ∧ ∃ a b c, Walls A B a b c ∧ Sep A B a ∧
    Axis (frame A.e a) ∧ Aligned (frame B.e a) (frame B.e b) (frame B.e c) ∧
    top A a = r/6 ∧ top A b = r/6 ∧ top A c = r/6 ∧
    top B a = r/6-q ∧ top B b = r/6 ∧ top B c = r/6

lemma layout_of_cut (h : Cut A B) : Layout A B := by
  obtain ⟨ha,hb,a,b,c,hw,hs⟩ := h
  obtain ⟨ea,eb,ec,_⟩ := tight (A := A) (u := r/6) hw.tri hw.first.1.cost
    hw.first.2.1.cost hw.first.2.2.cost (by rw [ha]; linarith [qr])
  obtain ⟨p,hp,ep⟩ := A.low a
  obtain ⟨z,hz,ez⟩ := B.extreme a
  have hsep : top B a ≤ r/6 - q*L (frame A.e a) := by
    have h0 := hs p hp z hz
    unfold top at ea ⊢
    rw [ha] at ea ep
    linarith
  have hu := (Triple.frame A hw.tri).ha
  let v := frame A.e a
  have hn : |v.1|^2 + |v.2|^2 = 1 := by rw [sq_abs,sq_abs]; exact hu
  have hL : 1 ≤ L v := by
    apply le_of_sq_le_sq _ (Lpos _)
    unfold L
    linarith [mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)]
  have ha' : top B a ≤ r/6 - q :=
    hsep.trans (sub_le_sub_left (by simpa using mul_le_mul_of_nonneg_left hL qpos.le) _)
  obtain ⟨fa,fb,fc,hb'⟩ := tight hw.tri ha' hw.second.2.1.cost hw.second.2.2.cost
    (by rw [hb]; linear_combination (q+1)*qr)
  have hh : L v ≤ 1 := by
    apply le_of_mul_le_mul_left _ qpos
    change q*L (frame A.e a) ≤ q*1
    linarith
  have he := congrArg (fun x : ℝ => x^2) (le_antisymm hh hL)
  change (|v.1|+|v.2|)^2 = 1^2 at he
  have he' : |v.1| * |v.2| = 0 := by linarith
  have ax : Axis v := by
    rcases mul_eq_zero.mp he' with h1|h2
    · exact Or.inl (abs_eq_zero.mp h1)
    · exact Or.inr (abs_eq_zero.mp h2)
  exact ⟨ha,hb,a,b,c,hw,hs,ax,hb',ea,eb,ec,fa,fb,fc⟩

theorem equality_layout (h : Packed A B) (big : q+q^2 ≤ A.s+B.s) :
    Layout A B ∨ Layout B A :=
  (equality_cut h big).imp layout_of_cut layout_of_cut
