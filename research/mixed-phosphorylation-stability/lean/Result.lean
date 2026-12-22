import lean.Eigen
noncomputable section
namespace Kinase

@[ext] structure State where
  s : ℝ
  k : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  f : ℝ
  e : ℝ
  g : ℝ
  l : ℝ

def Positive (X : State) : Prop :=
  0 < X.s ∧ 0 < X.k ∧ 0 < X.b ∧ 0 < X.c ∧ 0 < X.d ∧
  0 < X.f ∧ 0 < X.e ∧ 0 < X.g ∧ 0 < X.l

structure Steady (K : ℝ) (X : State) : Prop where
  nn : 0 ≤ X.s ∧ 0 ≤ X.k ∧ 0 ≤ X.b ∧ 0 ≤ X.c ∧ 0 ≤ X.d ∧
    0 ≤ X.f ∧ 0 ≤ X.e ∧ 0 ≤ X.g ∧ 0 ≤ X.l
  kinase : X.k + X.b + X.c = K
  phos : X.f + X.e + X.l = 2063/450
  sub : X.s + X.b + X.c + X.d + X.e + X.g + X.l = 6029/225
  r1 : -X.s*X.k + X.b + 100*X.l = 0
  r3 : X.s*X.k - 2*X.b = 0
  r4 : X.b - X.c = 0
  r5 : X.c - 100*X.d*X.f + X.e = 0
  r7 : 100*X.d*X.f - 19/10*X.e = 0
  r9 : 3*X.f*X.g - 101*X.l = 0

theorem compare_free {u v x y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y)
    (h : u*x < v*y) (h' : y ≤ x) : u < v := by
  by_contra! hle
  exact h.not_ge ((mul_le_mul_of_nonneg_right hle hy).trans
    (mul_le_mul_of_nonneg_left h' hu))

theorem no_lt {K : ℝ} {X Y : State} (H : Steady K X) (J : Steady K Y) :
    ¬ X.b < Y.b := by
  intro lt
  have hk : Y.k ≤ X.k := by linarith only [H.kinase,J.kinase,H.r4,J.r4,lt]
  have hf : Y.f ≤ X.f := by
    linarith only [H.phos,J.phos,H.r1,J.r1,H.r3,J.r3,H.r4,J.r4,H.r5,J.r5,H.r7,J.r7,lt]
  obtain ⟨s,_,_,_,d,_,_,g,_⟩ := H.nn
  obtain ⟨_,k,_,_,_,f,_,_,_⟩ := J.nn
  have h1 := compare_free (v:=Y.s) s k (by linarith only [H.r3,J.r3,lt]) hk
  have h2 := compare_free (v:=Y.d) d f (by
    linarith only [H.r4,J.r4,H.r5,J.r5,H.r7,J.r7,lt]) hf
  have h3 := compare_free (v:=Y.g) g f (by
    linarith only [H.r1,J.r1,H.r3,J.r3,H.r9,J.r9,lt]) hf
  linarith only [H.sub,J.sub,H.r1,J.r1,H.r3,J.r3,H.r4,J.r4,H.r5,J.r5,H.r7,J.r7,
    h1,h2,h3,lt]

theorem unique {K : ℝ} {X Y : State} (H : Steady K X) (pos : Positive X)
    (J : Steady K Y) : Y = X := by
  have eq := le_antisymm (le_of_not_gt (no_lt H J)) (le_of_not_gt (no_lt J H))
  have hc : Y.c = X.c := by linarith only [eq,H.r4,J.r4]
  have hk : Y.k = X.k := by linarith only [eq,hc,H.kinase,J.kinase]
  have he : Y.e = X.e := by linarith only [hc,H.r5,J.r5,H.r7,J.r7]
  have hl : Y.l = X.l := by linarith only [eq,H.r1,J.r1,H.r3,J.r3]
  have hf : Y.f = X.f := by linarith only [hl,he,H.phos,J.phos]
  obtain ⟨_,pk,_,_,_,pf,_,_,_⟩ := pos
  ext
  · apply mul_right_cancel₀ pk.ne'
    have := J.r3
    rw [hk] at this
    linarith only [eq,H.r3,this]
  · exact hk
  · exact eq
  · exact hc
  · apply mul_right_cancel₀ pf.ne'
    have := J.r5
    rw [hf] at this
    linarith only [hc,he,H.r5,this]
  · exact hf
  · exact he
  · apply mul_left_cancel₀ pf.ne'
    have := J.r9
    rw [hf] at this
    linarith only [hl,H.r9,this]
  · exact hl

def point (q : ℝ) : State := ⟨a q, 1/h q, q, q, d q, f q, 10*q/9, g q, q/100⟩

theorem realize (q : ℝ) (pq : 0 < q) (pf : 0 < f q) (ph : 0 < h q) :
    Positive (point q) ∧ Steady (1/h q + 2*q) (point q) := by
  have pa : a q = h q * (2*q) := by
    unfold h
    rw [div_mul_cancel₀ _ (by positivity)]
  have p1 : 0 < a q := by rw [pa]; positivity
  have eq1 : a q * (1/h q) = 2*q := by rw [pa]; field_simp
  have eq2 : d q * f q = 19*q/900 := by unfold d; field_simp
  have eq3 : f q * g q = 101*q/300 := by unfold g; field_simp
  have pd : 0 < d q := by unfold d; positivity
  have pg : 0 < g q := by unfold g; positivity
  constructor
  · simp only [Positive, point]
    exact ⟨p1,by positivity,pq,pq,pd,pf,by positivity,pg,by positivity⟩
  constructor <;> simp only [point]
  · exact ⟨p1.le,by positivity,pq.le,pq.le,pd.le,pf.le,by positivity,pg.le,by positivity⟩
  · ring
  · unfold f; ring
  · unfold a d g
    ring
  · linarith only [eq1]
  · linarith only [eq1]
  · ring
  · linarith only [eq2]
  · linarith only [eq2]
  · linarith only [eq3]

theorem highKinase :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ < K → ∃ X : State,
      Positive X ∧ Steady K X ∧ (∀ Y, Steady K Y → Y = X) ∧
      Growing X.k X.s (100*X.f) (100*X.d) (3*X.f) (3*X.g) := by
  obtain ⟨K₀,hK₀,allK⟩ := choose_flux
  refine ⟨K₀,hK₀,?_⟩
  intro K hK
  obtain ⟨q,pq,pf,ph,eq,scoreLt⟩ := allK K hK
  obtain ⟨pp,ss⟩ := realize q pq pf ph
  rw [eq] at ss
  refine ⟨point q,pp,ss,fun _ => unique ss pp,?_⟩
  have pd : 0 < d q := by unfold d; positivity
  exact grow (h q) (a q) (100*f q) (100*d q) (3*f q) (3*g q)
    ph (by positivity) (by positivity) scoreLt

#print axioms highKinase
