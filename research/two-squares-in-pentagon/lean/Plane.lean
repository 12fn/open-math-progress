import Model
namespace Pent
noncomputable section
abbrev Point := ℝ × ℝ

def tile (a : Square) : Set Point :=
  {q | ∃ i j : ℝ, |i| ≤ 1 ∧ |j| ≤ 1 ∧
    q = (a.x + i*a.c + j*a.s, a.y - i*a.s + j*a.c)}

def board : Set Point := {q |
  -q.2 ≤ R ∧ -q.1-p*q.2 ≤ D ∧ q.1-p*q.2 ≤ D ∧ -r*q.1+q.2 ≤ T ∧ r*q.1+q.2 ≤ T}

lemma boxConvex {i j c d : ℝ} (hi : |i| ≤ 1) (hj : |j| ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : c+d=1) : |c*i+d*j| ≤ 1 := by
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
  nlinarith

lemma convexTile (a : Square) : Convex ℝ (tile a) := by
  rintro _ ⟨i,j,hi,hj,rfl⟩ _ ⟨k,l,hk,hl,rfl⟩ c d hc hd he
  refine ⟨_,_,boxConvex hi hk hc hd he,boxConvex hj hl hc hd he,?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linarith only [congrArg (· * a.x) he]
  · linarith only [congrArg (· * a.y) he]

lemma nonemptyTile {a : Square} (hp : 0 < sideLen a) : (interior (tile a)).Nonempty := by
  let d := a.c^2+a.s^2
  have hd : 0 < d := by
    unfold sideLen at hp
    exact Real.sqrt_pos.mp (by linarith)
  let i := fun q : Point => ((q.1-a.x)*a.c-(q.2-a.y)*a.s)/d
  let j := fun q : Point => ((q.1-a.x)*a.s+(q.2-a.y)*a.c)/d
  let box := {q | |i q| < 1} ∩ {q | |j q| < 1}
  have ho : IsOpen box := by
    apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  have hs : box ⊆ tile a := by
    intro q hq
    refine ⟨i q, j q, hq.1.le, hq.2.le, ?_⟩
    ext <;> simp only [i,j] <;> field_simp <;> unfold d <;> ring
  refine ⟨(a.x,a.y), interior_maximal hs ho ?_⟩
  simp [box,i,j]

lemma att (a : Square) (u v : ℝ) :
    ∃ q ∈ tile a, u*q.1+v*q.2 = F a u v := by
  have choose (x : ℝ) : ∃ i, |i| ≤ (1:ℝ) ∧ i*x = |x| := by
    rcases le_total 0 x with h|h
    · exact ⟨1, by norm_num, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by simp [abs_of_nonpos h]⟩
  obtain ⟨i,hi,e⟩ := choose (u*a.c-v*a.s)
  obtain ⟨j,hj,f⟩ := choose (u*a.s+v*a.c)
  refine ⟨_, ⟨i,j,hi,hj,rfl⟩, ?_⟩
  simp only [F,spanQ,← e,← f]
  ring

lemma wall {a : Square} {q : Point} (hq : q ∈ tile a) (u v : ℝ) :
    u*q.1+v*q.2 ≤ F a u v := by
  have k (x w : ℝ) (hw : |w| ≤ 1) : w*x ≤ |x| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg x) hw
  obtain ⟨i,j,hi,hj,rfl⟩ := hq
  simp only [F,spanQ]
  linarith only [k (u*a.c-v*a.s) i hi, k (u*a.s+v*a.c) j hj]

lemma inBoard {a : Square} : tile a ⊆ board ↔ Inside a := by
  constructor
  · intro h
    constructor
    · obtain ⟨q,hq,e⟩ := att a 0 (-1)
      linarith only [e, (h hq).1]
    · obtain ⟨q,hq,e⟩ := att a (-1) (-p)
      linarith only [e, (h hq).2.1]
    · obtain ⟨q,hq,e⟩ := att a 1 (-p)
      linarith only [e, (h hq).2.2.1]
    · obtain ⟨q,hq,e⟩ := att a (-r) 1
      linarith only [e, (h hq).2.2.2.1]
    · obtain ⟨q,hq,e⟩ := att a r 1
      linarith only [e, (h hq).2.2.2.2]
  · intro h q hq
    refine ⟨?_,?_,?_,?_,?_⟩
    · linarith only [wall hq 0 (-1), h.base]
    · linarith only [wall hq (-1) (-p), h.left]
    · linarith only [wall hq 1 (-p), h.right]
    · linarith only [wall hq (-r) 1, h.roofL]
    · linarith only [wall hq r 1, h.roofR]

lemma separate {a b : Square} (ha : 0 < sideLen a) (hb : 0 < sideLen b)
    (hd : Disjoint (interior (tile a)) (interior (tile b))) :
    ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ Sep a b u v := by
  have na := nonemptyTile ha
  have nb := nonemptyTile hb
  have ca := convexTile a
  have cb := convexTile b
  obtain ⟨f,t,hf,hg⟩ := geometric_hahn_banach_open_open ca.interior isOpen_interior
    cb.interior isOpen_interior hd
  have h₁ : tile a ⊆ f ⁻¹' Set.Iic t := by
    have h := closure_minimal (s := interior (tile a))
      (fun q hq => (hf q hq).le) (isClosed_Iic.preimage f.continuous)
    rw [ca.closure_interior_eq_closure_of_nonempty_interior na] at h
    exact subset_closure.trans h
  have h₂ : tile b ⊆ f ⁻¹' Set.Ici t := by
    have h := closure_minimal (s := interior (tile b))
      (fun q hq => (hg q hq).le) (isClosed_Ici.preimage f.continuous)
    rw [cb.closure_interior_eq_closure_of_nonempty_interior nb] at h
    exact subset_closure.trans h
  let u := f (1,0)
  let v := f (0,1)
  have form (q : Point) : f q = u*q.1+v*q.2 := by
    have e : f (q.1 • ((1,0) : Point) + q.2 • ((0,1) : Point)) = q.1*u + q.2*v := by
      rw [map_add, map_smul, map_smul]
      rfl
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
      add_zero, zero_add, Prod.mk.eta] at e
    linarith
  refine ⟨u,v,?_,?_⟩
  · by_contra! h
    obtain ⟨x,hx⟩ := na
    obtain ⟨y,hy⟩ := nb
    have e := hf x hx
    have g := hg y hy
    rw [form, h.1, h.2] at e g
    linarith
  · obtain ⟨x,hx,ex⟩ := att a u v
    obtain ⟨y,hy,ey⟩ := att b (-u) (-v)
    have e : f x ≤ t := h₁ hx
    have g : t ≤ f y := h₂ hy
    unfold Sep
    linarith only [e,g,form x,form y,ex,ey]
end
end Pent
