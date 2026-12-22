import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

namespace TwoMode
noncomputable section
abbrev V := Fin 10
abbrev Graph := V → Finset V
abbrev Vec := V → ℝ

def T : Graph :=
  ![{3,5,6,7,8,9}, {3,4}, {4}, {0,1}, {1,2}, {0}, {0}, {0}, {0}, {0}]
def H : Graph :=
  ![{3,4,5,6,7,8,9}, {3}, {4}, {0,1}, {0,2}, {0}, {0}, {0}, {0}, {0}]

def legal (G : Graph) : Prop :=
  ∀ i j : V, (j ∈ G i ↔ i ∈ G j) ∧ (j ∈ G i → (i.val < 3 ↔ ¬j.val < 3))

theorem graphs : legal T ∧ legal H := by
  unfold legal
  decide +kernel

def x (b c p q s : ℝ) : Vec := ![1,b,c,p,q,s,s,s,s,s]

def Eig (G : Graph) (r : ℝ) (v : Vec) : Prop :=
  ∀ i, ∑ j ∈ G i, v j = r * v i

@[simp] lemma x0 (b c p q s : ℝ) : x b c p q s 0 = 1 := rfl
@[simp] lemma x1 (b c p q s : ℝ) : x b c p q s 1 = b := rfl
@[simp] lemma x2 (b c p q s : ℝ) : x b c p q s 2 = c := rfl
@[simp] lemma x3 (b c p q s : ℝ) : x b c p q s 3 = p := rfl
@[simp] lemma x4 (b c p q s : ℝ) : x b c p q s 4 = q := rfl
@[simp] lemma x5 (b c p q s : ℝ) : x b c p q s 5 = s := rfl
@[simp] lemma x6 (b c p q s : ℝ) : x b c p q s 6 = s := rfl
@[simp] lemma x7 (b c p q s : ℝ) : x b c p q s 7 = s := rfl
@[simp] lemma x8 (b c p q s : ℝ) : x b c p q s 8 = s := rfl
@[simp] lemma x9 (b c p q s : ℝ) : x b c p q s 9 = s := rfl

theorem eigT {r b c p q s : ℝ} (h0 : p+5*s = r) (h1 : p+q = r*b)
    (h2 : q = r*c) (h3 : 1+b = r*p) (h4 : b+c = r*q) (h5 : 1 = r*s) :
    Eig T r (x b c p q s) := by
  intro i
  fin_cases i <;> simp (disch := decide) [T, Finset.sum_insert, Finset.sum_singleton] <;> try linarith

theorem eigH {r b c p q s : ℝ} (h0 : p+q+5*s = r) (h1 : p = r*b)
    (h2 : q = r*c) (h3 : 1+b = r*p) (h4 : 1+c = r*q) (h5 : 1 = r*s) :
    Eig H r (x b c p q s) := by
  intro i
  fin_cases i <;> simp (disch := decide) [H, Finset.sum_insert, Finset.sum_singleton] <;> try linarith

def part : Finset V := {0,1,2}
def total (v : Vec) := ∑ i, v i
def length₂ (v : Vec) := Real.sqrt (∑ i, (v i)^2)
def score (A : Finset V) (v : Vec) (d : ℝ) :=
  ∑ i ∈ A, (v 0 / d - v i / d)

lemma totals (b c p q s : ℝ) :
    total (x b c p q s) = 1+b+c+p+q+5*s ∧
    length₂ (x b c p q s) = Real.sqrt (1+b^2+c^2+p^2+q^2+5*s^2) ∧
    ∑ i ∈ part, x b c p q s i = 1+b+c := by
  simp (disch := decide) [part, total, length₂, Fin.sum_univ_succ, Finset.sum_insert]
  ring_nf
  simp

lemma score_eq (A : Finset V) (v : Vec) (d : ℝ) (h : v 0 = 1) :
    score A v d = (A.card - ∑ i ∈ A, v i) / d := by
  simp [score, Finset.sum_sub_distrib, h, div_eq_mul_inv, ← Finset.sum_mul, sub_mul]

def Perron (G : Graph) (v : Vec) : Prop :=
  v 0 = 1 ∧ (∀ i, 0 < v i) ∧ ∃ r, 0 < r ∧ Eig G r v

def Peak (v : Vec) := ∀ i, v i ≤ 1

lemma peak_pos {b c p q s : ℝ} (hb : 0 < b ∧ b ≤ 1) (hc : 0 < c ∧ c ≤ 1)
    (hp : 0 < p ∧ p ≤ 1) (hq : 0 < q ∧ q ≤ 1) (hs : 0 < s ∧ s ≤ 1) :
    (∀ i, 0 < x b c p q s i) ∧ Peak (x b c p q s) := by
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

lemma mulBox {a b l u m n : ℝ} (ha : l ≤ a ∧ a ≤ u) (hb : m ≤ b ∧ b ≤ n)
    (hl : 0 ≤ l) (hm : 0 ≤ m) : l*m ≤ a*b ∧ a*b ≤ u*n :=
  ⟨mul_le_mul ha.1 hb.1 hm (hl.trans ha.1),
   mul_le_mul ha.2 hb.2 (hm.trans hb.1) ((hl.trans ha.1).trans ha.2)⟩

lemma sqBox {a l u : ℝ} (ha : l ≤ a ∧ a ≤ u) (hl : 0 ≤ l) :
    l^2 ≤ a^2 ∧ a^2 ≤ u^2 := by
  simpa only [sq] using mulBox ha ha hl hl

lemma witnessT : ∃ v, Perron T v ∧ Peak v ∧
    (0 < total v ∧ total v ≤ 3.914) ∧ (0 < length₂ v ∧ length₂ v ≤ 1.46) ∧
    ∑ i ∈ part, v i ≤ 1.295 := by
  let f := fun r : ℝ => (r^2-1)*((r^2-2)*(r^2-6)-1)-(r^2-6)
  obtain ⟨r, hr, hf⟩ := intermediate_value_Icc (a := (2.49931 : ℝ)) (b := 2.499311)
    (by norm_num) (f := f) (by unfold f; fun_prop) (show (0 : ℝ) ∈ _ from
      ⟨by norm_num [f], by norm_num [f]⟩)
  change 2.49931 ≤ r ∧ r ≤ 2.499311 at hr
  have rpos : 0 < r := by linarith
  have hz := sqBox hr (by norm_num)
  let b := r^2-6
  let c := (r^2-2)*b-1
  let p := (1+b)/r
  let q := r*c
  let s := 1/r
  have hb : 0.24655 ≤ b ∧ b ≤ 0.24656 := by unfold b; constructor <;> linarith
  have hc : 0.0469 ≤ c ∧ c ≤ 0.0471 := by
    have h := mulBox (show 4.24655 ≤ r^2-2 ∧ r^2-2 ≤ 4.24656 by constructor <;> linarith)
      hb (by norm_num) (by norm_num)
    unfold c
    constructor <;> linarith
  have hp : 0.498 ≤ p ∧ p ≤ 0.499 := by
    unfold p
    rw [le_div_iff₀ rpos, div_le_iff₀ rpos]
    constructor <;> linarith
  have hq : 0.117 ≤ q ∧ q ≤ 0.118 := by
    have := mulBox hr hc (by norm_num) (by norm_num)
    unfold q
    constructor <;> linarith
  have hs : 0.400 ≤ s ∧ s ≤ 0.4002 := by
    unfold s
    rw [le_div_iff₀ rpos, div_le_iff₀ rpos]
    constructor <;> linarith
  have hpos := peak_pos (b:=b) (c:=c) (p:=p) (q:=q) (s:=s)
    (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith)
  have he : Eig T r (x b c p q s) := by
    apply eigT
    · unfold p s b; field_simp; ring
    · unfold p q; field_simp; unfold c b; unfold f at hf; linear_combination hf
    · rfl
    · unfold p; field_simp
    · change (r^2-1)*c-b = 0 at hf
      unfold q
      linear_combination -hf
    · unfold s; field_simp
  refine ⟨x b c p q s, ⟨rfl, hpos.1, r, rpos, he⟩, hpos.2, ?_⟩
  obtain ⟨e1,e2,e3⟩ := totals b c p q s
  rw [e1,e2,e3, Real.sqrt_le_iff, Real.sqrt_pos]
  have ub := sqBox hb (by norm_num)
  have uc := sqBox hc (by norm_num)
  have up := sqBox hp (by norm_num)
  have uq := sqBox hq (by norm_num)
  have us := sqBox hs (by norm_num)
  refine ⟨⟨?_,?_⟩, ⟨?_,?_,?_⟩, ?_⟩ <;> linarith

lemma witnessH : ∃ v, Perron H v ∧ Peak v ∧
    4.019 ≤ total v ∧ 1.448 ≤ length₂ v ∧
    1.316 ≤ ∑ i ∈ part, v i := by
  let f := fun r : ℝ => (r^2-1)*((r^2-7)/2)-1
  obtain ⟨r, hr, hf⟩ := intermediate_value_Icc (a := (2.704926 : ℝ)) (b := 2.704927)
    (by norm_num) (f := f) (by unfold f; fun_prop) (show (0 : ℝ) ∈ _ from
      ⟨by norm_num [f], by norm_num [f]⟩)
  change 2.704926 ≤ r ∧ r ≤ 2.704927 at hr
  have rpos : 0 < r := by linarith
  have hz := sqBox hr (by norm_num)
  let b := (r^2-7)/2
  let p := r*b
  let s := 1/r
  have hb : 0.1583 ≤ b ∧ b ≤ 0.1584 := by unfold b; constructor <;> linarith
  have hp : 0.428 ≤ p ∧ p ≤ 0.429 := by
    have := mulBox hr hb (by norm_num) (by norm_num)
    unfold p
    constructor <;> linarith
  have hs : 0.3696 ≤ s ∧ s ≤ 0.3698 := by
    unfold s
    rw [le_div_iff₀ rpos, div_le_iff₀ rpos]
    constructor <;> linarith
  have hpos := peak_pos (b:=b) (c:=b) (p:=p) (q:=p) (s:=s)
    (by constructor <;> linarith) (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith)
  change (r^2-1)*b-1 = 0 at hf
  have e : 1+b = r*p := by unfold p; linear_combination -hf
  have he : Eig H r (x b b p p s) := by
    apply eigH _ rfl rfl e e
    · unfold s; field_simp
    · unfold s; field_simp
      have eh : 2*b = r^2-7 := by unfold b; ring
      linear_combination -2*e + eh
  refine ⟨x b b p p s, ⟨rfl, hpos.1, r, rpos, he⟩, hpos.2, ?_⟩
  obtain ⟨e1,e2,e3⟩ := totals b b p p s
  rw [e1,e2,e3, Real.le_sqrt (by norm_num) (by positivity)]
  have ub := sqBox hb (by norm_num)
  have up := sqBox hp (by norm_num)
  have us := sqBox hs (by norm_num)
  refine ⟨?_,?_,?_⟩ <;> linarith

-- A property constant across each edge is constant on the graph.
def Connected (G : Graph) :=
  ∀ P : V → Prop, (∀ i j, j ∈ G i → (P i ↔ P j)) → ∀ i, P i ↔ P 0

theorem connectedT : Connected T := by
  intro P h
  have e3 : P 3 ↔ P 0 := h 3 0 (by decide)
  have e1 := (h 1 3 (by decide)).trans e3
  have e4 := (h 4 1 (by decide)).trans e1
  have e2 := (h 2 4 (by decide)).trans e4
  have e5 : P 5 ↔ P 0 := h 5 0 (by decide)
  have e6 : P 6 ↔ P 0 := h 6 0 (by decide)
  have e7 : P 7 ↔ P 0 := h 7 0 (by decide)
  have e8 : P 8 ↔ P 0 := h 8 0 (by decide)
  have e9 : P 9 ↔ P 0 := h 9 0 (by decide)
  intro i
  fin_cases i <;> first | exact Iff.rfl | assumption

theorem connectedH : Connected H := by
  intro P h
  have e3 : P 3 ↔ P 0 := h 3 0 (by decide)
  have e1 := (h 1 3 (by decide)).trans e3
  have e4 : P 4 ↔ P 0 := h 4 0 (by decide)
  have e2 := (h 2 4 (by decide)).trans e4
  have e5 : P 5 ↔ P 0 := h 5 0 (by decide)
  have e6 : P 6 ↔ P 0 := h 6 0 (by decide)
  have e7 : P 7 ↔ P 0 := h 7 0 (by decide)
  have e8 : P 8 ↔ P 0 := h 8 0 (by decide)
  have e9 : P 9 ↔ P 0 := h 9 0 (by decide)
  intro i
  fin_cases i <;> first | exact Iff.rfl | assumption

lemma contact {v w : Vec} (hv : ∀ i, 0 < v i) :
    ∃ (d : ℝ) (k : V), w k = d * v k ∧ ∀ i, w i ≤ d * v i := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => w i / v i)
    Finset.univ_nonempty
  exact ⟨_, k, (div_mul_cancel₀ _ (hv k).ne').symm,
    fun i => (div_le_iff₀ (hv i)).mp (hk i (Finset.mem_univ i))⟩

lemma comparison {G : Graph} {r t : ℝ} {v w : Vec} (ev : Eig G r v) (ew : Eig G t w)
    {d : ℝ} {k : V} (eq : w k = d * v k) (le : ∀ i, w i ≤ d * v i) :
    t * w k ≤ r * w k := by
  calc
    _ = ∑ j ∈ G k, w j := (ew k).symm
    _ ≤ ∑ j ∈ G k, d * v j := Finset.sum_le_sum fun j _ => le j
    _ = _ := by rw [← Finset.mul_sum, ev k, eq]; ring

theorem unique {G : Graph} (hg : legal G) (hc : Connected G)
    {v w : Vec} (hv : Perron G v) (hw : Perron G w) : w = v := by
  obtain ⟨v0,pv,r,_,ev⟩ := hv
  obtain ⟨w0,pw,t,_,ew⟩ := hw
  obtain ⟨d,k,eq,le⟩ := contact (w := w) pv
  obtain ⟨_,a,e,l⟩ := contact (w := v) pw
  have tr : t = r := le_antisymm
    ((mul_le_mul_iff_left₀ (pw k)).mp (comparison ev ew eq le))
    ((mul_le_mul_iff_left₀ (pv a)).mp (comparison ew ev e l))
  subst t
  have step (i j : V) (h : j ∈ G i) (hi : w i = d * v i) : w j = d * v j := by
    by_contra hn
    have lt := Finset.sum_lt_sum (s := G i) (fun u _ => le u) ⟨j,h,lt_of_le_of_ne (le j) hn⟩
    rw [ew i, ← Finset.mul_sum, ev i, hi] at lt
    linarith
  have same := hc (fun i => w i = d * v i)
    (fun i j h => ⟨step i j h, step j i ((hg i j).1.mp h)⟩)
  have at0 := (same k).mp eq
  have hd : d = 1 := by simpa [w0,v0] using at0.symm
  funext i
  simpa [hd] using (same i).mpr at0

-- Every real eigenvalue is bounded above by that of a positive eigenvector.
theorem largest {G : Graph} {v w : Vec} {r t : ℝ}
    (pv : ∀ i, 0 < v i) (ev : Eig G r v) (ew : Eig G t w)
    (nw : ∃ i, w i ≠ 0) : t ≤ r := by
  have aux (u : Vec) (eu : Eig G t u) (i : V) (hi : 0 < u i) : t ≤ r := by
    obtain ⟨d,k,eq,le⟩ := contact (w := u) pv
    have hd := pos_of_mul_pos_left (hi.trans_le (le i)) (pv i).le
    have hk : 0 < u k := eq.symm ▸ mul_pos hd (pv k)
    exact (mul_le_mul_iff_left₀ hk).mp (comparison ev eu eq le)
  obtain ⟨i,hi⟩ := nw
  rcases hi.lt_or_gt with h|h
  · exact aux (fun j => -w j) (by intro j; simp [Finset.sum_neg_distrib, ew j]) i
      (neg_pos.mpr h)
  · exact aux w ew i h

def wins (A : Finset V) (v w : Vec) :=
  score A w (length₂ w) < score A v (length₂ v) ∧
  score A w 1 < score A v 1 ∧
  score A w (total w) < score A v (total v)

lemma six {v w : Vec} (v0 : v 0 = 1) (w0 : w 0 = 1)
    (vt : 0 < total v ∧ total v ≤ 3.914) (vl : 0 < length₂ v ∧ length₂ v ≤ 1.46)
    (vp : ∑ i ∈ part, v i ≤ 1.295) (wt : 4.019 ≤ total w) (wl : 1.448 ≤ length₂ w)
    (wp : 1.316 ≤ ∑ i ∈ part, w i) : wins Finset.univ v w ∧ wins part v w := by
  have ac : (Finset.univ : Finset V).card = 10 := by decide
  have pc : part.card = 3 := by decide
  have wt' : 0 < total w := by linarith
  have wl' : 0 < length₂ w := by linarith
  simp only [wins, score_eq _ v _ v0, score_eq _ w _ w0, ac, pc, Nat.cast_ofNat,
    div_one]
  unfold total at *
  refine ⟨⟨lt_trans (b:=4.15) ?_ ?_, ?_, lt_trans (b:=1.52) ?_ ?_⟩,
    ⟨lt_trans (b:=1.165) ?_ ?_, ?_, lt_trans (b:=0.43) ?_ ?_⟩⟩ <;>
    first | (apply (div_lt_iff₀ wl').mpr; linarith)
          | (apply (lt_div_iff₀ vl.1).mpr; linarith)
          | (apply (div_lt_iff₀ wt').mpr; linarith)
          | (apply (lt_div_iff₀ vt.1).mpr; linarith)
          | linarith

theorem counterexample :
    legal T ∧ Connected T ∧ legal H ∧ Connected H ∧
    (∃ v, Perron T v) ∧ (∃ w, Perron H w) ∧
    ∀ v w, Perron T v → Perron H w →
      Peak v ∧ Peak w ∧ wins Finset.univ v w ∧ wins part v w := by
  obtain ⟨v,hv,mv,vt,vl,vp⟩ := witnessT
  obtain ⟨w,hw,mw,wt,wl,wp⟩ := witnessH
  refine ⟨graphs.1, connectedT, graphs.2, connectedH, ⟨v,hv⟩, ⟨w,hw⟩, ?_⟩
  intro a b ha hb
  rw [unique graphs.1 connectedT hv ha, unique graphs.2 connectedH hw hb]
  exact ⟨mv,mw,six hv.1 hw.1 vt vl vp wt wl wp⟩

-- For connected legal graphs, counting from part counts each edge once.
def edges (G : Graph) : ℕ := ∑ i ∈ part, (G i).card

theorem shape :
    part.card = 3 ∧ (Finset.univ \ part).card = 7 ∧
    (∀ i : V, i ∈ part ↔ i.val < 3) ∧ (0 : V) ∈ part ∧
    edges T = 9 ∧ edges H = 9 ∧ H 0 = Finset.univ \ part ∧
    ∀ i : V, i ∉ part → (H i).card = 1 ∨ (H i).card = 2 := by
  decide +kernel

-- A necessary consequence of the proposed maximum, even with the root fixed.
theorem refutation :
    ¬ ∃ w, Perron H w ∧ ∀ G, legal G → Connected G → ∀ v, Perron G v →
      score Finset.univ v (length₂ v) ≤ score Finset.univ w (length₂ w) := by
  rintro ⟨w,hw,bound⟩
  obtain ⟨ht,ct,_,_,⟨v,hv⟩,_,all⟩ := counterexample
  exact (all v w hv hw).2.2.1.1.not_ge (bound T ht ct v hv)

#print axioms shape
#print axioms refutation
#print axioms largest
#print axioms counterexample
end
end TwoMode
