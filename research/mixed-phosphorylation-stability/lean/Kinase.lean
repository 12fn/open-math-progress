import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Polynomial Filter Topology
noncomputable section
namespace Kinase

def R : ℂ := ⟨1/100, 27/20⟩
def L : ℂ := ⟨-1/100, 27/20⟩

theorem reflect (p : ℂ[X]) (h : Complex.normSq (p.eval R) < Complex.normSq (p.eval L)) :
    ∃ z : ℂ, 0 < z.re ∧ p.eval z = 0 := by
  by_contra! hn
  apply (not_le.mpr h)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots L,
      (IsAlgClosed.splits p).eval_eq_prod_roots R, map_mul, map_mul,
      ← Multiset.prod_hom _ Complex.normSq, ← Multiset.prod_hom _ Complex.normSq,
      Multiset.map_map, Multiset.map_map]
  apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
  apply Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => Complex.normSq_nonneg _)
  intro z hz
  have hz' : p.eval z = 0 := (Polynomial.mem_roots (by rintro rfl; simp at hz)).mp hz
  have hle : z.re ≤ 0 := le_of_not_gt (fun hp => hn z hp hz')
  simp only [Function.comp_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, R, L]
  linarith

-- h = 1/k, a = x1, B = 100 f, T = 100 x5, D = 3 f, E = 3 x8.
def test {A : Type*} [CommRing A] (z h a B T D E u v w : A) : A :=
  let b := z+1
  let x := h*((z+2)*b+a*(b+1))
  let l := (z*x+(z+1)*b)*w
  let M := z*(z+v+T)+B*(z+u)
  let N := B-z*T*l
  (z*(z+101+E)*l + D*(z*(x+b+1+l)+1))*M + (z*E-u*D)*N

def value (z : ℂ) (h a B T D E : ℝ) :=
  test z (h:ℂ) a B T D E (9/10) (19/10) (1/100)

theorem find_root (h a B T D E : ℝ)
    (hs : Complex.normSq (value R h a B T D E) < Complex.normSq (value L h a B T D E)) :
    ∃ z : ℂ, 0 < z.re ∧ value z h a B T D E = 0 := by
  let p : ℂ[X] := test X (C h) (C a) (C B) (C T) (C D) (C E) (C (9/10)) (C (19/10)) (C (1/100))
  have he (z : ℂ) : p.eval z = value z h a B T D E := by
    simp [p, value, test, eval_add, eval_sub, eval_mul]
    rw [mul_comm (E:ℂ) z, mul_comm (T:ℂ) z]
  rw [← he, ← he] at hs
  simpa only [he] using reflect p hs

def f (q : ℝ) := 2063/450 - 1009*q/900
def d (q : ℝ) := 19*q/(900*f q)
def g (q : ℝ) := 101*q/(300*f q)
def a (q : ℝ) := 6029/225 - 2809*q/900 - 322*q/(900*f q)
def h (q : ℝ) := a q / (2*q)
def score (z : ℂ) (q : ℝ) :=
  Complex.normSq (value z (h q) (a q) (100*f q) (100*d q) (3*f q) (3*g q))

theorem limit_test : score R 4 < score L 4 := by
  norm_num [score, h, a, f, d, g, value, test, R, L, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im]

theorem choose_flux :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ < K →
      ∃ q : ℝ, 0 < q ∧ 0 < f q ∧ 0 < h q ∧ 1/h q + 2*q = K ∧ score R q < score L q := by
  have hf : f 4 ≠ 0 := by norm_num [f]
  have hc : ContinuousAt h 4 := by
    unfold h a
    have cf : ContinuousAt f 4 := by unfold f; fun_prop
    fun_prop (disch := positivity)
  have cs (z : ℂ) : ContinuousAt (score z) 4 := by
    have cf : ContinuousAt f 4 := by unfold f; fun_prop
    unfold score value test d g a
    fun_prop (disch := positivity)
  have h4 : h 4 = 0 := by norm_num [h,a,f]
  have ev : ∀ᶠ q : ℝ in 𝓝[<] 4, 0 < q ∧ 0 < h q ∧ score R q < score L q := by
    have et := (cs R).eventually_lt (cs L) limit_test
    have ep : ∀ᶠ q : ℝ in 𝓝 4, 0 < q := lt_mem_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, (ep.and et).filter_mono nhdsWithin_le_nhds]
      with q hq aux
    change q < 4 at hq
    obtain ⟨hq',h2⟩ := aux
    have hfq : 1/10 < f q := by unfold f; linarith
    have hf0 : 0 < f q := by linarith
    refine ⟨hq',div_pos ?_ (by positivity : 0 < 2*q),h2⟩
    unfold a
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hq) hf0]
  obtain ⟨l,hl,ok⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp ev
  change l < 4 at hl
  obtain ⟨pl,phl,_⟩ := ok (Set.left_mem_Ico.mpr hl)
  refine ⟨1/h l + 2*l,by positivity,?_⟩
  intro K hK
  let F := fun q => (K-2*q)*h q
  have cf : ContinuousOn F (Set.Icc l 4) := by
    apply continuousOn_of_forall_continuousAt
    intro q hq
    have hq0 := pl.trans_le hq.1
    have hf0 : 0 < f q := by unfold f; linarith [hq.2]
    have cff : ContinuousAt f q := by unfold f; fun_prop
    unfold F h a
    fun_prop (disch := positivity)
  have ex : (1:ℝ) ∈ Set.Icc (F 4) (F l) := by
    constructor
    · simp [F,h4]
    · exact ((div_lt_iff₀ phl).mp (by linarith : 1/h l < K-2*l)).le
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc' hl.le cf ex
  have ht : q < 4 := lt_of_le_of_ne hq.2 (by rintro rfl; simp [F,h4] at he)
  obtain ⟨pq,ph,sc⟩ := ok (show q ∈ Set.Ico l 4 from ⟨hq.1,ht⟩)
  have he' : 1/h q = K-2*q := (div_eq_iff ph.ne').mpr he.symm
  exact ⟨q,pq,by unfold f; linarith,ph,by linarith,sc⟩
