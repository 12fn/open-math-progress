import Rank
namespace HeightSwitch.Tail
open Descent OMA.S_oeis_a259899 Set Filter Topology
noncomputable section

def event (f : ℝ → ℝ) (ε : ℕ → ℝ) (L : ℕ) :=
  {a : ℝ | ∃ z : ℤ, 0 < (L:ℝ)^2*a+f a-z ∧ (L:ℝ)^2*a+f a-z < ε L}

lemma event_open {f : ℝ → ℝ} (hf : Continuous f) (ε : ℕ → ℝ) (L : ℕ) :
    IsOpen (event f ε L) := by
  rw [isOpen_iff_forall_mem_open]
  rintro a ⟨z,hz⟩
  refine ⟨(fun x => (L:ℝ)^2*x+f x-z) ⁻¹' Ioo 0 (ε L),fun x h => ⟨z,h⟩,
    isOpen_Ioo.preimage (by fun_prop),hz⟩

lemma reach {f : ℝ → ℝ} (hf : Continuous f) {ε : ℕ → ℝ} (he : ∀ i, 0 < ε i)
    {u v : ℝ} (hu : u < v) (N : ℕ) :
    ∃ L ≥ N, ∃ a ∈ Icc u v, a ∈ event f ε L := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((3+f u-f v)/(v-u))
  let L := max M N
  have hl : (M:ℝ) ≤ (L:ℝ)^2 := by
    exact_mod_cast (le_max_left M N).trans (Nat.le_self_pow (by decide : 2 ≠ 0) L)
  let g (x : ℝ) := (L:ℝ)^2*x+f x
  have hd : g u + 3 < g v := by
    unfold g
    linarith only [(div_lt_iff₀ (sub_pos.mpr hu)).mp (hM.trans_le hl)]
  let z : ℤ := ⌊g u⌋ + 1
  obtain ⟨d,h₁,h₂⟩ := exists_between (lt_min (he L) (by norm_num : (0:ℝ)<1))
  have hmem : (z:ℝ)+d ∈ Icc (g u) (g v) := by
    unfold z
    push_cast
    constructor <;> linarith only [hd,h₁,(lt_min_iff.mp h₂).2,Int.floor_le (g u),
      Int.lt_floor_add_one (g u)]
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hu.le
    (show ContinuousOn g (Icc u v) by unfold g; fun_prop) hmem
  refine ⟨L,le_max_right _ _,x,hx,z,?_⟩
  change 0 < g x-z ∧ g x-z < ε L
  rw [hx',add_sub_cancel_left]
  exact ⟨h₁,(lt_min_iff.mp h₂).1⟩

theorem arbitrarily_close {f : ℝ → ℝ} (hf : Continuous f) {ε : ℕ → ℝ} (he : ∀ i, 0 < ε i) :
    Dense {a | ∀ N : ℕ, ∃ L ≥ N, a ∈ event f ε L} := by
  let U (N : ℕ) := ⋃ L ≥ N, event f ε L
  have ho (N : ℕ) : IsOpen (U N) :=
    isOpen_iUnion fun L => isOpen_iUnion fun _ => event_open hf ε L
  have hd (N : ℕ) : Dense (U N) := by
    apply dense_iff_exists_between.mpr
    intro x y hxy
    obtain ⟨u,hx,hu⟩ := exists_between hxy
    obtain ⟨v,hv,hy⟩ := exists_between hu
    obtain ⟨L,hL,a,ha,h⟩ := reach hf he hv N
    exact ⟨a,mem_iUnion₂.mpr ⟨L,hL,h⟩,hx.trans_le ha.1,ha.2.trans_lt hy⟩
  apply (dense_iInter_of_isOpen ho hd).mono
  intro a ha N
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (mem_iInter.mp ha N)
  exact ⟨i,hi,h⟩
lemma shift_cont {s : ℝ} (hl : 2 ≤ s) (hu : s ≤ 3) : ContinuousAt shiftQ s := by
  have hp : 0 < s := by linarith
  have hG (j : ℕ) : ContinuousAt (G j) s := (G_deriv j hp).continuousAt
  have hc : ContinuousAt curvature s := by unfold curvature; fun_prop
  have hb : ContinuousAt bias s := by unfold bias; fun_prop
  exact ContinuousAt.add (show ContinuousAt (fun u : ℝ => 5*u/2) s by fun_prop)
    (hb.div hc (curvature_neg hl hu).ne)

def clamp (x : ℝ) := max (1/3) (min x (1/2))
def offset (x : ℝ) := -x*shiftQ (clamp x)⁻¹

lemma offset_cont : Continuous offset := by
  rw [continuous_iff_continuousAt]
  intro x
  have hl : 1/3 ≤ clamp x := le_max_left _ _
  have hu : clamp x ≤ 1/2 := max_le (by norm_num) (min_le_right _ _)
  have hp : 0 < clamp x := by linarith
  have h1 : 2 ≤ (clamp x)⁻¹ := (le_inv_comm₀ (by norm_num) hp).mpr (by simpa using hu)
  have h2 : (clamp x)⁻¹ ≤ 3 := (inv_le_comm₀ hp (by norm_num)).mpr (by simpa using hl)
  have hc : ContinuousAt clamp x := by unfold clamp; fun_prop
  have ht : ContinuousAt (shiftQ ∘ clamp⁻¹) x := ContinuousAt.comp (f := clamp⁻¹) (shift_cont h1 h2) (hc.inv₀ hp.ne')
  exact continuousAt_id.neg.mul ht

lemma offset_eq {x : ℝ} (hx : x ∈ Icc (1/3:ℝ) (1/2)) (L : ℕ) :
    arg x⁻¹ L = (L:ℝ)^2*x + offset x := by
  rw [arg,offset,clamp,min_eq_left hx.2,max_eq_right hx.1,div_inv_eq_mul]
  ring

theorem tiny_dense {u v : ℝ} (hu : 1/3 ≤ u) (hv : v ≤ 1/2) (huv : u < v) :
    ∃ a ∈ Ioo u v, ∀ N : ℕ, ∃ L ≥ N, (L:ℝ)^2*level a⁻¹ L < 1/100 := by
  obtain ⟨a,ha,h⟩ := (arbitrarily_close offset_cont
    (show ∀ i : ℕ, 0 < (1/100)/((i:ℝ)^2+1) by intro i; positivity)).exists_between huv
  refine ⟨a,h,?_⟩
  intro N
  obtain ⟨L,hL,z,hl,hr⟩ := ha N
  refine ⟨L,hL,?_⟩
  have hx : a ∈ Icc (1/3:ℝ) (1/2) := ⟨hu.trans h.1.le,h.2.le.trans hv⟩
  rw [level,offset_eq hx,frac]
  set y := (L:ℝ)^2*a + offset a
  have hb : (z:ℝ) < y := sub_pos.mp hl
  have hc : (z:ℝ)+1 ≤ ⌈y⌉ := by
    have hi : z < ⌈y⌉ := by exact_mod_cast hb.trans_le (Int.le_ceil y)
    exact_mod_cast hi
  have hf := (lt_div_iff₀ (by positivity : 0 < (L:ℝ)^2+1)).mp hr
  linarith only [hf,hl,mul_le_mul_of_nonneg_left hc (sq_nonneg (L:ℝ))]

end
end HeightSwitch.Tail
