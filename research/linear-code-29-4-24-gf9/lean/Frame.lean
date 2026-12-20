import Invariant
import Mixed

noncomputable section
open Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace Nine
variable {K V : Type} [Field K] [Fintype K] [CharP K 3] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Fintype V]
variable (q : Fintype.card K = 9) (g : Forms K V)
variable (small : ∀ x : V, x ≠ 0 → (zeros g x).card ≤ 5) (dim : finrank K V = 4)

def distinct3 (i j k : I) := i ≠ j ∧ i ≠ k ∧ j ≠ k
def apart (i j k l : I) := l ≠ i ∧ l ≠ j ∧ l ≠ k

include q small dim

lemma triple_line {i j k : I} (h : distinct3 i j k) {d : V} (nd : d ≠ 0)
    (di : g i d = 0) (dj : g j d = 0) (dk : g k d = 0)
    (w : V) (wi : g i w = 0) (wj : g j w = 0) (wk : g k w = 0) :
    ∃ t : K, w = t • d := by
  let S := vanish g {i,j,k}
  have hd : d ∈ S := by simp [S,mem_vanish,insert_subset_iff,di,dj,dk]
  have hw : w ∈ S := by simp [S,mem_vanish,insert_subset_iff,wi,wj,wk]
  let f : K → S := fun t => ⟨t • d,S.smul_mem t hd⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro t u e
      exact smul_left_injective K nd (congrArg Subtype.val e)
    · have h3 : ({i,j,k} : Finset I).card = 3 := by simp [h.1,h.2.1,h.2.2]
      rw [Module.card_eq_pow_finrank (K:=K) (V:=↥S)]
      unfold S
      rw [rank_small q g small dim _ h3.le,h3]
      simp
  obtain ⟨t,e⟩ := hf.surjective ⟨w,hw⟩
  exact ⟨t,congrArg Subtype.val e.symm⟩

lemma axis {i j k : I} (h : distinct3 i j k) :
    ∃ a, g i a = 1 ∧ g j a = 0 ∧ g k a = 0 := by
  have h2 : ({j,k} : Finset I).card = 2 := by simp [h.2.2]
  have h3 : ({i,j,k} : Finset I).card = 3 := by simp [h.1,h.2.1,h.2.2]
  have n : ¬vanish g {j,k} ≤ vanish g {i,j,k} := by
    intro e
    have m := Submodule.finrank_mono e
    rw [rank_small q g small dim _ (by omega),rank_small q g small dim _ h3.le,h2,h3] at m
    omega
  change ¬(∀ ⦃x : V⦄, x ∈ vanish g {j,k} → x ∈ vanish g {i,j,k}) at n
  push Not at n
  obtain ⟨x,hx,hx'⟩ := n
  simp only [mem_vanish,insert_subset_iff,singleton_subset_iff,mem_zeros] at hx hx'
  have hne : g i x ≠ 0 := fun e => hx' ⟨e,hx⟩
  exact ⟨(g i x)⁻¹ • x, by simp [map_smul,smul_eq_mul,hne,hx.1,hx.2]⟩

lemma make_axes {i j k : I} (h : distinct3 i j k) {d : V}
    (di : g i d = 0) (dj : g j d = 0) (dk : g k d = 0) :
    ∃ a b c, axes g i j k a b c d := by
  obtain ⟨a,ia,ja,ka⟩ := axis q g small dim h
  obtain ⟨b,jb,ib,kb⟩ := axis q g small dim
    (show distinct3 j i k from ⟨Ne.symm h.1,h.2.2,h.2.1⟩)
  obtain ⟨c,kc,ic,jc⟩ := axis q g small dim
    (show distinct3 k i j from ⟨Ne.symm h.2.1,Ne.symm h.2.2,h.1⟩)
  exact ⟨a,b,c,⟨ia,ib,ic,di⟩,⟨ja,jb,jc,dj⟩,⟨ka,kb,kc,dk⟩⟩

lemma spans {i j k : I} (h : distinct3 i j k) {a b c d : V} (nd : d ≠ 0)
    (axes' : axes g i j k a b c d) (v : V) :
    ∃ x y z t : K, v = x • a + y • b + z • c + t • d := by
  obtain ⟨⟨ia,ib,ic,id'⟩,⟨ja,jb,jc,jd⟩,⟨ka,kb,kc,kd⟩⟩ := axes'
  let w := v - (g i v • a + g j v • b + g k v • c)
  obtain ⟨t,ht⟩ := triple_line q g small dim h nd id' jd kd w
    (by simp [w,ia,ib,ic]) (by simp [w,ja,jb,jc]) (by simp [w,ka,kb,kc])
  exact ⟨g i v,g j v,g k v,t,by rw [← ht]; unfold w; abel⟩

-- A fourth or fifth good plane forces a direction of invariance.
lemma kill {i j k l : I} (h : distinct3 i j k) {a b c d : V} (nd : d ≠ 0)
    (ax : axes g i j k a b c d)
    (gi : good g i) (gj : good g j) (gk : good g k) (gl : good g l)
    (na : g l a ≠ 0) (nb : g l b ≠ 0) (nc : g l c ≠ 0)
    (base : g l d = 0 ∨ ∀ x y z : K, powerSum g (x • a+y • b+z • c) = 0) : False := by
  let A := form4 g a b c d
  let B := form4 g a c b d
  let C := form4 g a d b c
  let D := form4 g b c a d
  let E := form4 g b d a c
  let F := form4 g c d a b
  let p := -(g l b)/g l a
  let r := -(g l c)/g l a
  let s := -(g l d)/g l a
  have van (x y z t : K) (he : x = p*y+r*z+s*t) :
      x*y*z*t*six A B C D E F x y z t = 0 := by
    have eq : g l (x • a+y • b+z • c+t • d) = 0 := by
      simp only [map_add,map_smul,smul_eq_mul,he,p,r,s]
      field_simp
      ring
    have bz : powerSum g (x • a+y • b+z • c) = 0 := by
      rcases base with e|e
      · exact gl _ (by simpa only [map_add (g l) (_ + _ + _ : V) _,map_smul,e,smul_zero,add_zero] using eq)
      · exact e x y z
    rw [← mixed g a b c d, on_axes g i j k a b c d ax gi gj gk, gl _ eq,bz,sub_zero]
  have he := coeff_vanish q A B C D E F p r s
    (div_ne_zero (neg_ne_zero.mpr nb) na) (div_ne_zero (neg_ne_zero.mpr nc) na) van
  have const (x y z t : K) :
      powerSum g (x • a+y • b+z • c+t • d) = powerSum g (x • a+y • b+z • c) := by
    apply sub_eq_zero.mp
    rw [← on_axes g i j k a b c d ax gi gj gk, mixed]
    exact mul_eq_zero_of_right _ (he x y z t)
  apply no_dir q g small dim d nd
  intro v u
  obtain ⟨x,y,z,t,rfl⟩ := spans q g small dim h nd ax v
  rw [add_assoc, ← add_smul, const, const]
end Nine
