import Clip
import Area
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def weightAt (E : Finset ℕ) (b x i : ℕ) := i ∈ E ∧ 4*X b ≤ 2^x*g i

def betweenCount (E : Finset ℕ) (i j : ℕ) := ignored E j - ignored E (i+1)

theorem weightAt.count {E : Finset ℕ} {b x i : ℕ} (hm : weightAt E b x i) :
    ignored E (i+1) = ignored E i + 1 := by rw [next_ignored, if_pos hm.1]

theorem between_exact {E : Finset ℕ} {i j : ℕ} (hij : i < j) :
    ignored E j = ignored E (i+1) + betweenCount E i j := by
  have := mono_ignored E (show i+1 ≤ j from hij)
  unfold betweenCount
  omega

theorem between_split {E : Finset ℕ} {b x i u v j : ℕ} (hi : i < u) (hu : u ≤ v)
    (hv : v < j) (hm : weightAt E b x v) :
    betweenCount E i j = betweenCount E i u + betweenCount E v j +
      (ignored E v - ignored E u) + 1 := by
  have := mono_ignored E (show i+1 ≤ u from hi)
  have := mono_ignored E hu
  have := mono_ignored E (show v+1 ≤ j from hv)
  have := hm.count
  unfold betweenCount
  omega

theorem middle_spread {E S : Finset ℕ} {b k N z x : ℕ} (hk : S.card = k+1)
    (hm : ∀ i ∈ S, weightAt E b x i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i < j →
      N^2 ≤ (z+z)^2+5*betweenCount E i j*z*z) :
    ∃ u ∈ S, ∃ v ∈ S, u ≤ v ∧ k*(N^2+z^2) ≤ 5*(ignored E v-ignored E u)*z^2 := by
  let f := fun i => 5*ignored E i*z^2
  have hf : ∀ i ∈ S, ∀ j ∈ S, i < j → f i + (N^2+z^2) ≤ f j := by
    intro i hi j hj hij
    have he := between_exact (E:=E) hij
    rw [(hm i hi).count] at he
    unfold f
    rw [he]
    linarith only [hg i hi j hj hij]
  obtain ⟨u,hu,v,hv,huv,hh⟩ := spread f (show k < S.card by omega) hf
  refine ⟨u,hu,v,hv,huv,?_⟩
  have he : ignored E v = ignored E u + (ignored E v-ignored E u) := by
    have := mono_ignored E huv
    omega
  unfold f at hh
  rw [he] at hh
  linarith only [hh]

theorem bound_mass {P D S N d : ℕ} (hp : 0 < P) (hnd : d ≤ N) (hN : 4 ≤ N)
    (hc : 2^N * D ≤ P) (hs : 16*P^2 ≤ (P+D)*2^d*(D+S)) :
    14*P < 2^d*S := by
  have hd := (Nat.mul_le_mul_right D
    (Nat.pow_le_pow_right (by decide : 0 < 2) hnd)).trans hc
  have hu : 16*D ≤ P := (Nat.mul_le_mul_right D
    (Nat.pow_le_pow_right (by decide : 0 < 2) hN)).trans hc
  by_contra! hl
  have hq : 2^d * (D+S) ≤ 15*P := by rw [mul_add]; omega
  have hv : 16*(P+D)*(2^d*(D+S)) ≤ 17*P*(15*P) :=
    Nat.mul_le_mul (by omega) hq
  nlinarith only [hv,hs,sq_pos_of_pos hp]

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem inside_mass {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2^N * expense E b n ≤ X b) (hx : 2 ≤ x) (hy : 3 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n) (hxy : x+y ≤ N)
    (hi' : i = b ∨ weightAt E b x i) (hj : weightAt E b y j) :
    14*X b < 2^(x+y) * ∑ w ∈ bucket E (i+1) j, g w := by
  let D := expense E b n
  let S := ∑ w ∈ bucket E (i+1) j, g w
  let r := if i = b then X b else g i
  have hb := h.bucket_grow E (u:=i+1) (by omega) ij hi.le
  have hk := mono_kept E b hi.le
  have hm : r*g j ≤ (X b+D)*(D+S) := by
    unfold r
    split
    · rename_i he
      subst i
      have h0 : H (b+1) = 10 := by rw [H,reset h.pos h.start]; unfold X; omega
      have := (h.hstep ij hi).2
      apply Nat.mul_le_mul (Nat.le_add_right _ _)
      unfold S D expense
      omega
    · have hu : b < i := by omega
      have := (h.hstep hu (ij.trans hi)).1
      apply (h.separation hu ij hi).trans
      apply Nat.mul_le_mul
      · unfold D expense X; omega
      · unfold D S expense; omega
  have hv : 4*X b ≤ 2^x * r := by
    unfold r
    split
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hx)
    · exact (hi'.resolve_left (by assumption)).2
  apply bound_mass (by unfold X; omega) hxy (by omega) hc
  calc
    _ = (4*X b)*(4*X b) := by ring
    _ ≤ (2^x*r)*(2^y*g j) := Nat.mul_le_mul hv hj.2
    _ = 2^(x+y)*(r*g j) := by rw [pow_add]; ring
    _ ≤ 2^(x+y)*((X b+D)*(D+S)) := Nat.mul_le_mul_left _ hm
    _ = (X b+D)*2^(x+y)*(D+S) := by ring

end Cycle
end ZeroSpacing

