import BoxCount4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

def rad (p : ℕ) := (p/1000000).sqrt
def side (p : ℕ) := 2^30*(p.sqrt+1)
def pad (p : ℕ) := (3000000*p).sqrt+1
noncomputable def small (p : ℕ) [Fact p.Prime] :=
  (box (-(rad p:ℤ)-1) (rad p)).image (fun z => (z.1:ZMod p)/z.2)

variable [Fact p.Prime]

lemma small_card (hp : 1000000≤p) : 1000000* #(small p)≤9*p := by
  have h : #(small p) ≤ #(box (-(rad p:ℤ)-1) (rad p)) := card_image_le
  rw [box_card,show ((rad p:ℤ)-(-↑(rad p)-1)).toNat=2*rad p+1 by omega] at h
  have h₁ : 1≤rad p := Nat.le_sqrt'.mpr (by omega)
  have h₂ : rad p^2≤p/1000000 := Nat.le_sqrt'.mp le_rfl
  nlinarith [Nat.pow_le_pow_left (show 2*rad p+1≤3*rad p by omega) 2,
    show 1000000*(p/1000000)≤p by omega]

lemma small_from_bound (hv : (x:ZMod p)=v*y) (hl : 0<len x y) (h : len x y≤(↑(p/1000000):ℤ)) :
    v ∈ small p := by
  have bound (z : ℤ) (hz : z^2≤(↑(p/1000000):ℤ)) : |z|≤(rad p:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.le_sqrt'.mpr (show z.natAbs^2≤p/1000000 by
      exact_mod_cast (show (z.natAbs:ℤ)^2≤(↑(p/1000000):ℤ) by simpa))
  have hx := bound x (by unfold len at h; nlinarith)
  have hy := bound y (by unfold len at h; nlinarith)
  have hlt : (rad p:ℤ)<p := by
    have hh : rad p^2≤p/1000000 := Nat.le_sqrt'.mp le_rfl
    have hp := (Fact.out : p.Prime).pos
    have : rad p≤(rad p)^2 := Nat.le_self_pow (by decide) _
    omega
  have nz (a : ℤ) (ha : |a|≤rad p) (h : (a:ZMod p)=0) : a=0 := by
    by_contra hn
    have hh := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have hd := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hh
    rw [← Int.natCast_natAbs] at ha
    simp at hd
    omega
  have hh : (y:ZMod p)≠0 := by
    intro he
    have ha := nz y hy he
    have hb := nz x hx (by rw [hv,he,mul_zero])
    simp [len,ha,hb] at hl
  rw [abs_le] at hx hy
  refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_Ioc.mpr ?_,mem_Ioc.mpr ?_⟩,?_⟩
  · dsimp;omega
  · dsimp;omega
  dsimp; rw [hv,mul_div_cancel_right₀ _ hh]

lemma large_cover (h : v ∉ small p) : covers v (pad p) := by
  apply cover_of (Fact.out : p.Prime).pos
  intro x y hl hv
  have ht : (p:ℤ)<1000000*len x y := by
    by_contra! he
    have hu : len x y ≤ (↑(p/1000000):ℤ) := by omega
    have hw : (p/1000000:ℕ)<p := by have := (Fact.out : p.Prime).pos;omega
    exact h (small_from_bound hv hl hu)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ht.le (Int.natCast_nonneg p)]


end FourSquareRefinement.Boxes
