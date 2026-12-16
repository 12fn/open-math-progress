import Direction
namespace A282161.Box
open Finset

def roots (g t : ℕ) (x : ℕ) := (g:ℤ) ∣ 6*((t:ℤ)^4-(x:ℤ)^4)

def p3 (x y z : ℤ) := 6*(x-y)*(x-z)*(y-z)
def p4 (x y z w : ℤ) := p3 x y z*(x-w)*(y-w)*(z-w)
def p5 (x y z w v : ℤ) := p4 x y z w*(x-v)*(y-v)*(z-v)*(w-v)
def f3 (x y z : ℤ) := x^2+y^2+z^2+x*y+x*z+y*z

lemma dvd_three {g t x y z : ℕ} (hx : roots g t x) (hy : roots g t y) (hz : roots g t z) :
    (g:ℤ) ∣ p3 x y z * f3 x y z := by
  unfold roots at *
  convert dvd_sub (dvd_mul_of_dvd_left (dvd_sub hy hx) ((y:ℤ)-z))
    (dvd_mul_of_dvd_left (dvd_sub hz hy) ((x:ℤ)-y)) using 1
  · rfl
  unfold p3 f3
  ring

lemma dvd_four {g t x y z w : ℕ} (hx : roots g t x) (hy : roots g t y)
    (hz : roots g t z) (hw : roots g t w) :
    (g:ℤ) ∣ p4 x y z w * ((x:ℤ)+y+z+w) := by
  have h : ∀ x y z w : ℤ, p4 x y z w * (x+y+z+w) =
      p3 x y z * f3 x y z * ((z-w)*(y-w)) - p3 y z w * f3 y z w * ((x-y)*(x-z)) := by
    intro x y z w
    rw [show p3 x y z * f3 x y z * ((z-w)*(y-w)) - p3 y z w * f3 y z w * ((x-y)*(x-z)) =
      p3 x y z*(y-w)*(z-w)*(f3 x y z-f3 y z w) by unfold p3; ring,
      show f3 x y z-f3 y z w=(x-w)*(x+y+z+w) by unfold f3; ring]
    unfold p4
    ring
  rw [h]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_three hx hy hz) _)
    (dvd_mul_of_dvd_left (dvd_three hy hz hw) _)

lemma dvd_five {g t x y z w v : ℕ} (hx : roots g t x) (hy : roots g t y)
    (hz : roots g t z) (hw : roots g t w) (hv : roots g t v) :
    (g:ℤ) ∣ p5 x y z w v := by
  have h : ∀ x y z w v : ℤ, p5 x y z w v =
      p4 x y z w * (x+y+z+w) * ((y-v)*(z-v)*(w-v)) -
      p4 y z w v * (y+z+w+v) * ((x-y)*(x-z)*(x-w)) := by
    intro x y z w v
    have h₁ : p4 y z w v * ((x-y)*(x-z)*(x-w)) = p4 x y z w * ((y-v)*(z-v)*(w-v)) := by
      unfold p4 p3
      ac_rfl
    rw [mul_right_comm (p4 y z w v),h₁]
    unfold p5
    ring
  rw [h]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_four hx hy hz hw) _)
    (dvd_mul_of_dvd_left (dvd_four hy hz hw hv) _)

lemma block_gap {d x y : ℕ} (hd : 0<d) (he : x/d=y/d) (hn : x≠y) :
    0<((x:ℤ)-y).natAbs ∧ ((x:ℤ)-y).natAbs<d := by
  have hx := Nat.div_add_mod x d
  rw [he] at hx
  have hy := Nat.div_add_mod y d
  have := Nat.mod_lt x hd
  have := Nat.mod_lt y hd
  omega

lemma pick {S : Finset ℕ} {n : ℕ} (h : n < S.card) :
    ∃ x ∈ S, n ≤ (S.erase x).card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  exact ⟨x,hx,by rw [card_erase_of_mem hx];omega⟩

lemma block_count {g t d q : ℕ} (hd : 0<d) (hg : 6*d^10 ≤ g)
    (S : Finset ℕ) (hS : ∀ x ∈ S, roots g t x ∧ x/d=q) : S.card ≤ 4 := by
  by_contra! h
  obtain ⟨x,hx,h⟩ := pick h
  obtain ⟨y,hy,h⟩ := pick (show 3 < (S.erase x).card by omega)
  obtain ⟨z,hz,h⟩ := pick (show 2 < ((S.erase x).erase y).card by omega)
  obtain ⟨w,hw,h⟩ := pick (show 1 < (((S.erase x).erase y).erase z).card by omega)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp h
  simp only [mem_erase] at hy hz hw hv
  obtain ⟨yx,hy⟩ := hy
  obtain ⟨zy,zx,hz⟩ := hz
  obtain ⟨wz,wy,wx,hw⟩ := hw
  obtain ⟨vw,vz,vy,vx,hv⟩ := hv
  obtain ⟨rx,qx⟩ := hS _ hx
  obtain ⟨ry,qy⟩ := hS _ hy
  obtain ⟨rz,qz⟩ := hS _ hz
  obtain ⟨rw',qw⟩ := hS _ hw
  obtain ⟨rv,qv⟩ := hS _ hv
  have dvd := dvd_five rv rw' rz ry rx
  have step {A B : ℕ} (h : 0<A ∧ A<B) {u v : ℕ} (e : u/d=v/d) (hne : u≠v) :
      0<A*((u:ℤ)-v).natAbs ∧ A*((u:ℤ)-v).natAbs<B*d := by
    obtain ⟨hb,hb'⟩ := block_gap hd e hne
    exact ⟨Nat.mul_pos h.1 hb,Nat.mul_lt_mul_of_lt_of_lt h.2 hb'⟩
  have h₁ := block_gap hd (qv.trans qw.symm) vw
  have h₂ := step h₁ (qv.trans qz.symm) vz
  have h₃ := step h₂ (qw.trans qz.symm) wz
  have h₄ := step h₃ (qv.trans qy.symm) vy
  have h₅ := step h₄ (qw.trans qy.symm) wy
  have h₆ := step h₅ (qz.trans qy.symm) zy
  have h₇ := step h₆ (qv.trans qx.symm) vx
  have h₈ := step h₇ (qw.trans qx.symm) wx
  have h₉ := step h₈ (qz.trans qx.symm) zx
  have h₁₀ := step h₉ (qy.trans qx.symm) yx
  have hfinal : 0<(p5 v w z y x).natAbs ∧ (p5 v w z y x).natAbs < 6*d^10 := by
    simp only [p5,p4,p3,Int.natAbs_mul,mul_assoc,pow_succ,pow_zero,one_mul] at *
    exact ⟨Nat.mul_pos (by decide : 0<6) h₁₀.1,Nat.mul_lt_mul_of_pos_left h₁₀.2 (by decide)⟩
  have hdiv : g ∣ (p5 v w z y x).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr dvd
  exact (Nat.le_of_dvd hfinal.1 hdiv).not_gt (hfinal.2.trans_le hg)

lemma roots_count {g t d R : ℕ} (hd : 0<d) (hdR : d ≤ R) (hg : 6*d^10 ≤ g ∨ d=1)
    (S : Finset ℕ) (hS : ∀ x ∈ S, roots g t x ∧ x < R) : S.card*d ≤ 8*R := by
  rcases hg with hg|rfl
  · have hh : S.card ≤ 4*(range (R/d+1)).card := by
      apply card_le_mul_card_image_of_maps_to (f:=fun x => x/d)
      · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS _ hx).2.le))
      · intro q _
        apply block_count hd hg (t:=t) (q:=q)
        intro x hx
        obtain ⟨hx,e⟩ := mem_filter.mp hx
        exact ⟨(hS x hx).1,e⟩
    rw [card_range] at hh
    exact (Nat.mul_le_mul_right d hh).trans (by nlinarith [Nat.div_mul_le_self R d])
  · have hh := card_le_card (show S ⊆ range R from fun _ hx => mem_range.mpr (hS _ hx).2)
    rw [card_range] at hh
    omega
end A282161.Box
