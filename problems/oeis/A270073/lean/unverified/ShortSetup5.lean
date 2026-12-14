import ShortRay5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

structure Setup (p m : ℕ) (a : Point) : Prop where
  prime : p.Prime
  mod4 : p%4=3
  least : LeastMultiplier p m
  small : 36*m^3<p
  cone : a.Q=0
  norm : a.N=(p:ℤ)*m

structure Near (p m : ℕ) (a v : Point) : Prop where
  line : ray p a v
  pos : 0<v.N
  short : v.N≤(p:ℤ)*m
  tx : v.t^2≤v.N
  sx : 0≤v.x
  sy : 0≤v.y

lemma small_lt (h : 36*m^3<p) : m<p := by
  have := Nat.le_self_pow (by decide : 3≠0) m
  omega

lemma auto_cone (hn : a.N=(p:ℤ)*m) (hq : a.Q=0) (hp : p.Prime)
    (hm : 0 < m) (hl : 36*m^3<p)
    (hr : ray p a u) (hu : 0<u.N) (hk : u.N≤(p:ℤ)*m) (ht : u.t^2≤u.N) :
    u.Q=0 ∧ a.polar u=0 := by
  have h₀ : 0<(p:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨k,he⟩ := ray_norm (show (p:ℤ) ∣ a.N from ⟨m,hn⟩) hr
  obtain ⟨c,b,hr'⟩ := hr
  have hh : Link p m k c a u b := ⟨h₀,hn,he,hq,hr'⟩
  rw [he] at hu hk
  have h₁ := pos_of_mul_pos_right hu h₀.le
  have h₂ := le_of_mul_le_mul_left hk h₀
  apply hh.force (by omega) h₁ ht
  have h₃ : 36*(m:ℤ)^3<p := by exact_mod_cast hl
  apply lt_of_le_of_lt _ h₃
  rw [show 36*(m:ℤ)^3=36*m*(m:ℤ)^2 by ring]
  gcongr

namespace Setup
variable (h : Setup p m a)
include h

lemma least_norm (hr : ray p a v) (hv : v.Q=0) (hx : 0≤v.x*v.y) (hn : 0<v.N) :
    (p:ℤ)*m≤v.N := by
  have h₀ : 0<(p:ℤ) := by exact_mod_cast h.prime.pos
  obtain ⟨k,hk⟩ := ray_norm (show (p:ℤ) ∣ a.N from ⟨m,h.norm⟩) hr
  rw [hk] at hn ⊢
  have h₁ := pos_of_mul_pos_right hn h₀.le
  have he : v.N=(↑(p*k.toNat : ℕ):ℤ) := by rw [Nat.cast_mul,Int.toNat_of_nonneg h₁.le];exact hk
  have ht := h.least.least k.toNat (by omega) (Spin.ofPoint hv hx he)
  exact mul_le_mul_of_nonneg_left (by omega) h₀.le

lemma exact_cone (hv : Near p m a v) : v.Q=0 :=
  (auto_cone h.norm h.cone h.prime h.least.positive h.small hv.line hv.pos hv.short hv.tx).1

lemma exact_norm (hv : Near p m a v) : v.N=(p:ℤ)*m :=
  le_antisymm hv.short (h.least_norm hv.line (h.exact_cone hv) (mul_nonneg hv.sx hv.sy) hv.pos)

lemma pair (hv : Near p m a v) (hu : Near p m a u) : v.polar u=0 := by
  have hs : v.N<(p:ℤ)^2 := by
    rw [h.exact_norm hv,sq]
    exact_mod_cast Nat.mul_lt_mul_of_pos_left (small_lt h.small) h.prime.pos
  have hr := ray_trans (ray_reverse h.prime hv.line hv.pos hs) hu.line
  exact (auto_cone (h.exact_norm hv) (h.exact_cone hv) h.prime h.least.positive h.small hr
    hu.pos hu.short hu.tx).2

lemma left_pos (hv : Near p m a v) : 0<v.left := by
  have : Fact p.Prime := ⟨h.prime⟩
  exact pos_left h.mod4 (h.exact_norm hv) h.least.positive (small_lt h.small) hv.sx hv.sy

end Setup

end FourSquareRefinement.Shortest
