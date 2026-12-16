import HighFinish5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

open Real

theorem cubic (h : MinimalFailure p m) (hp : p.Prime) (hl : 300000≤log p) :
    36*m^3<p := by
  have hm := h.least.positive
  have ht := High.prime_bound h hp
  have hu : log ((36:ℝ)*m^3)<log p := by
    rw [log_mul (by norm_num) (by positivity),log_pow]
    norm_num
    linarith only [ht,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<36)]
  have hh := (log_lt_log_iff (by positivity) (by have := hp.pos;positivity)).mp hu
  exact_mod_cast hh

lemma no_angle (hm : 0<M) (hv : v.N=M) (hu : u.N=M) (hv' : v.Q=0)
    (hu' : u.Q=0) (hh : v.polar u=0) : 2*v.dot u≠ -M := by
  intro h
  have he : 4*v.delta u=3*M^2 := by
    rw [delta,hv,hu]
    linear_combination -(2*v.dot u-M)*h
  obtain ⟨f,e,hf⟩ := Clifford.plane hv' hu' hh (by nlinarith)
  rw [hf.det] at he
  have hs : IsSquare (M^2*(3*f.K)) := by
    refine ⟨2*f.K*e,?_⟩
    linear_combination -f.K*he
  obtain ⟨y,hy⟩ := (Circle.cancel_square hm.ne' _).mp hs
  have hp : Prime (3:ℤ) := by norm_num
  have hd : (3:ℤ) ∣ y*y := by rw [← hy];exact dvd_mul_right _ _
  obtain ⟨z,rfl⟩ := (hp.dvd_mul.mp hd).elim id id
  exact hf.no_three ⟨z*z,by linarith⟩

lemma pos_left (hp : p%4=3) [Fact p.Prime] (hv : v.N=(p:ℤ)*m)
    (hm : 0 < m) (hl : m<p) (hx : 0≤v.x) (hy : 0≤v.y) : 0<v.left := by
  unfold left
  by_contra! he
  have hx' : v.x=0 := by omega
  have hy' : v.y=0 := by omega
  rw [N,hx',hy'] at hv
  have hn : (p:ℤ) ∣ v.z^2+v.w^2 := ⟨m,by linarith⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  push_cast at hn
  obtain ⟨hz,hw⟩ := Circle.anis hp hn
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz hw
  have hd := dvd_add (pow_dvd_pow_of_dvd hz 2) (pow_dvd_pow_of_dvd hw 2)
  have hf := Int.le_of_dvd (show 0<v.z^2+v.w^2 by
    have ht : 0<(p:ℤ)*m := mul_pos (by omega) (by omega)
    linarith) hd
  nlinarith

end FourSquareRefinement.Shortest
