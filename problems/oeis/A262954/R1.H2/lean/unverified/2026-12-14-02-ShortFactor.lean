import Bridge2
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}
def shorts (m Y : ℕ) := {d ∈ m.divisors | d≤Y}

theorem short_mem : d ∈ shorts m Y ↔ d ∣ m ∧ m≠0 ∧ d≤Y := by
  rw [shorts,mem_filter,Nat.mem_divisors];tauto

theorem short_one (hm : 0< m) (hy : 0<Y) : 1 ∈ shorts m Y :=
  short_mem.mpr ⟨one_dvd _,hm.ne',hy⟩

theorem first_large (hm : Y< m) (hy : 0<Y) : ∃ p b, p.Prime ∧ b≤Y ∧ p*b∣m ∧ Y<p*b := by
  let S := {d ∈ m.divisors | Y<d}
  have hs : m ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩,hm⟩
  let d := S.min' ⟨m,hs⟩
  have hd : d ∈ S := min'_mem .. 
  obtain ⟨hl,hh⟩ := mem_filter.mp hd
  obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  refine ⟨p,b,hp,?_,hb ▸ (Nat.mem_divisors.mp hl).1,hb ▸ hh⟩
  have hv : b∣m := dvd_trans (by rw [hb];exact dvd_mul_left ..) (Nat.mem_divisors.mp hl).1
  by_contra! h
  have h₁ : b ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,by omega⟩,h⟩
  have h₂ : d ≤ b := min'_le _ _ h₁
  nlinarith [hp.one_lt]

theorem tau_prime (hp : p.Prime) : LogBound.tau p = 2 := by
  simp [LogBound.tau,Nat.Prime.divisors hp,hp.ne_one.symm]

theorem small_control (hm : 0< m) (hy : 0<Y) (hk : m≤Y^k)
    (h : ∀ d ∈ shorts m Y, LogBound.tau d ≤ u) : LogBound.tau m ≤ (2*u)^k := by
  have hu : 1≤u := by simpa [LogBound.tau] using h 1 (short_one hm hy)
  induction k generalizing m with
  | zero =>
    rw [pow_zero] at hk
    rw [show m=1 by omega];simp [LogBound.tau]
  | succ k ih =>
    rcases le_or_gt m Y with hl|hl
    · exact (h m (short_mem.mpr ⟨dvd_refl _,hm.ne',hl⟩)).trans
        ((by linarith only [hu] : u≤2*u).trans (le_self_pow₀ (by linarith) (by omega)))
    obtain ⟨p,b,hp,hb,⟨a,rfl⟩,h₁⟩ := first_large hl hy
    have ha : 0<a := Nat.pos_of_mul_pos_left hm
    have ht : a≤Y^k := by
      rw [pow_succ'] at hk
      exact le_of_mul_le_mul_left ((Nat.mul_le_mul_right a h₁.le).trans hk) hy
    have hv : LogBound.tau b ≤ u := h b (short_mem.mpr
      ⟨dvd_mul_of_dvd_left (dvd_mul_left ..) _,hm.ne',hb⟩)
    rw [pow_succ']
    apply (tau_prod ..).trans
    refine mul_le_mul ((tau_prod p b).trans ?_) (ih ha ht ?_) (tau_pos _) (by linarith only [hu])
    · rw [tau_prime hp];gcongr
    intro d hd
    obtain ⟨hd,_,hd'⟩ := short_mem.mp hd
    exact h d (short_mem.mpr ⟨dvd_mul_of_dvd_right hd _,hm.ne',hd'⟩)

def shortCost (m Y : ℕ) := ∑ d ∈ shorts m Y, LogBound.tau d^4

theorem short_control (hm : 0< m) (hy : 0<Y) (hk : m≤Y^4) :
    LogBound.tau m ≤ 16*shortCost m Y := by
  obtain ⟨b,hb,hmax⟩ := exists_max_image _ LogBound.tau
    (show (shorts m Y).Nonempty from ⟨1,short_one hm hy⟩)
  have he := small_control hm hy hk hmax
  rw [mul_pow] at he
  norm_num at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun d => LogBound.tau d^4) (fun _ _ => by positivity) hb) (by norm_num))

end
end A262954.Window
