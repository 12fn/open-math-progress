import R97
namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

def wheel (r : ℕ) := ∏ p ∈ r.primesLE, p

theorem wheel_pos (r : ℕ) : 0 < wheel r :=
  prod_pos fun _ h => (Nat.mem_primesLE.mp h).2.pos

theorem composite {r p : ℕ} (hl : wheel r+2 ≤ p) (hu : p ≤ wheel r+r) :
    ¬ p.Prime := by
  let d := p-wheel r
  have hd : 2 ≤ d := by unfold d;omega
  have hv : d ≤ r := by unfold d;omega
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hx : d.minFac ≤ d := Nat.minFac_le (by omega)
  have ht : d.minFac ∣ wheel r := dvd_prod_of_mem (fun i => i)
    (Nat.mem_primesLE.mpr ⟨hx.trans hv,hp⟩)
  have hh : d.minFac ∣ p := by
    have he := dvd_add ht (Nat.minFac_dvd d)
    rwa [show wheel r+d=p by unfold d;omega] at he
  have := wheel_pos r
  exact Nat.not_prime_of_dvd_of_lt hh hp.two_le (by unfold d at *;omega)

theorem wheel_bound {n g : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ order g)
    (hn : n ≤ (wheel (g+1)+(g+1))^2) :
    order n * order (order n) ≤ 32*(order g * g) := by
  let r := g+1
  have he : wheel r+r ≤ 2^(2*r+1) := by
    have hw : wheel r ≤ 4^r := primorial_le_four_pow r
    have hh : r ≤ 4^r := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
    rw [pow_succ,pow_mul,show (2:ℕ)^2=4 by decide]
    omega
  have hx := hn.trans (Nat.pow_le_pow_left he 2)
  rw [← pow_mul] at hx
  have h₀ := Nat.log_mono_right (b := 2) hx
  rw [Nat.log_pow (by decide)] at h₀
  have h₁ : order n ≤ 8*g := by unfold order;unfold r at h₀;omega
  have h₂ := Nat.log_mono_right (b := 2) h₁
  rw [show 8*g=g*2*2*2 by ring,Nat.log_mul_base (by decide) (by omega),
    Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) (by omega)] at h₂
  have h₃ : order (order n) ≤ 4*order g := by
    change order (order n) ≤ order g+1+1+1 at h₂
    omega
  exact (Nat.mul_le_mul h₁ h₃).trans (le_of_eq (by ring))
end A239428.Search
