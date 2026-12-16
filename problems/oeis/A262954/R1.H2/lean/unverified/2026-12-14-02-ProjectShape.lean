import Waves
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

def response (n q x : ℕ) :=
  ∑ b ∈ red q, rootAmp n q b * psi q (b*x)

theorem response_eq (hw : shallow n X) (hm : d≤X) (ho : d%2=1) (x : ℕ) :
    (blocked n d).card * (∑ q ∈ d.divisors, response n q x) =
      if 8*x^4 ≡ 8*n+1 [MOD d] then (d:ℂ) else 0 := by
  rw [← root_delta (by omega),sum_comm (s:=blocked n d),mul_sum]
  refine sum_congr rfl fun q hq => ?_
  unfold response ram
  rw [mul_sum,sum_comm]
  exact sum_congr rfl fun b _ => (phase_lift hw hm ho (Nat.mem_divisors.mp hq).1 b x).symm

def mixed (c n q x : ℕ) :=
  ∑ b ∈ red q, ∑ r ∈ range 56, (gateAmp c n r * rootAmp n q b) *
    (psi 56 (r*x)*psi q (b*x))

theorem mixed_eq (c n q x : ℕ) :
    mixed c n q x = (if safe c n x then (1:ℂ) else 0)*response n q x := by
  rw [mixed,← gate_expansion,response,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun r _ => by ring

theorem gateRoot_eq (hw : shallow n X) (hm : d≤X) (ho : d%2=1) (c : ℕ) :
    gateRoot c n d = fun x =>
      ((blocked n d).card/(d:ℂ)) * ∑ q ∈ d.divisors, mixed c n q x := by
  funext x
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast (by omega : d≠0)
  simp_rw [mixed_eq,← mul_sum]
  rw [gateRoot,div_mul_eq_mul_div,eq_div_iff hd,mul_left_comm,response_eq hw hm ho]
  split_ifs <;> first | ring1 | tauto

def atom (c n W q b r i : ℕ) :=
  (gateAmp c n r * rootAmp n q b) * (selected (56*q) W (q*r+56*b) *
    (psi 56 (r*i)*psi q (b*i)))

def reducedWaves (c n W q i : ℕ) : ℂ :=
  ∑ b ∈ red q, ∑ r ∈ range 56, atom c n W q b r i

theorem mixed_projection (hd : 0<d) (hq : q∣d) (c n W i : ℕ) :
    projector (56*d) W (mixed c n q) i = reducedWaves c n W q i := by
  unfold mixed
  rw [project_sum (red q) (fun b x => ∑ r ∈ range 56,
    (gateAmp c n r * rootAmp n q b)*(psi 56 (r*x)*psi q (b*x)))]
  refine sum_congr rfl fun b _ => ?_
  rw [project_sum (range 56) (fun r x => (gateAmp c n r * rootAmp n q b)*
    (psi 56 (r*x)*psi q (b*x)))]
  refine sum_congr rfl fun r _ => ?_
  rw [project_mul _ _ _ _ (fun x => psi 56 (r*x)*psi q (b*x)),scaled_projection hd hq]
  rfl

theorem tone_shape (hw : shallow n X) (hm : d≤X) (ho : d%2=1) (c W i : ℕ) :
    tone (fun k => band k W) c n d i =
      (coeff c n d:ℂ)*∑ q ∈ d.divisors, reducedWaves c n W q i := by
  rw [tone_project,gateRoot_eq hw hm ho,project_mul _ _ _ _
    (fun x => ∑ q ∈ d.divisors, mixed c n q x),project_sum d.divisors (mixed c n)]
  rw [sum_congr rfl (fun q hq => mixed_projection (show 0<d by omega)
    (Nat.mem_divisors.mp hq).1 c n W i)]
  unfold coeff
  push_cast
  ring

end
end A262954.Wide
