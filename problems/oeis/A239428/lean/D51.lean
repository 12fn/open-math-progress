import D50
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

theorem char_prod {ι : Type*} (s : Finset ι) (f : ι → ZMod P) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [map_zero_eq_one]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,map_add_eq_mul,ih]

def multi (w : ZMod P → ℝ) (f : Fin r → ZMod P) := ∏ i, w (f i)
def freq (f : Fin r → ZMod P) := ∑ i, f i

theorem raised (w : ZMod P → ℝ) (r : ℕ) (t : ZMod P) :
    synth (fun z => (w z:ℂ)) t ^ r =
      ∑ f : Fin r → ZMod P, (multi w f:ℂ) * stdAddChar (freq f*t) := by
  rw [← Fin.prod_const]
  unfold synth
  rw [Fintype.prod_sum (κ := fun _ => ZMod P)
    (fun _ : Fin r => fun z => (w z:ℂ)*stdAddChar (z*t))]
  apply sum_congr rfl
  intro f _
  rw [prod_mul_distrib,multi,Complex.ofReal_prod,freq,sum_mul,char_prod]

def mass (w : ZMod P → ℝ) (f g : Fin r → ZMod P) :=
  if freq g=freq f then multi w g * multi w f else 0

theorem moment_identity (w : ZMod P → ℝ) (r : ℕ) :
    ∑ t : ZMod P, ‖synth (fun z => (w z:ℂ)) t‖^(2*r) =
      P * ∑ f : Fin r → ZMod P, ∑ g : Fin r → ZMod P, mass w f g := by
  have he := energy (freq (r := r)) (fun f : Fin r → ZMod P => (multi w f:ℂ))
  apply Complex.ofReal_injective
  simp_rw [mul_comm 2 r,pow_mul,← norm_pow _ r,raised]
  rw [he]
  simp [mass,apply_ite Complex.ofReal]

end

end A239428.Spectrum
