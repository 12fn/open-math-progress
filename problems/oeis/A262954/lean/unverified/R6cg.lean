import R6cf
open OMA.S_oeis_a262954
namespace A262954
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

abbrev Index := Sigma (fun _ : ℕ => ℕ)
def bins (S : Finset ℕ) (W : ℕ) : Finset Index :=
  S.sigma (fun d => LowFreq.band d W)
def freq (z : Index) := (((z.2:ℤ).bmod z.1:ℤ):ℝ) / z.1
def coeff (c n m r : ℕ) (z : Index) := (DivSum.chi c z.1:ℂ)/z.1 *
  ∑ a ∈ blocked n z.1, e (-(offset n m r z.1 a:ℝ)*(z.2/(z.1:ℝ)))

theorem phase_eq (hd : 0 < d) (i h : ℕ) :
    e ((i:ℝ)*(h/(d:ℝ))) = e ((i:ℝ)*freq ⟨d,h⟩) := by
  let z : ℤ := h
  have he : (z.bmod d:ℝ) + d*(z.bdiv d:ℝ) = h := by
    exact_mod_cast Int.bmod_add_bdiv z d
  have h₁ : (h:ℝ)/d = (z.bmod d:ℝ)/d+z.bdiv d := by field_simp;linarith
  rw [e_pow,e_pow,h₁,e_add,e_int,mul_one]
  rfl

theorem play_eq (hs : suitable Z m S) (W c n r i : ℕ) :
    play (fun d => LowFreq.band d W) S c n m r i =
      ∑ z ∈ bins S W, coeff c n m r z * e (i*freq z) := by
  rw [bins,sum_sigma,play]
  refine sum_congr rfl fun d hd => ?_
  rw [tone,sum_comm,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [coeff,← phase_eq (hs.2 d hd).1,mul_assoc,sum_mul]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← e_add]
  congr 1
  dsimp
  ring

theorem freq_le (hs : suitable Z m S) (hw : 0 < W) (z : Index) (hz : z ∈ bins S W) :
    -(2/(W:ℝ)) ≤ freq z ∧ freq z ≤ 2/(W:ℝ) := by
  obtain ⟨hd,hh⟩ := mem_sigma.mp hz
  have h₀ := (hs.2 _ hd).1
  have ht := (mem_filter.mp hh).2
  apply abs_le.mp
  rw [freq,abs_div,abs_of_pos (by positivity : (0:ℝ)<z.1),div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast ht.le

end
end Spectrum
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

def partialSum (S : Finset ℕ) (W c n m r : ℕ) (t : ℝ) :=
  ∑ z ∈ bins S W with freq z ≤ t, coeff c n m r z

theorem smear_le {f : ℕ → ℂ} (hw : 0 < W) (hw' : 0 ≤ w) (hf : ∀ i < L, ‖f i‖ ≤ w)
    (hb : b+A+q*W ≤ L) : ‖smear W A q f b‖ ≤ L*w := by
  induction q generalizing b with
  | zero =>
    rw [smear]
    exact (range_norm _ (fun i hi => hf _ (by omega))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show A ≤ L by omega)) hw')
  | succ q ih =>
    rw [Nat.succ_mul] at hb
    rw [smear,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm _ (W:ℝ)]
    exact range_norm _ fun i hi => ih (by omega)

theorem low_le (hs : suitable Z m S) (hw : 0 < W) (hb : A+q*W ≤ L)
    (hh : 0 ≤ w) (hv : ∀ z ∈ bins S W, ‖partialSum S W c n m r (freq z)‖ ≤ w) :
    ‖smear W A q (play (fun d => LowFreq.band d W) S c n m r) 0‖ ≤
      L*(w*(32*((L:ℝ)/W)+1)) := by
  apply smear_le hw (by positivity) _ (by omega : 0+A+q*W ≤ L)
  intro i hi
  rw [play_eq hs]
  apply (abel_est (freq_le hs hw) hv (by linarith [show (0:ℝ) ≤ 2/W by positivity])
    hh (by positivity : (0:ℝ) ≤ i)).trans
  have he : (i:ℝ) ≤ L := by exact_mod_cast hi.le
  apply mul_le_mul_of_nonneg_left _ hh
  field_simp
  linarith only [he]

theorem smear_add (f g : ℕ → ℂ) (W A q b : ℕ) :
    smear W A q (fun i => f i+g i) b = smear W A q f b + smear W A q g b := by
  induction q generalizing b with
  | zero => simp only [smear,sum_add_distrib]
  | succ q ih => simp only [smear,ih,sum_add_distrib,add_div]

end
end Spectrum

end A262954
