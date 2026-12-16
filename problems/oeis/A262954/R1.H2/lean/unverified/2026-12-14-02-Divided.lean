import CollectNear
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem dset_har (hg : 0<g) (D : ℕ) :
    ∑ k∈dset D g, 1/(k:ℝ) ≤ har D / g := by
  have ha := Uniform.avg_multiples hg 1 D
  simp only [ite_div,zero_div,← sum_filter,Uniform.harm_eq,← Mesh.har_eq] at ha
  rw [dset,ha,div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (har_mono (Nat.div_le_self ..)) (by positivity)

def dshape (D g : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  g.divisors.sigma fun j => dset D j ×ˢ dset D (g/j)

def place (g : ℕ) (p : ℕ × ℕ) : (Σ _ : ℕ, ℕ × ℕ) := ⟨g.gcd p.1,p⟩

theorem place_mem (hg : 0<g) (hq : q∈dset D g) {p : ℕ × ℕ}
    (hp : p∈q.divisorsAntidiagonal) :
    place g p ∈ (dshape D g).filter (fun z => z.2.1*z.2.2=q) := by
  obtain ⟨hp,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  obtain ⟨h₀,h₁,h₂⟩ := mem_dset.mp hq
  have ha : p.1∣q := hp ▸ dvd_mul_right ..
  have hb : p.2∣q := hp ▸ dvd_mul_left ..
  refine mem_filter.mpr ⟨mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hg.ne'⟩,
    mem_product.mpr ⟨mem_dset.mpr ⟨Nat.pos_of_dvd_of_pos ha h₀,(Nat.le_of_dvd h₀ ha).trans h₁,
      Nat.gcd_dvd_right ..⟩,mem_dset.mpr ⟨Nat.pos_of_dvd_of_pos hb h₀,
      (Nat.le_of_dvd h₀ hb).trans h₁,reduced_div hg (by change g∣p.1*p.2; rwa [hp])⟩⟩⟩,hp⟩

theorem split_blockCost (hg : 0<g) (n W D : ℕ) :
    ∑ q∈dset D g, blockCost n W q ≤ ∑ j∈g.divisors,
    (∑ i∈dset D j, 1/(i:ℝ)) * ∑ e∈dset D (g/j), nearCost n W e := by
  let F (z : Σ _ : ℕ, ℕ × ℕ) := nearCost n W z.2.2 / z.2.1
  let G (z : Σ _ : ℕ, ℕ × ℕ) := z.2.1*z.2.2
  have hn (z) : 0≤F z := div_nonneg (nearCost_nn ..) (by positivity)
  have he : (∑ j∈g.divisors, (∑ i∈dset D j, 1/(i:ℝ)) *
      ∑ e∈dset D (g/j), nearCost n W e) = ∑ z∈dshape D g,F z := by
    rw [dshape,sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_product,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by simp [F,div_eq_mul_inv,mul_comm]
  rw [he]
  have hh : ∑ q∈dset D g, ∑ z∈dshape D g with G z=q,F z ≤ ∑ z∈dshape D g,F z := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hn _)
  apply le_trans _ hh
  refine sum_le_sum fun q hq => ?_
  have hi : Set.InjOn (place g) q.divisorsAntidiagonal := fun a _ b _ h =>
    congrArg (fun z : Σ _ : ℕ, ℕ × ℕ => z.2) h
  have hu : q.divisorsAntidiagonal.image (place g) ⊆ (dshape D g).filter (fun z => G z=q) :=
    image_subset_iff.mpr fun p hp => place_mem hg hq hp
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F) hu (fun _ _ _ => hn _))
  rw [sum_image hi]
  exact le_rfl

end
end A262954.Window

