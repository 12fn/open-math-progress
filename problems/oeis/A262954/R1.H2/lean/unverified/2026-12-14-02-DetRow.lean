import RawDet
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
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}

def fronts (D W : ℕ) (t : ℝ) : Finset Index :=
    (roughSet 2 D).sigma fun q => slice q W t

theorem mem_fronts : z₁∈fronts D W t ↔ z₁.1∈roughSet 2 D ∧ z₁.2∈slice z₁.1 W t :=
  mem_sigma

theorem q_front (h : z₁∈fronts D W t) : 0<z₁.1 := (odd_mem.mp (mem_fronts.mp h).1).1

theorem b_front (h : z₁∈fronts D W t) : z₁.2∈red z₁.1 :=
  (mem_filter.mp (mem_filter.mp (mem_fronts.mp h).2).1).1

def detAt (z₁ z₂ : Index) := detZ z₁.1 z₁.2 z₂.1 z₂.2

def followers (D W : ℕ) (t : ℝ) (z₁ : Index) (h₀ : ℤ) :=
    (fronts D W t).filter fun z₂ => z₁.1≤z₂.1 ∧ detAt z₁ z₂=h₀

def rowKey (q : ℕ) (z : Index) := (q.gcd z.1,z.1/q)

theorem row_inj (h : z₁∈fronts D W t) (h₀ : ℤ) :
    Set.InjOn (rowKey z₁.1) (followers D W t z₁ h₀) := by
  rintro ⟨p,a⟩ ha ⟨r,y⟩ hy he
  obtain ⟨ha,_,hh⟩ := mem_filter.mp ha
  obtain ⟨hy,_,hl⟩ := mem_filter.mp hy
  obtain ⟨hg,hj⟩ := Prod.mk.inj he
  have hv : detZ z₁.1 z₁.2 p a = detZ z₁.1 z₁.2 r y := hh.trans hl.symm
  have hr : p=r := det_den (q_front h) (q_front ha) (q_front hy)
    (mem_red.mp (b_front h)).2 hv hg hj
  subst r
  have hb : a=y := det_right (q_front h) (q_front ha) (mem_fronts.mp ha).2
    (mem_fronts.mp hy).2 hv
  rw [hb]

theorem row_har (h : z₁∈fronts D W t) (h₀ : ℤ) :
    (∑ z∈followers D W t z₁ h₀,1/(z.1:ℝ)) ≤ LogBound.tau z₁.1 * har D / z₁.1 := by
  have hq := q_front h
  let f (p : ℕ × ℕ) : ℝ := 1/(p.2:ℝ)/z₁.1
  have he : ∑ p∈z₁.1.divisors ×ˢ Icc 1 D, f p = LogBound.tau z₁.1 * har D / z₁.1 := by
    rw [sum_product,LogBound.tau,Mesh.har_eq]
    simp only [f,← sum_div,sum_const,nsmul_eq_mul,mul_div_assoc]
  have hi : (followers D W t z₁ h₀).image (rowKey z₁.1) ⊆ z₁.1.divisors ×ˢ Icc 1 D := by
    apply image_subset_iff.mpr
    intro z hz
    obtain ⟨hz,hl,_⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩,
      mem_Icc.mpr ⟨Nat.div_pos hl hq,(Nat.div_le_self ..).trans
        (odd_mem.mp (mem_fronts.mp hz).1).2.1⟩⟩
  rw [← he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=f) hi (fun _ _ _ => by unfold f;positivity))
  rw [sum_image (row_inj h h₀)]
  apply sum_le_sum
  intro z hz
  have hr := Nat.div_pos (mem_filter.mp hz).2.1 hq
  simp only [f,rowKey,div_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.div_mul_le_self z.1 z₁.1)

end
end A262954.Window

