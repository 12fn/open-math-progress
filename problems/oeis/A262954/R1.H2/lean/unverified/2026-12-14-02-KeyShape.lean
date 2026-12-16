import PacketBound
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
variable {z z' : Index × Index}
variable {J₀ : ℕ × ℕ × ℤ} {R₀ : Finset (Index × Index)}

theorem key_limits (hw : 4*G≤W) (hr : R₀ ⊆ frame n D W G t)
    (hk : J₀∈R₀.image pairKey) :
    0<J₀.2.1 ∧ J₀.2.1<G ∧ J₀.2.1∣J₀.1 ∧ J₀.2.1*J₀.1 ≤ D^2 ∧
    W^2<4*(J₀.2.1*J₀.1) ∧ J₀.2.2≠0 ∧ W*J₀.2.2.natAbs < 4*J₀.1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  have hv : z∈packet R₀ (pairKey z) := mem_filter.mpr ⟨hz,rfl⟩
  obtain ⟨⟨h₁,h₂⟩,hg,_⟩ := frame_mem.mp (hr hz)
  have hq := q_front h₁
  have hp := q_front h₂
  obtain ⟨hq',hb⟩ := mem_fronts.mp h₁
  obtain ⟨hp',ha⟩ := mem_fronts.mp h₂
  have hn := pair_distinct (G:=G) (by omega) hg hb
  refine ⟨Nat.gcd_pos_of_pos_left _ hq,hg,(Nat.gcd_dvd_left ..).trans (Nat.dvd_lcm_left ..),
    ?_,?_,detZ_ne hq hp hn hb ha,detZ_small hq hp hb ha⟩
  · rw [← key_product hv,sq]
    exact Nat.mul_le_mul (odd_mem.mp hq').2.1 (odd_mem.mp hp').2.1
  rw [← key_product hv,sq,show 4*(z.1.1*z.2.1)=(2*z.1.1)*(2*z.2.1) by ring]
  exact Nat.mul_lt_mul_of_lt_of_lt (slice_large hb) (slice_large ha)

theorem key_excludes (hk : J₀∈(surviving n D W G t F₀).image pairKey) :
    J₀.2.2 ∉ F₀ := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  exact (mem_filter.mp hz).2

theorem key_coprime (hr : R₀ ⊆ frame n D W G t) (hk : J₀∈R₀.image pairKey) (j : ℕ) :
    (J₀.1/J₀.2.1).Coprime ((J₀.2.2+(↑(j*(J₀.1/J₀.2.1):ℕ)))%J₀.1).toNat := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  obtain ⟨h₁,h₂⟩ := front_halves (hr hz)
  have hq := q_front h₁
  have hp := q_front h₂
  have hb := (mem_red.mp (b_front h₁)).2
  obtain ⟨ha,hc⟩ := mem_red.mp (b_front h₂)
  have he : (pairKey z).1/(pairKey z).2.1 = spacing z.1.1 z.2.1 := by
    change largeMod z/overlap z=_
    rw [largeMod,overlap,← spacing_mul hq hp,Nat.mul_div_cancel_left _
      (Nat.gcd_pos_of_pos_left _ hq)]
  rw [he]
  have hl := Nat.lcm_pos hq hp
  have hu := (detZ_congr ha.le z.1.1 z.1.2).add_right (↑(j*spacing z.1.1 z.2.1:ℕ):ℤ)
  have hu' := (Int.natCast_modEq_iff (a:=((signedDet z+↑(j*spacing z.1.1 z.2.1:ℕ))%largeMod z).toNat)
    (b:=joined z.1.1 z.1.2 z.2.1 (z.2.1-z.2.2)+j*spacing z.1.1 z.2.1)
    (n:=largeMod z)).mp (by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hl.ne')),Nat.cast_add]
      exact (show _ ≡ _ [ZMOD (largeMod z:ℤ)] from Int.emod_emod ..).trans hu)
  have hd : spacing z.1.1 z.2.1 ∣ largeMod z :=
    ⟨z.1.1.gcd z.2.1,by rw [mul_comm,spacing_mul hq hp];rfl⟩
  apply Nat.coprime_of_dvd
  intro r hr' hrd hrb
  exact hr'.not_dvd_one ((shifted_unit hq hp hb hc ha.le j).gcd_eq_one ▸
    Nat.dvd_gcd hrd ((hu'.dvd_iff (hrd.trans hd)).mp hrb))

end
end A262954.Window

