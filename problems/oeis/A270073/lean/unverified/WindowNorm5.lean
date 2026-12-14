import WindowBase5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

def bounded (K : ℕ) (z : Pair) := |z.1|≤K ∧ |z.2|≤K

lemma box_bound (hz : z∈Boxes.box 0 K) : bounded K z := by
  simp only [Boxes.box,mem_product,mem_Ioc] at hz
  unfold bounded
  rw [_root_.abs_le,_root_.abs_le]
  omega

lemma bound_norm (hz : bounded K z) : zn z ≤ 2*(K:ℤ)^2 := by
  unfold zn
  have hx := pow_le_pow_left₀ (abs_nonneg _) hz.1 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) hz.2 2
  rw [sq_abs] at hx hy
  linarith

lemma prod_bound (hz : bounded K z) (hu : bounded U u) :
    bounded (2*K*U) (prod z u) := by
  have hh {a b : ℤ} (ha : |a|≤K) (hb : |b|≤U) : |a*b|≤(K:ℤ)*U := by
    rw [abs_mul];gcongr
  simp only [prod,bounded,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · exact (abs_sub _ _).trans (by linarith [hh hz.1 hu.1,hh hz.2 hu.2])
  exact (abs_add_le _ _).trans (by linarith [hh hz.1 hu.2,hh hz.2 hu.1])

variable [Fact p.Prime] [CharP F p]

lemma bounded_inj (hp : p%4=3) (hi : i^2= -1) (hk : 2*K<p) (hz : bounded K z)
    (hw : bounded K w) (he : pt i z=pt i w) : z=w := by
  apply small_eq hp hi he
  · exact (abs_sub _ _).trans_lt (by have := hz.1;have := hw.1;omega)
  exact (abs_sub _ _).trans_lt (by have := hz.2;have := hw.2;omega)

lemma box_nonzero (hp : p%4=3) (hi : i^2= -1) (hk : 2*K<p)
    (hz : z∈Boxes.box 0 K) : pt i z≠0 := by
  intro he
  have hh := bounded_inj hp hi hk (box_bound hz) (w:=(0,0)) (by simp [bounded])
    (by simpa [pt] using he)
  simp [hh,Boxes.box] at hz

lemma pow_norm (hp : p%4=3) (hi : i^2= -1) (z : Pair) :
    pt i z^(p+1)=(zn z:F) := by
  rw [pow_succ',conjugate hp hi,pt_norm hi]
  
variable [Fintype F] [DecidableEq F]
lemma square_of_norm (hc : Fintype.card F=p^2) (hp : p%4=3) (hi : i^2= -1)
    (hz : pt i z≠0) (he : IsSquare (zn z:ZMod p)) : χ (pt i z)=1 := by
  have h₁ : (zn z:F)≠0 := by rw [← pow_norm hp hi];exact pow_ne_zero _ hz
  have hn : (zn z:ZMod p)≠0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact h₁ ((CharP.intCast_eq_zero_iff F p _).mpr h)
  have ht := (FiniteField.isSquare_iff (by rw [ringChar.eq (ZMod p) p];omega) hn).mp he
  rw [ZMod.card] at ht
  have ht' := congrArg (ZMod.castHom (dvd_refl p) F) ht
  rw [map_pow,map_intCast,map_one,← pow_norm hp hi,← pow_mul] at ht'
  have h₂ : ringChar F≠2 := by rw [ringChar.eq F p];omega
  have hh : p^2/2=(p+1)*(p/2) := by
    have : p=2*(p/2)+1 := by omega
    have h : p^2=2*((p+1)*(p/2))+1 := by linear_combination (p+1)*this
    omega
  unfold χ
  rw [quadraticChar_eq_pow_of_char_ne_two h₂ hz,hc,hh,if_pos ht',Int.cast_one]

end FourSquareRefinement.Window
