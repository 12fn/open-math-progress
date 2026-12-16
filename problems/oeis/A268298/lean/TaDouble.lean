import TaPick
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma ta_double {p x y : ℕ} (hp : 256≤p) (hx : 10<x) (hy : p*x≤y+3*x) (hy' : y+x≤p*x) :
    ∃ Z : ℝ, x<Z ∧ ∀ ℓ : ℕ, ℓ.Prime → Z<ℓ → (ℓ:ℝ)<(1+1/(100*(p:ℝ)^2))*Z →
      ℓ ∣ (p*x).choose (y-1) ∧ ℓ ∣ (p*y).choose (x-1) := by
  let c := (y:ℝ)/x
  have hx0 : (0:ℝ)<x := by positivity
  have hp0 : (256:ℝ)≤p := by exact_mod_cast hp
  have hc : (p:ℝ)-3≤c := by
    apply (le_div_iff₀ hx0).mpr
    rw [sub_mul,sub_le_iff_le_add];exact_mod_cast hy
  have hc' : c≤p-1 := by
    apply (div_le_iff₀ hx0).mpr
    rw [sub_mul,one_mul,le_sub_iff_add_le];exact_mod_cast hy'
  obtain ⟨a,b,u,ha,ha',hu,hu',h1,h2,he⟩ := ta_pick hp0 hc hc'
  have hZ : (x:ℝ)<x/u := (lt_div_iff₀ hu).mpr (by nlinarith)
  refine ⟨_,hZ,?_⟩
  intro ℓ hl h3 h4
  have hl0 : (0:ℝ)<ℓ := Nat.cast_pos.mpr hl.pos
  have hl' : 10<ℓ := hx.trans (by exact_mod_cast hZ.trans h3)
  let v := (x:ℝ)/ℓ
  have hv : v<u := (div_lt_iff₀ hl0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hu).mp h3)
  have hd : u-v<1/(100*(p:ℝ)^2) := by
    let δ := 1/(100*(p:ℝ)^2)
    have h5 : u < (1+δ)*v := by
      rw [show (1+δ)*v=(1+δ)*x/ℓ by unfold v;ring,lt_div_iff₀ hl0,mul_comm u]
      rw [←mul_div_assoc,lt_div_iff₀ hu] at h4
      exact h4
    have h6 : 0<δ := by unfold δ;positivity
    change u-v<δ
    nlinarith
  obtain ⟨h5,h6,h7,h8,h9,h10,h11,h12⟩ := ta_pick_shift hp0 hc hc' ha ha' h1 h2 he hv hd
  have h13 : c*v=(y:ℝ)/ℓ := by unfold c v;field_simp
  constructor
  · apply ta_carry (a:=a) (b:=a-1) hl hl'
    · rw [Nat.cast_mul,mul_div_assoc];exact h5
    · rw [Nat.cast_mul,mul_div_assoc];exact h6
    · rwa [←h13]
    · rwa [←h13]
  · apply ta_carry (a:=b) (b:=0) hl hl'
    · rw [Nat.cast_mul,mul_div_assoc,←h13];exact h7
    · rw [Nat.cast_mul,mul_div_assoc,←h13];exact h8
    · simpa using h9
    · simpa using h10
