import CliffDet5
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

namespace NormPlane
variable {e : ℤ} (h : NormPlane v u f e)
include h

lemma no_three : ¬3 ∣ f.K := k_not_three h.primitive.choose_spec

lemma even_three : Even (padicValNat 3 (v.delta u).natAbs) := by
  have ha : f.K.natAbs≠0 := Int.natAbs_ne_zero.mpr h.positive.ne'
  have hb := Int.natAbs_ne_zero.mpr h.nonzero
  have hc : ¬3 ∣ f.K.natAbs := by
    intro hd
    apply h.no_three
    have hh := Int.ofNat_dvd.mpr hd
    simpa using hh
  rw [h.det,sq,Int.natAbs_mul,Int.natAbs_mul,padicValNat.mul ha (mul_ne_zero hb hb),
    padicValNat.mul hb hb,padicValNat.eq_zero_of_not_dvd hc,zero_add]
  exact ⟨_,rfl⟩

lemma nine (hd : 3 ∣ v.delta u) : 9 ∣ v.delta u := by
  rw [h.det] at hd ⊢
  have hp : Prime (3:ℤ) := by norm_num
  have he := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left h.no_three)
  exact dvd_mul_of_dvd_right (show (9:ℤ) ∣ e^2 by simpa using pow_dvd_pow_of_dvd he 2) _

lemma residues (hv : v.N%4=3) : f.K%8=2 ∨ f.K%8=3 ∨ f.K%8=6 := by
  rcases h.holds with ⟨⟨i,hi⟩,_⟩|⟨⟨i,hi⟩,_⟩
  · exact residue hi h.normalized hv
  exact residue hi h.normalized (by rwa [exchangeNorm])

end NormPlane

end FourSquareRefinement.Clifford
