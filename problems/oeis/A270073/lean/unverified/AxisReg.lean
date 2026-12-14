import ChartUnit
namespace FourSquareRefinement.Blade

def Regular (b : Bool) (f : Spin) := Primitive f ∧
  ∀ p : ℕ, p.Prime → 3 < p → (p:ℤ) ∣ (axis (signs b) f).A →
    (p:ℤ) ∣ (axis (signs b) f).E → (p:ℤ) ∣ (axis (signs b) f).U →
    (p:ℤ) ∣ (axis (signs b) f).V → False

variable {b : Bool} {f : Spin} {r s : ℤ}

lemma noCommon (hf : Primitive f) {p : ℕ} (hp : p.Prime)
    (ha : (p:ℤ) ∣ f.a) (hb : (p:ℤ) ∣ f.b) (hc : (p:ℤ) ∣ f.c) (hd : (p:ℤ) ∣ f.d) : False := by
  obtain ⟨x,y,z,w,h⟩ := hf
  have ht := dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right ha x)
    (dvd_mul_of_dvd_right hb y)) (dvd_mul_of_dvd_right hc z)) (dvd_mul_of_dvd_right hd w)
  rw [h] at ht
  exact hp.not_dvd_one (by exact_mod_cast ht)

lemma posOrigin (hf : 0 < wt f) (b : Bool) (r s : ℤ) :
    ∃ m : ℕ, 0 < m ∧ Origin b r s f m := by
  have h {u : ℤ} (hu : u≠0) (ho : Origin b r s f u) :
      ∃ m : ℕ, 0 < m ∧ Origin b r s f m := by
    refine ⟨u.natAbs,Int.natAbs_pos.mpr hu,?_⟩
    rw [Int.natCast_natAbs]
    rcases lt_or_gt_of_ne hu with hl|hl
    · rw [abs_of_neg hl]
      simpa using originZero.mix ho (-1)
    rwa [abs_of_pos hl]
  rcases axisNZ hf b with hu|hv
  · exact h hu (originU _ _ _ _)
  exact h hv (originV _ _ _ _)

lemma generator (hf : 0 < wt f) (b : Bool) (r s : ℤ) :
    ∃ m : ℕ, 0 < m ∧ Origin b r s f m ∧ ∀ k : ℤ, Origin b r s f k → (m:ℤ) ∣ k := by
  classical
  have h := posOrigin hf b r s
  obtain ⟨hm,ho⟩ := Nat.find_spec h
  refine ⟨_,hm,ho,?_⟩
  intro k hk
  have hp : (0:ℤ)<Nat.find h := by omega
  have hl := Int.emod_nonneg k hp.ne'
  have hu := Int.emod_lt_of_pos k hp
  apply Int.dvd_of_emod_eq_zero
  by_contra hn
  apply Nat.find_min h (show (k%(Nat.find h:ℤ)).toNat<Nat.find h by omega)
  refine ⟨by omega,?_⟩
  rw [Int.toNat_of_nonneg hl,Int.emod_def,sub_eq_add_neg,mul_comm (Nat.find h:ℤ),← neg_mul]
  exact hk.mix ho _

end FourSquareRefinement.Blade
