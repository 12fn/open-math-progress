import MiddleForce
open Finset OMA.S_oeis_a268298
namespace A268298

lemma central_factors {M : ℕ} (hM : 1 < M) (hn : ¬M.Prime) :
    ∃ p q : ℕ, p*q=M ∧ 1 < p ∧ p ≤ q ∧ ∀ x : ℕ, x ∣ M → x < q → x ≤ p := by
  let S := M.divisorsAntidiagonal.filter fun z => z.1 ≤ z.2
  have hm : 0 < M := by omega
  have hd := Nat.minFac_prime hM.ne'
  obtain ⟨b,hb⟩ := Nat.minFac_dvd M
  have hb1 : 1 < b := by
    by_contra! h
    interval_cases b
    · simp at hb;omega
    rw [mul_one] at hb
    exact hn (by rwa [hb])
  have hmin : (M.minFac,b) ∈ S := mem_filter.mpr
    ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hb.symm,hm.ne'⟩,Nat.minFac_le_of_dvd hb1 ⟨M.minFac,
      hb.trans (mul_comm _ _)⟩⟩
  obtain ⟨⟨p,q⟩,hpq,hmax⟩ := S.exists_max_image Prod.fst ⟨_,hmin⟩
  have he : p*q=M := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hpq).1).1
  have hp : 1 < p := hd.one_lt.trans_le (hmax _ hmin)
  refine ⟨p,q,he,hp,(mem_filter.mp hpq).2,?_⟩
  rintro x ⟨y,hxy⟩ hx
  rcases le_total x y with h|h
  · exact hmax (x,y) (mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hxy.symm,hm.ne'⟩,h⟩)
  have hy : y ≤ p := hmax (y,x) (mem_filter.mpr
    ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨(mul_comm y x).trans hxy.symm,hm.ne'⟩,h⟩)
  exact ((Nat.mul_lt_mul_of_lt_of_le hx hy (by omega : 0 < p)).ne
    (hxy.symm.trans (he.symm.trans (mul_comm _ _)))).elim
#print axioms central_factors

lemma prime_triple_side {p q u v w : ℕ} (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (he : p*q=u*v*w) (hp : 1 < p) (hq : 1 < q) : p.Prime ∨ q.Prime := by
  have side {x y : ℕ} (hx : 1 < x) (hd : x ∣ u*v) (h : x*y=u*v*w) : x.Prime ∨ y.Prime := by
    obtain ⟨d,hd⟩ := hd
    rcases prime_cofactor_pair hv hd.symm with ⟨_,hd'⟩|⟨_,hd'⟩
    · rcases hu.eq_one_or_self_of_dvd d hd' with h1|h1
      · rw [h1,mul_one] at hd
        have hy := Nat.mul_left_cancel (by omega : 0 < x) (show x*y=x*w by rw [h,hd])
        exact Or.inr (hy.symm ▸ hw)
      rw [h1,mul_comm u v] at hd
      exact Or.inl (by rwa [← Nat.mul_right_cancel hu.pos hd])
    exact Or.inl (by rwa [(hu.eq_one_or_self_of_dvd x hd').resolve_left hx.ne'])
  rcases prime_cofactor_pair hw he with ⟨_,hd⟩|⟨_,hd⟩
  · exact (side hq hd ((mul_comm _ _).trans he)).symm
  exact side hp hd he
#print axioms prime_triple_side

theorem rough_triple {u v w : ℕ} (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (hu' : 6912 ≤ u) (hv' : 6912 ≤ v) (hw' : 6912 ≤ w) : a (u*v*w) ≠ 1 := by
  let M := u*v*w
  have hm : 1 < M := by dsimp [M];nlinarith [show 1 < u*v by nlinarith]
  have hn : ¬M.Prime := by
    intro h
    have hh := h.eq_one_or_self_of_dvd w (dvd_mul_left _ _)
    dsimp [M] at hh
    rcases hh with hh|hh <;> nlinarith [show 1 < u*v by nlinarith]
  have hd : 6912 ≤ M.minFac := by
    have h := Nat.minFac_prime hm.ne'
    rcases h.dvd_or_dvd (show M.minFac ∣ u*v*w from Nat.minFac_dvd M) with h1|h1
    · rcases h.dvd_or_dvd h1 with h2|h2
      · rw [(hu.eq_one_or_self_of_dvd _ h2).resolve_left h.ne_one];exact hu'
      rw [(hv.eq_one_or_self_of_dvd _ h2).resolve_left h.ne_one];exact hv'
    rw [(hw.eq_one_or_self_of_dvd _ h1).resolve_left h.ne_one];exact hw'
  obtain ⟨p,q,he,hp,hpq,hadj⟩ := central_factors hm hn
  have h := prime_triple_side hu hv hw he hp (by omega)
  intro ha
  change a M=1 at ha
  rw [← he] at hd hadj ha
  have hc := middle_rough hd hp hpq hadj ha
  exact h.elim hc.1 hc.2
#print axioms rough_triple
