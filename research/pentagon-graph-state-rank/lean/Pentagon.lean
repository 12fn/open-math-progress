import Count
/-! Five rotations exhaust the budget. Exact CP rank for the normalized state. -/
noncomputable section
namespace Pentagon

theorem single (t : Term) : score t + score t.rotate + score t.rotate.rotate +
    score t.rotate.rotate.rotate + score t.rotate.rotate.rotate.rotate ≤ 10 := by
  have hA := budget t.A
  have hB := budget t.B
  have hC := budget t.C
  have hD := budget t.D
  have hE := budget t.E
  simp only [score, Term.rotate, weight]
  omega

theorem impossible (h : AtMost ring5 5) : False := by
  obtain ⟨F,hF⟩ := h
  have h0 := demand hF
  have h1 := demand (rotate hF)
  have h2 := demand (rotate (rotate hF))
  have h3 := demand (rotate (rotate (rotate hF)))
  have h4 := demand (rotate (rotate (rotate (rotate hF))))
  have cap := Finset.sum_le_sum (s := Finset.univ) (fun i _ => single (F i))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at cap
  have hfull := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3) h4
  have bad : 55 ≤ 50 := le_trans hfull cap
  omega

theorem exact_ring : Exact ring5 6 := by
  refine ⟨upper, ?_⟩
  intro m h
  by_contra lt
  exact impossible (mono h (by omega))

theorem scale {T : Arr} {n : ℕ} (h : AtMost T n) (c : ℂ) :
    AtMost (fun a b x d e => c * T a b x d e) n := by
  obtain ⟨F,hF⟩ := h
  refine ⟨fun i => {F i with w := c * (F i).w}, ?_⟩
  intro a b x d e
  change _ = c * T a b x d e
  rw [← hF, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Term.eval, mul_assoc]

theorem exact_scaled (c : ℂ) (hc : c ≠ 0) :
    Exact (fun a b x d e => c * ring5 a b x d e) 6 := by
  refine ⟨scale upper c, ?_⟩
  intro m h
  apply exact_ring.2 m
  simpa only [inv_mul_cancel_left₀ hc] using scale h c⁻¹

def R5 : Arr := fun a b c d e => (1 / (Real.sqrt 2 : ℂ)) ^ 5 * ring5 a b c d e

theorem rank_R5 : Exact R5 6 := by
  apply exact_scaled
  have pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  exact pow_ne_zero _ (div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne'))

#print axioms rank_R5

end Pentagon
