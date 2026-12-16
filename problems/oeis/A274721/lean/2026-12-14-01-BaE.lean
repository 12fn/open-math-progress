import BaD
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem low (hn : N+1 = 92*Q) (hq : 0 < Q) (hk : K+72=36*Q) :
    ∏ i : Fin K, W N i.val ≤ ∏ h : Fin 36, line N Q h.val := by
  let g (i : Fin K) : Fin 36 × Fin Q :=
    (⟨i.val/Q,(Nat.div_lt_iff_lt_mul hq).mpr (by omega)⟩,⟨i.val%Q,Nat.mod_lt _ hq⟩)
  let t (p : Fin 36 × Fin Q) := p.1.val*Q+p.2.val
  have q (i : Fin K) : t (g i)=i.val := by
    change i.val/Q*Q+i.val%Q=i.val
    rw [Nat.mul_comm,Nat.div_add_mod]
  let f : Fin K ↪ Fin 36 × Fin Q :=
    ⟨g,fun i j he => Fin.ext (by rw [← q i,← q j,he])⟩
  have u (i : Fin 36 × Fin Q) : 1 ≤ W N (t i) := by
    apply w1
    have h := Nat.mul_le_mul_right Q (show i.1.val+1 ≤ 36 from i.1.isLt)
    rw [Nat.add_mul] at h
    unfold t
    omega
  have a := Finset.prod_le_prod_of_subset_of_one_le (f:=fun i => W N (t i))
    (Finset.subset_univ (Finset.univ.map f))
    (fun i _ => zero_le_one.trans (u i)) (fun i _ _ => u i)
  rw [Finset.prod_map,Fintype.prod_prod_type] at a
  have x (i : Fin K) : t (f i)=i.val := q i
  simp only [x] at a
  exact a

theorem wprod (hn : N+1 = 92*Q) (hq : 0 < Q) (hk : K+72=36*Q)
    (f : Col K ↪ Rows Q) :
    (∏ i : Col K, W N (idx i)) * 2^(300*(Q*Q)) ≤
      (∏ i, W N (E (f i))) * Z N ^ 144 := by
  have a : (∏ i : Col K, W N (idx i)) ≤ (∏ i : Fin 36, line N Q i.val)^2 := by
    rw [Fintype.prod_sum_type]
    simp only [idx,Sum.elim_inl,Sum.elim_inr,← sq]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => (wp (by omega : i.val ≤ N)).le)
      (low hn hq hk) _
  have b := (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^(300*(Q*Q)))).trans
    (folded hn hq)
  rw [mul_comm (∏ i : Col K, W N (idx i))]
  refine b.trans ?_
  let s := Finset.univ.map f
  rw [← prod_rows hn,← Finset.prod_mul_prod_compl s (fun r => W N (E r))]
  have h : sᶜ.card = 144 := by
    simp only [s,Finset.card_compl,Finset.card_map,Finset.card_univ,rows_card,card_col]
    omega
  have g : (∏ i ∈ s, W N (E i)) = ∏ i, W N (E (f i)) := Finset.prod_map _ _ _
  rw [g,← h,← Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun i _ => (wp (e_bound hn i)).le) (fun i _ => wZ N _))
    (Finset.prod_nonneg fun i _ => (wp (e_bound hn (f i))).le)

end
end OMA.A274721.Bands
