import SharpB
namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation
variable {K n r : ℕ}

theorem embed_sum {A B : Type} [Fintype A] [Fintype B] (f : A ↪ B) (w : B → ℕ) :
    ∑ i, w (f i) ≤ ∑ x, w x := by
  rw [← Finset.sum_map Finset.univ f w]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem floor_sum {A B : Type} [Fintype A] [Fintype B] (f : A ↪ B) (w : B → ℕ) (d : ℕ) :
    Fintype.card A * d ≤ (∑ i, w (f i)) + ∑ x, (d-w x) := by
  have a := Finset.sum_le_sum (s:=(Finset.univ : Finset A))
    (f:=fun _ => d) (g:=fun i => w (f i) + (d-w (f i))) (fun i _ => by omega)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Finset.sum_add_distrib] at a
  exact a.trans (Nat.add_le_add_left (embed_sum f (fun x => d-w x)) _)

theorem range_sum (m d : ℕ) (hd : d ≤ m) :
    (∑ i : Fin m, (d-i.val)) + (∑ i : Fin m, (d-i.val)) = d*(d+1) := by
  simpa only [Fintype.sum_sum_type,idx,Sum.elim_inl,Sum.elim_inr] using deficit_sum m d hd

theorem first_cost (hr : 10000 ≤ r) (he : K = 128*r) (f : Fin K ↪ Lines K) :
    15*K ≤ ∑ i, (f i).1.val := by
  have a := floor_sum f (fun x => x.1.val) 32
  have h : (∑ x : Lines K, (32-x.1.val)) = (K/32+2)*528 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
    congr 1
  rw [h,Fintype.card_fin] at a
  omega

theorem second_cost (hr : 10000 ≤ r) (he : K = 128*r) (f : Fin K ↪ Lines K) :
    108*r*K ≤ 109 * ∑ i, (f i).2.val := by
  have a := floor_sum f (fun x => x.2.val) (2*r)
  have h : (∑ x : Lines K, (2*r-x.2.val)) = 64*(r*(2*r+1)) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    have g := range_sum (K/32+2) (2*r) (by omega)
    congr 1
    nlinarith
  rw [h,Fintype.card_fin] at a
  have := Nat.mul_le_mul_right r hr
  have hk := congrArg (fun z => z*r) he
  nlinarith

def reflect (K : ℕ) : Equiv.Perm (Lines K) := Equiv.prodCongr Fin.revPerm Fin.revPerm

theorem exponent_cost (hr : 10000 ≤ r) (he : K = 128*r)
    (n : ℕ) (f : Fin K ↪ Lines K) :
    108*r*K ≤ ∑ i, remExp n (f i) := by
  refine (second_cost hr he f).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold remExp arg start
  omega

theorem other_cost (hr : 10000 ≤ r) (he : K = 128*r)
    (n : ℕ) (f : Fin K ↪ Lines K) :
    108*r*K ≤ ∑ i, (spanE K - remExp n (f i)) := by
  refine (second_cost hr he (f.trans (reflect K).toEmbedding)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change 109*(f i).2.rev.val ≤ _
  rw [Fin.val_rev]
  unfold spanE remExp arg start
  omega

theorem other_first (hr : 10000 ≤ r) (he : K = 128*r)
    (f : Fin K ↪ Lines K) :
    15*K ≤ ∑ i, (64-(f i).1.val) := by
  refine (first_cost hr he (f.trans (reflect K).toEmbedding)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  change (f i).1.rev.val ≤ _
  rw [Fin.val_rev]
  omega

theorem arg_sum (hr : 10000 ≤ r) (he : K = 128*r) (hn : n ≤ 1153*r)
    (f : Col K ↪ Lines K) :
    ∑ i, arg n (f i) ≤ 676*r*K := by
  have a : 109*(∑ i, arg n (f i)) ≤ n*(∑ i, (f i).1.val) + 2*K*spanE K := by
    have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (arg_bounds n (f i) (by omega)).2)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      ← Finset.mul_sum,← Finset.mul_sum,show Fintype.card (Col K) = 2*K by simp [Col,two_mul]] at b
    exact b
  have h : (∑ x : Lines K, x.1.val) = (K/32+2)*2016 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
    congr 1
  have b := Nat.mul_le_mul hn ((embed_sum f (fun x => x.1.val)).trans_eq h)
  conv at b => rhs; rw [show K/32+2=4*r+2 by omega]
  rw [show spanE K = 438*r by unfold spanE; omega] at a
  have m := Nat.mul_le_mul_right r hr
  have hk := congrArg (fun z => z*r) he
  nlinarith

end
end OMA.A274721.Sharp
