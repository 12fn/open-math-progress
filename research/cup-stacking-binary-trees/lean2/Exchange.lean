import Packing
namespace Cup
open Multiset Finsupp

noncomputable def loads (j : ℕ) (r : Multiset ℕ) : Pop :=
  (r.map (fun x => single (x,j) 1)).sum
noncomputable def supply (w : ℕ) (p : Multiset ℕ) : Pop :=
  (p.map (fun x => single (x,w-x) 1)).sum

@[simp] lemma loads_nil (j) : loads j 0 = 0 := by simp [loads]
@[simp] lemma supply_nil (w) : supply w 0 = 0 := by simp [supply]
@[simp] lemma loads_cons (j x r) : loads j (x ::ₘ r) = single (x,j) 1 + loads j r := by simp [loads]
@[simp] lemma supply_cons (w x p) : supply w (x ::ₘ p) = single (x,w-x) 1 + supply w p := by simp [supply]
@[simp] lemma loads_add (j r s) : loads j (r+s) = loads j r + loads j s := by simp [loads]
@[simp] lemma supply_add (w p q) : supply w (p+q) = supply w p + supply w q := by simp [supply]

lemma loads_rep (j n x) : loads j (replicate n x) = single (x,j) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [replicate_succ,loads_cons,ih,← single_add,add_comm]
lemma supply_rep (w n x) : supply w (replicate n x) = single (x,w-x) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [replicate_succ,supply_cons,ih,← single_add,add_comm]
lemma supply_mul (w n : ℕ) (p : Multiset ℕ) : supply w (n • p) = n • supply w p := by
  induction n <;> simp [succ_nsmul, *]

lemma Cross.oneReceiver (L j : ℕ) (hj : j ≤ 2*L) (p : Multiset ℕ)
    (hp : ∀ a ∈ p, a ≤ 2*L-j) (x : ℕ) (A B : Pop) :
    Cross L (supply (2*L-j) p + A) (single (x,j) 1 + B) A (single (x+p.sum,j) 1 + B) := by
  induction p using Multiset.induction_on generalizing x with
  | empty => simp only [supply_nil,zero_add,sum_zero,add_zero]; exact .refl _ _
  | cons a p ih =>
    rw [forall_mem_cons] at hp
    rw [supply_cons,add_assoc]
    refine Cross.lr _ _ _ _ (a,2*L-j-a) (x,j) (by simp) (by simp) (by simp; omega) ?_
    rw [add_tsub_cancel_left,add_tsub_cancel_left,add_comm B,Multiset.sum_cons,← add_assoc]
    exact ih hp.2 (x+a)

theorem Packed.cross {w p r} (h : Packed w p r) (L j : ℕ) (hj : j ≤ 2*L)
    (hp : ∀ a ∈ p, a ≤ 2*L-j) (A B : Pop) :
    Cross L (supply (2*L-j) p + A) (loads j r + B) A (single (w,j) r.card + B) := by
  induction h generalizing B with
  | nil => simp only [supply_nil,loads_nil,zero_add,card_zero,single_zero]; exact .refl _ _
  | @put p r s x hx _ ih =>
    rw [supply_add,loads_cons,add_assoc,add_assoc (single _ _)]
    apply (Cross.oneReceiver L j hj s (fun a ha => hp _ (by simp [ha])) x _ _).trans
    rw [hx, add_left_comm (single _ _) (loads _ _),card_cons,single_add,add_assoc]
    exact ih (fun a ha => hp _ (by simp [ha])) _

/-- One direction of a simultaneous exchange. -/
theorem crossTwo {L w : ℕ} (hl : 1 ≤ L) {p q r s : Multiset ℕ}
    (a : Packed w p r) (b : Packed (w-1) q s)
    (hp : ∀ x ∈ p, x ≤ 2*L) (hq : ∀ x ∈ q, x ≤ 2*L-1) (A B : Pop) :
    Cross L (supply (2*L) p + supply (2*L-1) q + A)
      (loads 0 r + loads 1 s + B) A (single (w,0) r.card + single (w-1,1) s.card + B) := by
  rw [add_assoc,add_assoc (loads _ _)]
  apply (a.cross L 0 (by omega) hp _ _).trans
  rw [add_left_comm (single _ _) (loads 1 s),add_comm (single _ _) (single _ _),add_assoc]
  exact b.cross L 1 (by omega) hq _ _

end Cup
