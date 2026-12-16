import Vregular
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def Tile : ℕ → (ℕ → Prop) → ℕ → ℕ → Prop
  | 0, P, _, k => P k
  | n+1, P, W, k => P k ∧ ∀ m q : ℕ, k = m*q → q.Prime → W ≤ q →
      ∃ r < q, q < r+W ∧ r.Prime ∧
        Tile n (fun x => P (x*q) ∧ P (x*r)) (W^4) m

lemma tile_base {n W k : ℕ} {P : ℕ → Prop} (h : Tile n P W k) : P k := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

open scoped Classical in
noncomputable def failedTiles (n : ℕ) (P : ℕ → Prop) (W Y : ℕ) :=
  (Icc 1 Y).filter fun k => P k ∧ ¬ Tile n P W k

open scoped Classical in
noncomputable def bandPrimes (P : ℕ → Prop) (W m i : ℕ) :=
  (Ico (i*W) ((i+1)*W)).filter fun q => q.Prime ∧ P (m*q)

noncomputable def bandHeads (P : ℕ → Prop) (W Y m : ℕ) :=
  (Icc 1 (Y/(m*W))).biUnion fun i =>
    (firstTerms 1 (bandPrimes P W m i)).image (m*·)

noncomputable def bandTails (n : ℕ) (P : ℕ → Prop) (W Y q : ℕ) :=
  (Ico (q-W) q).biUnion fun r =>
    (failedTiles n (fun x => P (x*q) ∧ P (x*r)) (W^4) (Y/q)).image (· * q)

lemma heads_card (P : ℕ → Prop) (W Y m : ℕ) :
    (bandHeads P W Y m).card * (m*W) ≤ Y := by
  have hh : (bandHeads P W Y m).card ≤ Y/(m*W) := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (g:=fun _ => 1)
      (fun i _ => card_image_le.trans (firstTerms_le _ _))).trans_eq ?_
    simp [Nat.card_Icc]
  exact (Nat.mul_le_mul_right _ hh).trans (Nat.div_mul_le_self ..)

lemma not_head {P : ℕ → Prop} {W Y m q : ℕ} (hw : 0 < W) (hm : 0 < m)
    (hq : q.Prime) (hW : W ≤ q) (hy : m*q ≤ Y) (hp : P (m*q))
    (hn : m*q ∉ bandHeads P W Y m) :
    ∃ r < q, q < r+W ∧ r.Prime ∧ P (m*r) := by
  classical
  let i := q/W
  have hi : 0 < i := Nat.div_pos hW hw
  have hil : i*W ≤ q := Nat.div_mul_le_self ..
  have hiu : q < (i+1)*W := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self i)
  have hiY : i ≤ Y/(m*W) := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [mul_left_comm]; exact (Nat.mul_le_mul_left m hil).trans hy)
  have hb : q ∈ bandPrimes P W m i :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hil,hiu⟩,hq,hp⟩
  have ha : 1 ≤ ((bandPrimes P W m i).filter (· < q)).card := by
    by_contra! h
    exact hn (mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨hi,hiY⟩,mem_image.mpr ⟨q,
      mem_filter.mpr ⟨hb,h⟩,rfl⟩⟩)
  obtain ⟨r,hr⟩ := card_pos.mp ha
  obtain ⟨hr,hrq⟩ := mem_filter.mp hr
  obtain ⟨hr,hpr,hrp⟩ := mem_filter.mp hr
  have := (mem_Ico.mp hr).1
  rw [add_mul,one_mul] at hiu
  exact ⟨r,hrq,by omega,hpr,hrp⟩
#print axioms not_head
end OMA.A277312
