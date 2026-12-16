import Large
namespace A282161.Brun.Rule
open Finset
variable (f : Rule)

lemma tail_count {L Z p : ℕ} (hp : Z ≤ p) (hz : 0<Z) (hl : 0<L)
    (r : ℕ) (S : Finset ℕ) :
    (f.sift (Z*L) (1*p) r S).card ≤ 2*L := by
  have h : f.sift (Z*L) (1*p) r S ⊆ f.sift (Z*L) (1*p) r ∅ := by
    intro i hi
    obtain ⟨h,h',-⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,h',by simp⟩
  refine (card_le_card h).trans ?_
  rw [one_mul]
  have hb := f.base (Z*L) p r (by omega)
  rw [diff,abs_le,W,prod_empty,mul_one,Nat.cast_mul] at hb
  have hle : (Z:ℝ)*L/p ≤ L := by
    have hp' : (Z:ℝ) ≤ p := by exact_mod_cast hp
    rw [div_le_iff₀ (by exact_mod_cast (show 0<p by omega) : (0:ℝ)<p),mul_comm]
    gcongr
  have hi : (1:ℝ)≤L := by exact_mod_cast hl
  exact_mod_cast (show ((f.sift (Z*L) p r ∅).card:ℝ) ≤ 2*L by linarith)

lemma tail_loss {L Z : ℕ} (hz : 0<Z) (hl : 0<L) (S A : Finset ℕ) (ha : ∀ p ∈ A, Z ≤ p) :
    (f.sift (Z*L) 1 0 S).card ≤ (f.sift (Z*L) 1 0 (A ∪ S)).card+A.card*(8*L) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have h₁ := ih (fun q hq => ha _ (mem_insert_of_mem hq))
    have co := Nat.coprime_one_left p
    have h := f.sift_add (Z*L) 1 0 (A ∪ S) co
    have hh : (∑ r ∈ f.bad p,
        (f.sift (Z*L) (1*p) (Nat.chineseRemainder co 0 r).val (A ∪ S)).card) ≤ 8*L := by
      refine (sum_le_card_nsmul _ _ (2*L) (fun r _ => f.tail_count
        (ha _ (mem_insert_self p A)) hz hl _ _)).trans ?_
      rw [smul_eq_mul]
      nlinarith [f.size p]
    rw [insert_union,card_insert_of_notMem hp,Nat.succ_mul]
    omega

def cutoff (h : ℕ) := 32*(h+10)^5

theorem polynomial (S : Finset ℕ) (hs : ∀ p ∈ S, valid p) :
    ∃ i < (cutoff S.card)^2048, ∀ p ∈ S, i%p ∉ f.bad p := by
  have hcut : 2 ≤ cutoff S.card := by
    unfold cutoff
    have : 0 < (S.card+10)^5 := by positivity
    omega
  obtain ⟨j,hj,hj'⟩ := height_bound hcut
  let Z := height j
  let L := Z^1023
  have hz : 0<Z := by unfold Z;omega
  have hl : 0<L := by unfold L;positivity
  let A := S.filter (fun p => ¬p≤Z)
  let T := S.filter (fun p => p≤Z)
  have hT : ∀ p ∈ T, valid p ∧ p ≤ height j :=
    fun p h => ⟨hs _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hA : ∀ p ∈ A, Z ≤ p := fun p h => le_of_not_ge (mem_filter.mp h).2
  have hN : Z*L=height j^1024 := (pow_succ' Z 1023).symm
  have h₁ := f.lower_sieve j hT (Z*L) hN.ge
  have h₂ := f.tail_loss hz hl T A hA
  have h₃ : 16*(T.card+10)^4*A.card < Z := by
    have ht : T.card ≤ S.card := card_le_card (filter_subset _ _)
    have ha : A.card ≤ S.card := card_le_card (filter_subset _ _)
    refine lt_of_lt_of_le ?_ hj
    unfold cutoff
    calc
      _ ≤ 16*(S.card+10)^4*S.card := by gcongr
      _ < 32*(S.card+10)^5 := by rw [pow_succ _ 4];nlinarith [show 0<(S.card+10)^4 by positivity]
  have h₄ : 0 < (f.sift (Z*L) 1 0 (A ∪ T)).card := by
    by_contra! h
    have h₅ := Nat.mul_le_mul_left (2*(T.card+10)^4) (show
      (f.sift (Z*L) 1 0 T).card ≤ A.card*(8*L) by omega)
    exact (Nat.mul_lt_mul_of_pos_right h₃ hl).not_ge ((h₁.trans h₅).trans (by apply le_of_eq; ring))
  rw [show A ∪ T=S from (union_comm _ _).trans (filter_union_filter_not_eq _ _)] at h₄
  obtain ⟨i,hi⟩ := card_pos.mp h₄
  obtain ⟨hi,-,he⟩ := mem_filter.mp hi
  refine ⟨i,(mem_range.mp hi).trans_le ?_,he⟩
  rw [hN,show 2048=2*1024 by decide,pow_mul]
  exact Nat.pow_le_pow_left hj' _
end A282161.Brun.Rule
