import R4ag
open OMA.S_oeis_a262954
namespace A262954
namespace PairCut
open RedCut
open RedLog
open Finset Sift
open SplitSieve hiding scale size price
open Straight hiding pool scale
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d b' : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

abbrev Couple := ℕ × ℕ
abbrev Tag := ℕ × ℕ × ℕ

def couples (n Z W : ℕ) := ((smallPool n Z) ×ˢ Icc 1 (8*n+1)).filter fun x =>
  x.2 ∈ rightSet n x.1 ∧ W < 2*(x.1*x.2)

def tag (x : Couple) : Tag := (Nat.log 2 x.1, Nat.log 2 x.2, x.2.primeFactors.card)
def tags (j : ℕ) := range (17*j+1) ×ˢ range (17*j+1) ×ˢ Icc 1 16
def group (n Z W : ℕ) (v : Tag) := (couples n Z W).filter fun x => tag x = v
variable {u' : Couple} {v' : Tag}

theorem right_range (hp : p ∈ smallPool n Z) (hb : b ∈ rightSet n p) :
    b ∈ Icc 1 (8*n+1) := by
  have he := (mem_pool.mp (small_mem.mp hp).1).1.pos
  obtain ⟨hh,hu,_⟩ := (right_mem he).mp hb
  exact mem_Icc.mpr ⟨by omega,(Nat.le_mul_of_pos_left _ he).trans hu⟩

theorem mem_couples : u' ∈ couples n Z W ↔
    u'.1 ∈ smallPool n Z ∧ u'.2 ∈ rightSet n u'.1 ∧ W < 2*(u'.1*u'.2) := by
  rw [couples,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,right_range h.1 h.2.1⟩,h.2⟩⟩

theorem couple_order (hu : u' ∈ couples n Z W) :
    Z < u'.1 ∧ u'.1 < u'.2 ∧ u'.1*u'.2 ≤ 8*n+1 := by
  obtain ⟨hp,hb,_⟩ := mem_couples.mp hu
  obtain ⟨h₁,_,_,h₄⟩ := mem_pool.mp (small_mem.mp hp).1
  obtain ⟨h₅,h₆,_⟩ := (right_mem h₁.pos).mp hb
  exact ⟨h₄,h₅,h₆⟩

theorem tag_mem (g : RedLog.Range n (size j) H 17) (hu : u' ∈ couples n (size j) W) :
    tag u' ∈ tags j := by
  obtain ⟨hp,hb,_⟩ := mem_couples.mp hu
  have h₁ := pair_insert hp hb
  have h₂ := pair_card g h₁
  have h₃ := (pair_mem.mp h₁).2.2
  rw [card_insert_of_notMem (right_ne hb)] at h₂ h₃
  have he : Nat.log 2 u'.2 ≤ 17*j := by
    have ht := Nat.log_mono_right (b:=2) ((mem_Icc.mp (right_range hp hb)).2.trans g.upper)
    rw [RedLog.size,← pow_mul,Nat.log_pow (by decide),mul_comm] at ht
    exact ht
  have hv := (Nat.log_mono_right (b:=2) (couple_order hu).2.1.le).trans he
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hv),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le he),mem_Icc.mpr
      ⟨by change 1 ≤ u'.2.primeFactors.card; omega,
       by change u'.2.primeFactors.card ≤ 16; omega⟩⟩⟩


theorem dyadic_range (hp : 0 < p) (he : Nat.log 2 p = q) :
    2^q ≤ p ∧ p < 2^(q+1) := by
  subst q
  exact ⟨Nat.pow_log_le_self 2 hp.ne',Nat.lt_pow_succ_log_self (by decide : 1 < 2) p⟩

theorem tag_info (hu : u' ∈ group n Z W v') : Nat.log 2 u'.1 = v'.1 ∧
    Nat.log 2 u'.2 = v'.2.1 ∧ u'.2.primeFactors.card = v'.2.2 := by
  have h := (mem_filter.mp hu).2
  exact ⟨congrArg Prod.fst h,Prod.mk.inj (congrArg Prod.snd h)⟩

theorem group_ranges (hu : u' ∈ group n Z W v') :
    2^v'.1 ≤ u'.1 ∧ u'.1 < 2^(v'.1+1) ∧
    2^v'.2.1 ≤ u'.2 ∧ u'.2 < 2^(v'.2.1+1) ∧ u'.2.primeFactors.card = v'.2.2 := by
  obtain ⟨ha,hb,hc⟩ := tag_info hu
  obtain ⟨h₁,h₂,_⟩ := couple_order (mem_filter.mp hu).1
  obtain ⟨h₃,h₄⟩ := dyadic_range (by omega) ha
  obtain ⟨h₅,h₆⟩ := dyadic_range (by omega) hb
  exact ⟨h₃,h₄,h₅,h₆,hc⟩

theorem group_positions (hu : u' ∈ group n (size j) W v') :
    j ≤ v'.1 ∧ v'.1 ≤ v'.2.1 ∧ W < 8*(2^v'.1*2^v'.2.1) ∧
    2^v'.1*2^v'.2.1 ≤ 8*n+1 := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := group_ranges hu
  obtain ⟨ha,he,_⟩ := tag_info hu
  replace hu := (mem_filter.mp hu).1
  obtain ⟨hp,hb,hh⟩ := couple_order hu
  have h₀ := Nat.log_mono_right (b:=2) hp.le
  rw [RedLog.size,Nat.log_pow (by decide)] at h₀
  refine ⟨h₀.trans_eq ha,ha.ge.trans ((Nat.log_mono_right hb.le).trans_eq he),?_,(Nat.mul_le_mul h₁ h₃).trans hh⟩
  apply (mem_couples.mp hu).2.2.trans_le
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₂.le h₄.le))
  rw [pow_succ,pow_succ]
  ring_nf
  exact le_rfl

theorem couples_sum {α : Type} [AddCommMonoid α] (n Z W : ℕ) (f : Couple → α) :
    ∑ u ∈ couples n Z W, f u =
      ∑ p ∈ smallPool n Z, ∑ b ∈ rightSet n p,
        if W < 2*(p*b) then f (p,b) else 0 := by
  rw [couples,sum_filter,sum_product]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  have he : (Icc 1 (8*n+1)).filter (fun b => b ∈ rightSet n p ∧ W < 2*(p*b)) =
      (rightSet n p).filter (fun b => W < 2*(p*b)) := by
    ext b
    rw [mem_filter,mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨right_range hp h.1,h⟩⟩
  rw [← sum_filter,he]

end
end PairCut


end A262954
