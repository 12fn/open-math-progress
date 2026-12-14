import JumpSweep
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}

def pays (l W U p : ℕ) (i : Falls joint (fun v => v^W) U) :=
  p.Prime ∧ p ∣ a (i.val+1) ∧ a (i.val+1) ≤ p^l

open scoped Classical in
noncomputable def fees (hnp : ¬Perm) (l W U p : ℕ) : ℕ :=
  let _ := finite_jumps hnp (fun v => v^W) U
  let _ := Fintype.ofFinite (Falls joint (fun v => v^W) U)
  (Finset.univ.filter (pays l W U p)).card

lemma sum_fees (hnp : ¬Perm) (l W U : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, fees hnp l W U p ≤ l*jumps W U := by
  classical
  let F := fun v : ℕ => v^W
  let _ := finite_jumps hnp F U
  let _ := Fintype.ofFinite (Falls joint F U)
  change (∑ p ∈ S, (Finset.univ.filter (pays l W U p)).card) ≤ _
  have ind (p : ℕ) : (Finset.univ.filter (pays l W U p)).card = ∑ i, if pays l W U p i then 1 else 0 := by rw [Finset.sum_boole, Nat.cast_id]
  simp_rw [ind]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : Falls joint F U, l := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_boole,Nat.cast_id]
      have hpos := (a_odd_and_ge_35 (Nat.le_succ_of_le i.property.1)).2
      exact count_big_divisors (m := a (i.val+1)) ((by decide : 0 < 35).trans_le hpos) _ fun _ hx =>
        (Finset.mem_filter.mp hx).2
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,
          ← Nat.card_eq_fintype_card,mul_comm]; rfl

#print axioms sum_fees


lemma fee_fall (hr : Regime l B) (ha : B ≤ A) (hw : W ≠ 0)
    (hk : 1 ≤ k) (hm : ((A^l)^W)^l < a k) (hs : Small A (a k)) :
    ∃ i : Falls joint (fun v => v^W) (A^l), i.val+1 = k := by
  have hbase := hr.2.1.trans ha
  have hle := (hr.2.2.1 A ha).1.trans (Nat.le_self_pow hw _)
  have hl := hr.1
  have hbig := hbase.trans (hle.trans (Nat.le_self_pow (by omega : l ≠ 0) _))
  have hk3 : 3 ≤ k := by
    by_contra! hle'
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact hm.not_ge ((by decide : a 1 ≤ 35).trans hbig)
    exact hm.not_ge hbig
  obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
  have hi : 2 ≤ i := by omega
  have hp := joint_spec hi
  have hq := joint_spec (Nat.le_succ_of_le hi)
  have h1 : (A^l)^W < joint i := by
    exact lt_of_not_ge fun he => hm.not_ge
      ((hr.2.2.1 _ (ha.trans hle)).2 _ hi _ hp.2.1 hp.2.2.1 he)
  obtain ⟨s,hsp,hsa,hsd⟩ := hs
  have h2 := (hr.2.2.1 _ ha).2 _ hq.1 _ hsp hsd hsa
  have h3 := Nat.le_of_dvd ((by decide : 0 < 35).trans_le
    (a_odd_and_ge_35 (Nat.le_succ_of_le hq.1)).2) hq.2.2.2
  exact ⟨⟨i,hi,h1,h3.trans h2⟩,rfl⟩

lemma small_paid (hr : Regime l B) (ha : B ≤ A) (hw : W ≠ 0)
    (hi : 2 ≤ i) (hp : p.Prime) (hd : p ∣ a i) (hgt : ((A^l)^W)^l < p)
    (hm : m ∈ smallSet A p (a (i+1))) :
    ∃ j : Falls joint (fun v => v^W) (A^l), pays l W (A^l) p j ∧ a (j.val+1) = m := by
  classical
  obtain ⟨hm',hdiv,hpr,hsm⟩ := Finset.mem_filter.mp hm
  have hmy := Nat.le_of_lt_succ (Finset.mem_range.mp hm')
  have := hpr.two_le
  have he : m-32+32 = m := by omega
  obtain ⟨k,hk,hke⟩ := saturated_incl hi hp hd hpr (by rwa [he]) (by rwa [he])
  rw [he] at hke
  have hh : ((A^l)^W)^l < a k := by
    rw [hke]
    exact hgt.trans_le (Nat.le_of_dvd (by omega) hdiv)
  obtain ⟨j,hj⟩ := fee_fall hr ha hw hk hh (hke.symm ▸ hsm)
  have hjm := (congrArg a hj).trans hke
  have hl := hr.1
  have hb := ha.trans (((hr.2.2.1 _ ha).1.trans (Nat.le_self_pow hw _)).trans
    ((Nat.le_self_pow (by omega : l ≠ 0) _).trans hgt.le))
  refine ⟨j,⟨hp,by rwa [hjm],?_⟩,hjm⟩
  rw [hjm]
  exact hmy.trans ((hr.2.2.1 _ hb).2 i hi p hp hd le_rfl)

#print axioms small_paid

lemma small_fee (hnp : ¬Perm) (hr : Regime l B) (ha : B ≤ A) (hw : W ≠ 0)
    (hi : 2 ≤ i) (hp : p.Prime) (hd : p ∣ a i) (hgt : ((A^l)^W)^l < p) :
    (smallSet A p (a (i+1))).card ≤ fees hnp l W (A^l) p := by
  classical
  let F := fun v : ℕ => v^W
  let _ := finite_jumps hnp F (A^l)
  let _ := Fintype.ofFinite (Falls joint F (A^l))
  let T := Finset.univ.filter (pays l W (A^l) p)
  have hs : smallSet A p (a (i+1)) ⊆ T.image (fun j => a (j.val+1)) := by
    intro m hm
    obtain ⟨j,hj,he⟩ := small_paid hr ha hw hi hp hd hgt hm
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,he⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

lemma pair_fee (hnp : ¬Perm) (hr : Regime l B) (ha : B ≤ A) (hw : W ≠ 0)
    (hp : Shared p i) (hgt : ((A^l)^W)^l < p) :
    (smallSet A p (topPair i)).card ≤ fees hnp l W (A^l) p := by
  obtain ⟨j,hj,hd,he⟩ := pair_reached hp.1 hp
  rw [he]
  exact small_fee hnp hr ha hw hj hp.2.1 hd hgt

#print axioms pair_fee
