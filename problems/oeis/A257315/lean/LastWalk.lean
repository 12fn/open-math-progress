import WindowTerms
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma LastShared.later (h : LastShared H i) (hj : i < j) (hs : Shared q j) :
    joint i < q := by
  have hle : joint j ≤ q := Nat.minFac_le_of_dvd hs.2.1.two_le
    (Nat.dvd_gcd hs.2.2.1 hs.2.2.2)
  exact (lt_of_lg (joint_spec hs.1).2.1.pos (h.2.1.trans_lt (h.2.2 j hj))).trans_le hle

lemma LastShared.walk (h : LastShared H i) (hnp : ¬Perm) :
    ∃ Q T : ℕ → ℕ, Q 0 = joint (i+1) ∧ i < T 0 ∧ StrictMono T ∧
      (∀ j, Final (Q j) (T j)) ∧ ∀ j, Shared (Q (j+1)) (T j+1) := by
  let S := {v : ℕ × ℕ // Final v.1 v.2}
  have next : ∀ v : S, ∃ w : S, v.val.2 < w.val.2 ∧ Shared w.val.1 (v.val.2+1) := by
    intro v
    have hi := v.property.1.1
    have hq := joint_spec (by omega : 2 ≤ v.val.2+1)
    obtain ⟨j,hj,hf⟩ := has_final hnp hq
    exact ⟨⟨(_,j),hf⟩,hj,hq⟩
  choose f hf using next
  obtain ⟨j,hj,hf'⟩ := has_final hnp (joint_spec (Nat.le_succ_of_le h.1))
  let w : ℕ → S := Nat.rec (motive := fun _ => S) ⟨(_,j),hf'⟩ (fun _ v => f v)
  exact ⟨fun x => (w x).val.1,fun x => (w x).val.2,rfl,hj,
    strictMono_nat_of_lt_succ (fun x => (hf (w x)).1),
    fun x => (w x).property,fun x => (hf (w x)).2⟩

structure RoughLink (l b k X p r Y Z : ℕ) (active : Prop) : Prop where
  prime : p.Prime
  other : r.Prime
  ne : p ≠ r
  shift : (Y-32).Prime
  prod : p*r ∣ Y
  bound : Y ≤ p^l
  out : (Z-32).Prime
  dvd : r ∣ Z
  leaves : ¬ p ∣ Z
  upper : Z ≤ p^l
  rough : ¬ Small X Z
  clear : ClearTo b p Y
  few : active → (allThrough p Y).card^k < X
  factors : ∀ s : ℕ, s.Prime → s ∣ Y → X < s ∧ ClearTo b s Z ∧
    (active → (allThrough s Z).card^k < X)

lemma LastShared.link (h : LastShared H i) (hr : Regime l B)
    (hx : B ≤ X) (hh : lg (X^l) ≤ H) (hs : Sealed b D) (hd : D ≤ X)
    (hj : i < j) (hf : Final p j) (hg : Shared r (j+1))
    (hc : (termSet W X).card^k < X) {active : Prop} (ha : active → p^l ≤ X^W) :
    RoughLink l b k X p r (a (j+1)) (a (j+1+1)) active := by
  obtain ⟨⟨hj',hp,hp1,hp2⟩,hmax⟩ := hf
  have hnd : ¬ p ∣ a (j+1+1) := fun he =>
    (Nat.lt_succ_self _).not_ge (hmax _ ⟨hg.1,hp,hp2,he⟩)
  have hne : p ≠ r := by rintro rfl; exact hnd hg.2.2.2
  have hpr := ((Nat.coprime_primes hp hg.2.1).mpr hne).mul_dvd_of_dvd_of_dvd hp2 hg.2.2.1
  have hpX := h.rough hr hx hh hj.le hp hp1
  have hctrl := (hr.2.2.1 p (hx.trans hpX.le)).2
  have hy := hctrl j hj' p hp hp1 le_rfl
  have hz := hctrl _ hg.1 p hp hp2 le_rfl
  have hyv := (a_odd_and_ge_35 hj').2
  have hzy := (a_odd_and_ge_35 hg.1).2
  refine ⟨hp,hg.2.1,hne,sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos j)),hpr,hy,
    sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos (j+1))),hg.2.2.2,hnd,hz,?_,
    hs.2 _ hj' (hd.trans_lt (hpX.trans_le (Nat.le_of_dvd (by omega) hp1))) _ hp hp1,
    fun ht => (test_through hs hd hj' hp hp1 hpX (hy.trans (ha ht)) hc).2,?_⟩
  · rintro ⟨s,hsp,hsx,hsd⟩
    exact (h.rough hr hx hh (by omega : i ≤ j+1+1) hsp hsd).not_ge hsx
  intro s hsp hsd
  have hgt := h.rough hr hx hh (by omega : i ≤ j+1) hsp hsd
  exact ⟨hgt,hs.2 _ hg.1 (hd.trans_lt (hgt.trans_le (Nat.le_of_dvd (by omega) hsd))) _ hsp hsd,
    fun ht => (test_through hs hd hg.1 hsp hsd hgt (hz.trans (ha ht)) hc).2⟩

#print axioms LastShared.link

def linkWidth (l m : ℕ) := 4*l^2*l^m

def RoughWalk (l b k X m p r : ℕ) : Prop :=
  ∃ Q E F : ℕ → ℕ, Q 0 = r ∧ Function.Injective Q ∧ Function.Injective E ∧
    ∀ j, p < Q j ∧ RoughLink l b k X (Q j) (Q (j+1)) (E j) (F j) (j < m)

lemma LastShared.rough_walk (h : LastShared H i) (hnp : ¬Perm) (hr : Regime l B)
    (hx : B ≤ X) (hh : lg (X^l) ≤ H) (hu : H ≤ 4*lg (X^l))
    (hs : Sealed b D) (hd : D ≤ X)
    (hc : (termSet (linkWidth l m) X).card^k < X) :
    RoughWalk l b k X m (joint i) (joint (i+1)) := by
  obtain ⟨Q,T,h0,hi,ht,hf,hg⟩ := h.walk hnp
  have hlarge (j : ℕ) : i < T j := hi.trans_le (ht.monotone (Nat.zero_le _))
  have hlo (j : ℕ) := h.later (hlarge j) (hf j).1
  have hp (j : ℕ) := h.rough hr hx hh (hlarge j).le (hf j).1.2.1 (hf j).1.2.2.1
  have hl := hr.1
  have hx' : 0 < X := by have := hr.2.1; omega
  have bound (j : ℕ) : Q j ≤ X^(linkWidth l j) := by
    induction j with
    | zero =>
      have hs' := joint_spec (Nat.le_succ_of_le h.1)
      have hy := (h.bounds hr hx hh hu)
      rw [h0,linkWidth,pow_zero,mul_one]
      exact (Nat.le_of_dvd ((by decide : 0 < 35).trans_le (a_odd_and_ge_35 hs'.1).2)
        hs'.2.2.1).trans (hy.1.trans hy.2.2)
    | succ j ih =>
      have ha := (hf j).1
      have hy := (hr.2.2.1 _ (hx.trans (hp j).le)).2 _ ha.1 _ ha.2.1 ha.2.2.1 le_rfl
      have hz := (Nat.le_of_dvd ((by decide : 0 < 35).trans_le (a_odd_and_ge_35 (hg j).1).2)
        (hg j).2.2.1).trans (hy.trans (Nat.pow_le_pow_left ih l))
      rw [← pow_mul,linkWidth,mul_assoc] at hz
      rwa [linkWidth,pow_succ]
  refine ⟨Q,fun j => a (T j+1),fun j => a (T j+1+1),h0,?_,?_,fun j => ⟨hlo j,?_⟩⟩
  · intro j v he
    apply ht.injective
    exact le_antisymm ((hf v).2 _ (he ▸ (hf j).1)) ((hf j).2 _ (he.symm ▸ (hf v).1))
  · intro j v he
    exact ht.injective (Nat.succ.inj (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos _))
      (Set.mem_Ici.mpr (Nat.succ_pos _)) he))
  refine h.link hr hx hh hs hd (hlarge j) (hf j) (hg j) hc (fun hj => ?_)
  apply (Nat.pow_le_pow_left (bound j) l).trans
  rw [← pow_mul,linkWidth,linkWidth,mul_assoc]
  apply Nat.pow_le_pow_right hx'
  apply Nat.mul_le_mul_left
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by omega) hj

#print axioms LastShared.rough_walk
