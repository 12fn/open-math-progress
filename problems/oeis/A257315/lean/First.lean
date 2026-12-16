import Tall
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y q c l i j k m e : ℕ}

def Spill (V i : ℕ) : Prop :=
  3 ≤ i ∧ a (i-1) ≤ V ∧ a i ≤ V ∧ V < a (i+1)

def SpillPrime (U V q : ℕ) : Prop :=
  U < q ∧ q ≤ V ∧ q.Prime ∧ ∃ i, Spill V i ∧ q = (a i).minFac

lemma first_spill (hu : 35 ≤ U) (huv : U ≤ V) (hc : Control U V)
    (hj : 2 ≤ j) (hh : V < a j) :
    ∃ i, Spill V i ∧ i < j ∧ ∀ k, i < k → k ≤ j → U < a k := by
  classical
  have hj' : 2 < j := by
    rcases hj.eq_or_lt with he|hl
    · subst j; exact (hh.not_ge (hu.trans huv)).elim
    exact hl
  obtain ⟨t,ht,htj,hat,hrest⟩ := final_before (P := fun x => a x ≤ U)
    (i := 2) hu hj'
  let P (i : ℕ) := t ≤ i ∧ V < a (i+1)
  have hex : ∃ i, P i := ⟨j-1,by omega,by rw [Nat.sub_add_cancel (by omega)]; exact hh⟩
  let i := Nat.find hex
  obtain ⟨hti,hbig⟩ : P i := Nat.find_spec hex
  have hij : i < j := by
    have := Nat.find_min' hex (show P (j-1) from
      ⟨by omega,by rw [Nat.sub_add_cancel (by omega)]; exact hh⟩)
    unfold i
    omega
  have hti' : t < i := by
    rcases hti.eq_or_lt with he|hl
    · obtain ⟨d,_,hp,hd,_⟩ := has_shared t ht
      rw [← he] at hbig
      have hge := (a_odd_and_ge_35 ht).2
      exact (hbig.not_ge (hc t ht d hp hd ((Nat.le_of_dvd (by omega) hd).trans hat))).elim
    exact hl
  have hlo (u : ℕ) (hu : t ≤ u) (hui : u ≤ i) : a u ≤ V := by
    rcases hu.eq_or_lt with rfl|hl
    · exact hat.trans huv
    by_contra! hgt
    exact Nat.find_min hex (show u-1 < i by omega)
      ⟨by omega,by rw [Nat.sub_add_cancel (by omega)]; exact hgt⟩
  refine ⟨i,⟨by omega,hlo _ (by omega) (by omega),hlo i hti le_rfl,hbig⟩,hij,?_⟩
  intro k hik hkj
  rcases hkj.eq_or_lt with rfl|hl
  · exact huv.trans_lt hh
  exact lt_of_not_ge (hrest k (by omega) hl)


lemma spill_prime (hc : Control X Y) (hx : Spill Y i) :
    SpillPrime X Y (a i).minFac := by
  have hg := (a_odd_and_ge_35 (le_trans (by decide : 2 ≤ 3) hx.1)).2
  have hp := Nat.minFac_prime (by omega : a i ≠ 1)
  refine ⟨?_,(Nat.minFac_le (by omega : 0 < a i)).trans hx.2.2.1,hp,i,hx,rfl⟩
  exact lt_of_not_ge (fun h => hx.2.2.2.not_ge
    (hc _ (le_trans (by decide : 2 ≤ 3) hx.1) _ hp (Nat.minFac_dvd _) h))

lemma spill_inj (hx : Spill Y i) (hy : Spill Y j)
    (he : (a i).minFac = (a j).minFac) : i = j := by
  have hg := (a_odd_and_ge_35 (le_trans (by decide : 2 ≤ 3) hx.1)).2
  have hp := Nat.minFac_prime (by omega : a i ≠ 1)
  have hd : (a i).minFac ∣ a j := he.symm ▸ Nat.minFac_dvd _
  rcases lt_trichotomy i j with hl|hl|hl
  · exact (hx.2.2.2.not_ge ((later_ge (le_trans (by decide : 2 ≤ 3) hx.1) hl hp (Nat.minFac_dvd _) hd).trans hy.2.2.1)).elim
  · exact hl
  exact (hy.2.2.2.not_ge ((later_ge (le_trans (by decide : 2 ≤ 3) hy.1) hl hp hd (Nat.minFac_dvd _)).trans hx.2.2.1)).elim

lemma count_spills (h : Scale A U V W) :
    ∃ S : Finset ℕ, Nat.card (Returns U V)+1 ≤ S.card ∧ ∀ q ∈ S, SpillPrime U V q := by
  classical
  have ex (x : Returns U V) := first_spill (h.start.trans h.nu) h.uv h.c2
    x.property.1 x.property.2.1
  choose i hi using ex
  obtain ⟨m,hm,hl⟩ := last_below (h.start.trans (h.nu.trans h.uv))
  obtain ⟨j,hj,hjm,hafter⟩ := first_spill (h.start.trans h.nu) h.uv h.c2
    (Nat.le_succ_of_le hm.1) hm.2.2.1
  have hsep (x y : Returns U V) (hlt : x.val < y.val) : i x ≠ i y := by
    intro he
    have hlow := x.property.2.2.2.trans h.uv
    rcases (show x.val+1 ≤ y.val from hlt).eq_or_lt with ht|ht
    · have hh := y.property.2.2.1
      rw [← ht] at hh
      exact hh.not_ge hlow
    exact ((hi y).2.2 (x.val+2) (by have := (hi x).2.1; omega) ht).not_ge x.property.2.2.2
  have hne (x : Returns U V) : i x ≠ j := by
    intro he
    have hlt := (hi x).2.1
    have hlow := x.property.2.2.2
    rcases le_or_gt (x.val+2) (m+1) with hx|hx
    · exact (hafter _ (by omega) hx).not_ge hlow
    exact (hl (x.val+2) (by omega)).not_ge (hlow.trans h.uv)
  let J : Option (Returns U V) → ℕ := fun x => x.elim j i
  have hh (x : Option (Returns U V)) : Spill V (J x) := by
    cases x with
    | none => exact hj
    | some x => exact (hi x).1
  have hJ : Function.Injective J := by
    intro x y hxy
    cases x <;> cases y
    · rfl
    · exact (hne _ hxy.symm).elim
    · exact (hne _ hxy).elim
    rename_i x y
    rcases lt_trichotomy x.val y.val with hlt|he|hlt
    · exact (hsep x y hlt hxy).elim
    · exact congrArg some (Subtype.ext he)
    exact (hsep y x hlt hxy.symm).elim
  let _ := Fintype.ofFinite (Returns U V)
  let F := fun x => (a (J x)).minFac
  have hinj : Function.Injective F :=
    fun x y he => hJ (spill_inj (hh x) (hh y) he)
  refine ⟨Finset.univ.image F,?_,?_⟩
  · rw [Finset.card_image_of_injOn hinj.injOn,Finset.card_univ,Fintype.card_option,
      Nat.card_eq_fintype_card]
  intro q hq
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
  exact spill_prime h.c2 (hh x)


def SpillBand (l W R q : ℕ) : Prop :=
  ∃ X, W ≤ X ∧ X^l ≤ R ∧ SpillPrime X (X^l) q

lemma sample_spills (hl : 1 ≤ l) (ha : 35 ≤ A)
    (hctrl : ∀ X ≥ A, X ≤ X^l ∧ Control X (X^l))
    (hmin : ∀ X ≥ A, m ≤ retCount l X) (n : ℕ) :
    ∃ S : Finset ℕ, n*(m+1) ≤ S.card ∧
      ∀ q ∈ S, SpillBand l (A^(l^3)) (A^(l^(3+2*n))) q := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,hp⟩ := ih
    let Z := A^(l^(3+2*n))
    have haz : A ≤ Z := Nat.le_self_pow (pow_pos hl _).ne' _
    have hwz : A^(l^3) ≤ Z :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hl (by omega))
    obtain ⟨h1,c1⟩ := hctrl Z haz
    obtain ⟨h2,c2⟩ := hctrl _ (haz.trans h1)
    obtain ⟨h3,c3⟩ := hctrl _ ((haz.trans h1).trans h2)
    obtain ⟨T,ht,hpt⟩ := count_spills ⟨ha.trans haz,h1,h2,h3,c1,c2,c3⟩
    have hdis : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨X,_,hX,h⟩ := hp q hq
      exact (hpt q hq').1.not_ge (h.2.1.trans (hX.trans h1))
    have he : A^(l^(3+2*(n+1))) = (Z^l)^l := by
      rw [show 3+2*(n+1) = 3+2*n+1+1 by omega,pow_succ l,pow_succ l,pow_mul A,pow_mul A]
    refine ⟨S ∪ T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint hdis,add_mul,one_mul]
      exact Nat.add_le_add hs ((Nat.add_le_add_right (hmin _ haz) 1).trans ht)
    intro q hq
    rw [he]
    rcases Finset.mem_union.mp hq with hq|hq
    · obtain ⟨X,hx,hX,h⟩ := hp q hq
      exact ⟨X,hx,hX.trans (h1.trans h2),h⟩
    exact ⟨_,hwz.trans h1,le_rfl,hpt _ hq⟩


