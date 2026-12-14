import goodApi
namespace PrimeCollision
open PairGrid OMA.S_oeis_a242292 Finset
open scoped Classical
variable {n m X p q R k L T D : ℕ}

noncomputable def special (n : ℕ) :=
  (Ico 1 n).filter (fun k => Related n k ∧ ¬∃ j : ℕ, n = 2^j)

theorem special_single (h : Large n L) : (special n).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨h1,hpow⟩ := (mem_filter.mp hi).2
  obtain ⟨r,hr,hr2,hd⟩ := odd_witness h.parts.1 hpow
  exact related_eq h1 (mem_filter.mp hj).2.1 hr hr2 hd h.up (by have := h.lo; omega) h.fifth

theorem from_special (h : Large n L) (hp : p.Prime) (hpL : L < p) (hk : k ∈ special n)
    (hd : p ∣ 2^k-k) : p^(2^n-n).factorization p ∣ 2^k-k := by
  obtain ⟨hr,hnp⟩ := (mem_filter.mp hk).2
  obtain ⟨t,l,a,ht,htl,hl,_,h1,h2⟩ := normalized_relation hr hnp h.up
  let v := (2^n-n).factorization p
  have ha : Above l (p^v) := by
    intro r hr hdr
    rw [← (hp.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hdr)]
    exact hl.trans_lt hpL
  have hp2 : p ≠ 2 := by have := h.lo; omega
  exact composite_lift ((prime_odd hp hp2).symm.pow_left v)
    (ht.trans htl) ha (pow_dvd_pow_of_dvd hd v) (Nat.ordProj_dvd _ _) h1 h2

def FirstPower (n R p : ℕ) : Prop := p.Prime ∧ p^R ∣ 2^n-n ∧
  ∀ k : ℕ, 0 < k → k < n → ¬p^R ∣ 2^k-k

theorem power_supply (h : Large n L) (hbad : ¬∃ p, Prim n p)
    (hR : 0 < R) (hD : 3 ≤ D) (ht : n ≤ T*D) (hl : 2^D*n^T < 2^R)
    (hn : ¬∃ q, q ≠ p ∧ FirstPower n R q) :
    Supplied n (cut n L) p (good n ∪ special n) (fun _ => R) := by
  constructor
  · intro k hk
    rcases mem_union.mp hk with hh|hh
    · exact ⟨(mem_good.mp hh).2.1,(mem_good.mp hh).1,hR⟩
    · obtain ⟨hk,hkn⟩ := mem_Ico.mp (mem_filter.mp hh).1
      exact ⟨hk,hkn,hR⟩
  intro q hq hqn hh hqp
  let v := (2^n-n).factorization q
  rcases le_or_gt v R with hv|hv
  · have hex : ∃ k : ℕ, 0 < k ∧ q ∣ 2^k-k := ⟨n,h.parts.1,hqn⟩
    let k := Nat.find hex
    obtain ⟨hk,hkq⟩ := Nat.find_spec hex
    have hprim : Prim k q := ⟨hq,hkq,fun i hi hik hqi => Nat.find_min hex hik ⟨hi,hqi⟩⟩
    have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨h.parts.1,hqn⟩)
      fun he => hbad ⟨q,he ▸ hprim⟩
    exact ⟨k,mem_union_left _ (mem_good.mpr ⟨hkn,hk,q,hprim⟩),
      (Nat.pow_dvd_pow q hv).trans (pow_dvd_pow_of_dvd hkq R)⟩
  have hqR : q^R ∣ 2^n-n := (Nat.pow_dvd_pow q hv.le).trans (Nat.ordProj_dvd _ _)
  obtain ⟨k,hk,hkn,hd⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ q^R ∣ 2^k-k := by
    by_contra! hnone
    exact hn ⟨q,hqp,hq,hqR,hnone⟩
  obtain ⟨hnp,hr⟩ := modulus_structure hk hkn hd hqR ht hD
    (hl.trans_le (Nat.pow_le_pow_left hq.two_le _))
  have hs : k ∈ special n := mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,hr,hnp⟩
  have htr := from_special h hq ((cut_bounds h).1.trans_lt hh) hs
    ((dvd_pow_self q hR.ne').trans hd)
  exact ⟨k,mem_union_right _ hs,htr.trans (dvd_pow_self _ hR.ne')⟩

theorem peak_room (hm : 1024 ≤ m) (hu : n < 2^(16*m)) :
    2^(2^(8*m))*n^(2^(8*m)) < 2^(2^(11*m)) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu.le _))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  rw [show 11*m=3*m+8*m by ring,pow_add]
  rw [← one_add_mul]
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  have h1 : 1+16*m < m^2 := by nlinarith
  have h2 := (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 2 ≤ 64)).trans
    ((Nat.pow_le_pow_left (Nat.le_succ m) _).trans (log_sixtyfour hm))
  exact h1.trans_le (h2.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem peak_enough (hm : 1024 ≤ m) (hu : L ≤ 16*m) {c : ℕ} (hc : c ≤ 2^m) :
    10240*L^53*c*(c*2^(11*m)) ≤ 2^(15*m) := by
  have hh : 10240*L^53 ≤ 2^(2*m) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 53)).trans
    rw [mul_pow,← mul_assoc,two_mul,pow_add]
    have h1 : 10240*16^53 ≤ 2^m :=
      (by decide : 10240*16^53 ≤ 2^230).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 := (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 53 ≤ 64)).trans
      ((Nat.pow_le_pow_left (Nat.le_succ m) _).trans (log_sixtyfour hm))
    exact Nat.mul_le_mul h1 h2
  apply (Nat.mul_le_mul (Nat.mul_le_mul hh hc) (Nat.mul_le_mul_right _ hc)).trans_eq
  rw [← pow_add,← pow_add,← pow_add]; congr 1; ring

set_option exponentiation.threshold 2048 in
theorem another_power (hm : 1024 ≤ m) (hX : X ≤ 2^(16*m)) (hn : n < X)
    (hlo : 2^(15*m) ≤ n) (hg : (good X).card < 2^m)
    (hbad : ¬∃ p, Prim n p) (hp : p.Prime) :
    ∃ q, q ≠ p ∧ FirstPower n (2^(11*m)) q := by
  have hu := hn.trans_le hX
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1024 ≤ 15*m)).trans hlo
  obtain ⟨h,hl⟩ := log_large ht
  have hsub : good n ⊆ good X := by
    intro k hk
    exact mem_good.mpr ⟨(mem_good.mp hk).1.trans hn,(mem_good.mp hk).2⟩
  have hc : (good n ∪ special n).card ≤ 2^m := by
    apply (card_union_le _ _).trans
    have := card_le_card hsub
    have := special_single h
    omega
  by_contra hnone
  have hT : n ≤ 2^(8*m)*2^(8*m) := by rw [← pow_add,show 8*m+8*m=16*m by omega]; exact hu.le
  have hD : 3 ≤ 2^(8*m) := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := power_supply h hbad (by positivity) hD hT (peak_room hm hu) hnone
  have he := supplied_count h hl hp hbad hs
  rw [sum_const,smul_eq_mul] at he
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 h.parts.1.ne').trans_lt hu)
  exact he.not_ge ((peak_enough hm (show Nat.log 2 n+1 ≤ 16*m from hlog) hc).trans hlo)

#print axioms another_power

noncomputable def freshPowers (X R n : ℕ) :=
  (supportBefore X).filter (FirstPower n R)

theorem mem_fresh (hn : 0 < n) (hu : n < X) (hr : 0 < R)
    (hp : FirstPower n R p) : p ∈ freshPowers X R n := by
  have hd := (dvd_pow_self p hr.ne').trans hp.2.1
  have hd' : p ∣ termsProd (Ico 1 X) := hd.trans
    (dvd_prod_of_mem (fun k => 2^k-k) (mem_Ico.mpr ⟨hn,hu⟩))
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.1,hd',(termsProd_pos _).ne'⟩,hp⟩

theorem fresh_disjoint (R X : ℕ) {S : Finset ℕ} (hs : ∀ n ∈ S, 0 < n) :
    Set.PairwiseDisjoint (↑S : Set ℕ) (freshPowers X R) := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨_,h1,h2⟩ := (mem_filter.mp hpi).2
  obtain ⟨_,h3,h4⟩ := (mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact h4 _ (hs i hi) hl h1
  · exact h2 _ (hs j hj) hl h3

theorem double_support (hm : 1024 ≤ m) (hX : X ≤ 2^(16*m)) (hg : (good X).card < 2^m) :
    2*X ≤ (supportBefore X).card + 2*(good X).card + 2*2^(15*m) := by
  let S := Ico (2^(15*m)) X \ good X
  let R := 2^(11*m)
  have hS (i : ℕ) (hi : i ∈ S) : 2^(15*m) ≤ i ∧ i < X ∧ ¬∃ p, Prim i p := by
    obtain ⟨hi,hh⟩ := mem_sdiff.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact ⟨h1,h2,fun he => hh (mem_good.mpr ⟨h2,lt_of_lt_of_le (by positivity) h1,he⟩)⟩
  have hpos (i : ℕ) (hi : i ∈ S) := lt_of_lt_of_le (by positivity : 0 < 2^(15*m)) (hS i hi).1
  have htwo (i : ℕ) (hi : i ∈ S) : 2 ≤ (freshPowers X R i).card := by
    obtain ⟨h1,h2,h3⟩ := hS i hi
    obtain ⟨p,_,hp⟩ := another_power hm hX h2 h1 hg h3 Nat.prime_two
    obtain ⟨q,hqp,hq⟩ := another_power hm hX h2 h1 hg h3 hp.1
    have hsub : ({q,p} : Finset ℕ) ⊆ freshPowers X R i :=
      insert_subset (mem_fresh (hpos i hi) h2 (by unfold R; positivity) hq)
        (singleton_subset_iff.mpr (mem_fresh (hpos i hi) h2 (by unfold R; positivity) hp))
    simpa [hqp] using card_le_card hsub
  have hsum : 2*S.card ≤ (supportBefore X).card := by
    have hsub : S.biUnion (freshPowers X R) ⊆ supportBefore X := by
      intro p hp
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hi).1
    apply le_trans _ (card_le_card hsub)
    rw [card_biUnion (fresh_disjoint R X hpos)]
    simpa [mul_comm] using sum_le_sum (s := S) (f := fun _ => (2:ℕ))
      (g := fun i => (freshPowers X R i).card) htwo
  have hle : (Ico (2^(15*m)) X).card ≤ S.card + (good X).card := by
    apply le_trans _ (card_union_le S (good X))
    apply card_le_card
    intro i hi
    by_cases hg : i ∈ good X
    · exact mem_union_right _ hg
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hg⟩)
  rw [Nat.card_Ico] at hle
  omega

#print axioms double_support
end PrimeCollision
