import Pop
namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset

theorem good_count {s B j : ℕ} (hs : SoundMask s) :
    pop j (s &&& (2^(B+1)-1)) ≤ (good 0 B).card := by
  rw [pop_spec]
  apply card_le_card
  intro x hx
  have hh := (mem_filter.mp hx).2
  rw [testBit_and, Bool.and_eq_true, testBit_two_pow_sub_one, decide_eq_true_eq] at hh
  have hp := hs x hh.1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos_of_good hp, Nat.le_of_lt_succ hh.2⟩,hp⟩

theorem pi_count {L e r : ℕ} (he : L ≤ 2^e) (hr : L ≤ (r+2)^2) :
    primeCounting (L-1) ≤ pop e (sieve L e r) := by
  rw [pop_spec, ← primesLE_card_eq_primeCounting]
  apply card_le_card
  intro x hx
  obtain ⟨hle,hp⟩ := mem_primesLE.mp hx
  have := hp.two_le
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),(sieve_spec (by omega) he hr).mpr hp⟩

theorem beyond {t u : ℕ} (ht : 100001 ≤ t) (hu : t ≤ u)
    (h₁ : 12168 ≤ (good 0 100001).card)
    (h₂ : primeCounting (intervalCount 100001) ≤ 1051) :
    11000 + primeCounting (intervalCount t) ≤ (good 0 u).card := by
  have hm := levels ht hu
  have he : good 0 u = good 0 100001 ∪ good 100001 u := by
    unfold good
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by decide) (ht.trans hu)]
  have hd : Disjoint (good 0 100001) (good 100001 u) := by
    rw [disjoint_left]
    intro x hx hy
    have h := mem_Ioc.mp (mem_filter.mp hx).1
    have h' := mem_Ioc.mp (mem_filter.mp hy).1
    omega
  rw [he,card_union_of_disjoint hd]
  omega

theorem head_lower : 12168 ≤ (good 0 100001).card := by
  have h := good_count (B := 100001) (j := 17) fullMask_sound
  rw [show 100001+1 = 100002 by rfl] at h
  exact mask_count.ge.trans h

theorem count_upper : primeCounting (intervalCount 100001) ≤ 1051 := by
  rw [index_count]
  have h := pi_count (L := 8393) (e := 14) (r := 91) (by decide) (by decide)
  rw [prime_count] at h
  exact h

def estimate (m : ℕ) : ℕ :=
  let r := m/2
  let x := 2^(m-4)
  let L := (2^m - (m+1))/m
  let U := ((2*r)*2^r + 4*x)/(2*r)
  let d := m-6
  11000 + (min ((L-U)/4) (2^d) - (d+1))/d

theorem estimate_lower {m n : ℕ} (hm : 24 ≤ m) (hn : 2^m ≤ n) :
    estimate m ≤ (good 0 (n/2)).card := by
  let x := 2^(m-4)
  have hx : 100001 ≤ x :=
    le_trans (by decide : 100001 ≤ 2^20) (Nat.pow_le_pow_right (by decide) (by omega))
  have he : 16*x = 2^m := by
    unfold x
    rw [show 16 = 2^4 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  obtain ⟨t,ht,hf⟩ := four_steps x
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  rw [he] at hf
  have hh := beyond (hx.trans hl) (show t ≤ n/2 by omega) head_lower count_upper
  apply le_trans _ hh
  let r := m/2
  let L := (2^m - (m+1))/m
  let U := ((2*r)*2^r + 4*x)/(2*r)
  have ha : L ≤ primeCounting (2^m) := by
    have h := pi_lower (le_refl (2^m))
    exact Nat.div_le_of_le_mul (by omega)
  have hb : primeCounting x ≤ U := by
    unfold U
    rw [Nat.le_div_iff_mul_le (by unfold r; omega), mul_comm]
    exact pi_upper x r
  let d := m-6
  let y := min ((L-U)/4) (2^d)
  have hy : y ≤ intervalCount t := by unfold y; omega
  have hp := pi_lower (show y ≤ 2^d from min_le_right _ _)
  change 11000 + (y-(d+1))/d ≤ _
  apply Nat.add_le_add_left
  apply le_trans _ (monotone_primeCounting hy)
  exact Nat.div_le_of_le_mul (by omega)

set_option maxRecDepth 4096 in
theorem estimate_strong : ∀ i : Fin 10,
    (i.val+24+11) * 2^(i.val+24+1) < 5 * (estimate (i.val+24))^2 := by
  decide +kernel

def poly (j : ℕ) := 4*(2*j+12)*(16*(2*j)^2)^2

theorem poly_step (j : ℕ) : poly (j+17+1) ≤ 4*poly (j+17) := by
  unfold poly
  ring_nf
  gcongr <;> norm_num

theorem poly_strong {j : ℕ} (hj : 17 ≤ j) : poly j < 5*2^(2*j) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    have hs := poly_step (j-17)
    rw [Nat.sub_add_cancel h] at hs
    rw [mul_add, mul_one, pow_add]
    omega

theorem big_bound {m n : ℕ} (hm : 34 ≤ m) (hn : 2^m ≤ n) :
    (m+11)*2^(m+1) < 5*(good 0 (n/2)).card^2 := by
  let j := m/2
  have hj : 17 ≤ j := by unfold j; omega
  have he : 2*j ≤ m := by unfold j; omega
  have hu : m ≤ 2*j+1 := by unfold j; omega
  let b := 2^(2*j-9)
  have hb : 512*b = 2^(2*j) := by
    unfold b
    rw [show 512 = 2^9 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hN := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hn
  let R := (good 0 (n/2)).card
  let D := 16*(2*j)^2
  have hs : 2^(2*j) ≤ D*R := by
    have hd := dyadic_mass (show 16 ≤ j by omega) hb
    rw [hb] at hd
    apply le_trans hd
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro k hk
    obtain ⟨h,hg⟩ := mem_filter.mp hk
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hg⟩
  have hp := poly_strong hj
  change 4*(2*j+12)*D^2 < 5*2^(2*j) at hp
  apply lt_of_le_of_lt (b := (2*j+12)*2^(2*j+2))
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (D^2))
  calc
    _ = 4*(2*j+12)*D^2 * 2^(2*j) := by rw [pow_add]; ring
    _ < 5*2^(2*j) * 2^(2*j) := Nat.mul_lt_mul_of_pos_right hp (by positivity)
    _ ≤ 5*(D*R) * (D*R) := by gcongr
    _ = _ := by change _ = 5*R^2*D^2; ring

theorem all_bound {m n : ℕ} (h : 1000001 < n) (hn : 2^m ≤ n) :
    (m+11)*2^(m+1) < 5*(good 0 (n/2)).card^2 := by
  by_cases hl : m ≤ 23
  · have hs : 12168 ≤ (good 0 (n/2)).card := by
      apply head_lower.trans
      apply card_le_card
      exact filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    calc
      _ ≤ (23+11)*2^(23+1) := by gcongr; decide
      _ < 5*12168^2 := by decide
      _ ≤ _ := by gcongr
  by_cases hu : 34 ≤ m
  · exact big_bound hu hn
  have ht := estimate_strong ⟨m-24,by omega⟩
  dsimp only at ht
  rw [Nat.sub_add_cancel (by omega : 24 ≤ m)] at ht
  exact lt_of_lt_of_le ht (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left
    (estimate_lower (by omega) hn) _))

def F (n j : ℕ) := ∑ m ∈ Icc (n+1-2^j) n, (ordered m).card

theorem top_sum {n j : ℕ} (hn : n < 2^j) : (good 0 (n/2)).card^2 ≤ F n j := by
  let G := good 0 (n/2)
  have h : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(G ×ˢ G) ↑(Icc (n+1-2^j) n) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have hx' := mem_Ioc.mp (mem_filter.mp hx).1
    have hy' := mem_Ioc.mp (mem_filter.mp hy).1
    exact mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  rw [sq, ← card_product, card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro m hm
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hx
    obtain ⟨hxy,he⟩ := mem_filter.mp hx
    obtain ⟨hx',hy'⟩ := mem_product.mp hxy
    have ht : m-x = y := by change x+y=m at he; omega
    exact mem_ordered.mpr ⟨(mem_filter.mp hx').2,ht.symm ▸ (mem_filter.mp hy').2⟩
  · rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ he
    have ha : x+y=m := (mem_filter.mp h₁).2
    have hb : z+w=m := (mem_filter.mp h₂).2
    change x=z at he
    exact Prod.ext he (show y=w by omega)

theorem iteration {n : ℕ} (ha : a n ≤ 1) {j : ℕ}
    (h : ∀ i < j, (i+10)*F n (i+1) ≤ 2*(i+11)*F n i) :
    5*F n j ≤ (j+10)*2^j := by
  induction j with
  | zero =>
    have hh := ordered_small ha
    simp [F]
    omega
  | succ j ih =>
    have hh := ih (fun i hi => h i (by omega))
    have ht := h j (by omega)
    apply le_of_mul_le_mul_left _ (show 0 < j+10 by omega)
    rw [pow_succ]
    linarith only [ht, Nat.mul_le_mul_left (2*(j+11)) hh]

theorem bad_scale {n : ℕ} (hn : 1000001 < n) (ha : a n ≤ 1) :
    ∃ j ≤ Nat.log 2 n, 2*(j+11)*F n j < (j+10)*F n (j+1) := by
  by_contra! h
  let m := Nat.log 2 n
  have hb := all_bound hn (pow_log_le_self 2 (by omega : n ≠ 0))
  have ht := top_sum (lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hs := iteration (j := m+1) ha (fun i hi => h i (by unfold m at hi; omega))
  unfold m at hs
  exact hb.not_ge ((Nat.mul_le_mul_left 5 ht).trans hs)

theorem of_doubling
    (h : ∀ n > 1000001, ∀ j ≤ Nat.log 2 n, (j+10)*F n (j+1) ≤ 2*(j+11)*F n j) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hl | hl
  · exact Seg.through_million hn hl
  by_contra! ha
  obtain ⟨j,hj,h'⟩ := bad_scale hl ha
  exact h'.not_ge (h n hl j hj)
end A239428.Scale
