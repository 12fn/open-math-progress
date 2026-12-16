import OMAReductions.R_mo_443850_R1

open Finset OMA.R_mo_443850_R1

namespace Sieve443850

/- Each prime modulus has only four possible lifts in the short interval. -/
def slots (p m s : ℕ) : List ℕ :=
  let r := (p * s) % m
  [r, m - r, m + r, 2*m - r]

lemma two_lifts {m a r : ℕ} (ha : a < 2*m) (hr : r < m)
    (he : (a : ZMod m) = r) : a = r ∨ a = m + r := by
  have h := (ZMod.natCast_eq_natCast_iff a r m).mp he
  by_cases hsmall : a < m
  · exact Or.inl (h.eq_of_lt_of_lt hsmall hr)
  right
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_sub_mod (by omega : a ≥ m), Nat.mod_eq_of_lt (by omega : a-m < m),
    Nat.mod_eq_of_lt hr] at h
  omega

lemma mem_slots {p m s a : ℕ} (hp : p.Prime) (hm : m.Prime) (hu : 2*m < p)
    (hs : m ∣ s^2 + 1) (ha : a ≤ 2*m) (hd : 5*m ∣ p^2 + a^2) :
    a ∈ slots p m s := by
  let _ : Fact m.Prime := ⟨hm⟩
  have h0 : m ∣ p^2 + a^2 := (dvd_mul_left m 5).trans hd
  have hn : ¬ m ∣ a := by
    intro h
    have hmp := hm.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_pow h (by decide : 2 ≠ 0))).mpr h0)
    have := (Nat.dvd_prime_two_le hp hm.two_le).mp hmp
    omega
  have ha' : a < 2*m := lt_of_le_of_ne ha (fun he => hn (he ▸ dvd_mul_left m 2))
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun he => hn (he ▸ dvd_zero m))
  let r := (p*s) % m
  have hr : r < m := Nat.mod_lt _ hm.pos
  have he : (a : ZMod m)^2 = (r : ZMod m)^2 := by
    have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr h0
    have h2 := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at h1 h2
    dsimp [r]
    rw [ZMod.natCast_mod, Nat.cast_mul]
    linear_combination h1 - (p : ZMod m)^2 * h2
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false]
  change a = r ∨ a = m-r ∨ a = m+r ∨ a = 2*m-r
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · rcases two_lifts ha' hr h with h | h <;> omega
  · have he' : ((2*m-a : ℕ) : ZMod m) = r := by
      rw [Nat.cast_sub ha, Nat.cast_mul, ZMod.natCast_self, h]
      ring
    rcases two_lifts (by omega : 2*m-a < 2*m) hr he' with h | h <;> omega

def moduli (p : ℕ) := (range p).filter fun m => m.Prime ∧ m % 4 = 1 ∧ p < 4*m ∧ 2*m < p

def pairs (p : ℕ) := (moduli p ×ˢ range p).filter fun x =>
  x.2 ≤ 2*x.1 ∧ 5*x.1 ∣ p^2 + x.2^2

def co (p : ℕ) (x : ℕ × ℕ) := (p^2 + x.2^2) / (5*x.1)

def sqprimes (b : ℕ) := (range (b.sqrt + 1)).filter fun q => q.Prime ∧ q^2 ∣ b

def hits (p : ℕ) (x : ℕ × ℕ) :=
  (if 5 ∣ co p x then 1 else 0) + (sqprimes (co p x)).card

def target (p : ℕ) := 2 + ∑ x ∈ pairs p, hits p x < (moduli p).card

lemma target_iff : H2 ↔ ∀ p : ℕ, p.Prime → 524 ≤ p → target p := Iff.rfl

lemma list_cover {S : Finset ℕ} {L : List ℕ} {f g : ℕ → ℕ}
    (h : ∀ a ∈ S, a ∈ L ∧ f a ≤ g a) :
    ∑ a ∈ S, f a ≤ (L.map g).sum := by
  induction L generalizing S with
  | nil =>
    have hs : S = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => List.not_mem_nil (h a ha).1
    simp [hs]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a ∈ S
    · rw [← Finset.add_sum_erase _ _ ha]
      refine Nat.add_le_add (h a ha).2 (ih ?_)
      intro b hb
      obtain ⟨hne, hb⟩ := mem_erase.mp hb
      exact ⟨(List.mem_cons.mp (h b hb).1).resolve_left hne, (h b hb).2⟩
    · refine (ih ?_).trans (Nat.le_add_left _ _)
      intro b hb
      have hne : b ≠ a := fun he => ha (he ▸ hb)
      exact ⟨(List.mem_cons.mp (h b hb).1).resolve_left hne, (h b hb).2⟩

lemma co_lt {p : ℕ} {x : ℕ × ℕ} (hx : x ∈ pairs p) : co p x < p := by
  obtain ⟨hx, ha, hd⟩ := mem_filter.mp hx
  obtain ⟨_, _, _, hl, hu⟩ := mem_filter.mp (mem_product.mp hx).1
  obtain ⟨b, he, _, hb⟩ := cofactor_bounds hl hu ha hd
  unfold co
  rwa [he, Nat.mul_div_cancel_left _ (by omega : 0 < 5*x.1)]

def slotCost (Q : List ℕ) (p m a : ℕ) :=
  if 5 ∣ p^2+a^2 then
    let b := co p (m,a)
    (if 5 ∣ b then 1 else 0) + (Q.map fun q => if q^2 ∣ b then 1 else 0).sum
  else 0

def row (Q : List ℕ) (p : ℕ) (z : ℕ × ℕ) :=
  ((slots p z.1 z.2).map (slotCost Q p z.1)).sum

lemma slotCost_bound {p m a : ℕ} {Q : List ℕ}
    (hQ : ∀ q : ℕ, q.Prime → q^2 < p → q ∈ Q)
    (hx : (m,a) ∈ pairs p) : hits p (m,a) ≤ slotCost Q p m a := by
  have hd : 5*m ∣ p^2+a^2 := (mem_filter.mp hx).2.2
  rw [slotCost, if_pos ((dvd_mul_right 5 m).trans hd), hits]
  apply Nat.add_le_add_left
  rw [Finset.card_eq_sum_ones]
  apply list_cover
  intro q hq
  obtain ⟨hsize, hprime, hdiv⟩ := mem_filter.mp hq
  have hlt := (Nat.le_sqrt'.mp (Nat.le_of_lt_succ (mem_range.mp hsize))).trans_lt (co_lt hx)
  exact ⟨hQ q hprime hlt, by simp [hdiv]⟩

def fiber (p m : ℕ) := (range p).filter fun a => a ≤ 2*m ∧ 5*m ∣ p^2 + a^2

lemma sum_fibers (p : ℕ) (f : ℕ × ℕ → ℕ) :
    ∑ x ∈ pairs p, f x = ∑ m ∈ moduli p, ∑ a ∈ fiber p m, f (m,a) := by
  simp only [pairs, fiber, sum_filter, sum_product]

lemma row_bound {p : ℕ} {Q : List ℕ} (hp : p.Prime)
    (hQ : ∀ q : ℕ, q.Prime → q^2 < p → q ∈ Q) (z : ℕ × ℕ)
    (hm : z.1 ∈ moduli p) (hs : z.1 ∣ z.2^2+1) :
    ∑ a ∈ fiber p z.1, hits p (z.1,a) ≤ row Q p z := by
  obtain ⟨_, hprime, _, _, hu⟩ := mem_filter.mp hm
  apply list_cover
  intro a ha
  obtain ⟨hap, ha, hd⟩ := mem_filter.mp ha
  exact ⟨mem_slots hp hprime hu hs ha hd, slotCost_bound hQ
    (mem_filter.mpr ⟨mem_product.mpr ⟨hm, hap⟩, ha, hd⟩)⟩

def active (T : List (ℕ × ℕ)) (p : ℕ) : List (ℕ × ℕ) :=
  T.filter (fun z => decide (p < 4*z.1 ∧ 2*z.1 < p))

def compareRows (T : List (ℕ × ℕ)) (Q : List ℕ) (p : ℕ) : Prop :=
  2 + ((active T p).map (row Q p)).sum < (active T p).length

instance (T : List (ℕ × ℕ)) (Q : List ℕ) (p : ℕ) : Decidable (compareRows T Q p) := by
  unfold compareRows
  infer_instance

lemma mem_active {T : List (ℕ × ℕ)} {p : ℕ} {z : ℕ × ℕ} :
    z ∈ active T p ↔ z ∈ T ∧ p < 4*z.1 ∧ 2*z.1 < p := by
  simp [active]

lemma compareRows_sound {p : ℕ} {T : List (ℕ × ℕ)} {Q : List ℕ}
    (hp : p.Prime)
    (hQ : ∀ q : ℕ, q.Prime → q^2 < p → q ∈ Q)
    (hn : (T.map Prod.fst).Nodup)
    (hs : ∀ z ∈ T, z.1.Prime ∧ z.1 % 4 = 1 ∧ z.1 ∣ z.2^2 + 1)
    (hc : ∀ m ∈ moduli p, m ∈ T.map Prod.fst)
    (h : compareRows T Q p) : target p := by
  have hn' : ((active T p).map Prod.fst).Nodup := hn.sublist (List.filter_sublist.map _)
  have inj : Set.InjOn Prod.fst (↑(active T p).toFinset : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    exact List.inj_on_of_nodup_map hn' (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) he
  have data : ∀ z ∈ (active T p).toFinset, z.1 ∈ moduli p ∧ z.1 ∣ z.2^2 + 1 := by
    intro z hz
    obtain ⟨ht, hl, hu⟩ := mem_active.mp (List.mem_toFinset.mp hz)
    obtain ⟨hprime, hmod, hroot⟩ := hs z ht
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hprime, hmod, hl, hu⟩, hroot⟩
  have he : moduli p = (active T p).toFinset.image Prod.fst := by
    ext m
    rw [mem_image]
    constructor
    · intro hm
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (hc m hm)
      obtain ⟨_, _, _, hl, hu⟩ := mem_filter.mp hm
      exact ⟨z, List.mem_toFinset.mpr (mem_active.mpr ⟨hz, hl, hu⟩), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact (data z hz).1
  have hd := List.Nodup.of_map Prod.fst hn'
  rw [target, sum_fibers, he, card_image_of_injOn inj, List.toFinset_card_of_nodup hd,
    sum_image inj]
  apply lt_of_le_of_lt _ h
  apply Nat.add_le_add_left
  rw [← List.sum_toFinset _ hd]
  exact sum_le_sum fun z hz => row_bound hp hQ z (data z hz).1 (data z hz).2

/- Root certificates and direct comparisons for the initial interval. -/
def roots : List (ℕ × ℕ) :=
  [(137, 37), (149, 44), (157, 28), (173, 80), (181, 19), (193, 81), (197, 14),
   (229, 107), (233, 89), (241, 64), (257, 16), (269, 82), (277, 60), (281, 53),
   (293, 138), (313, 25), (317, 114), (337, 148), (349, 136), (353, 42), (373, 104),
   (389, 115), (397, 63), (401, 20), (409, 143), (421, 29), (433, 179), (449, 67),
   (457, 109), (461, 48), (509, 208), (521, 235), (541, 52), (557, 118), (569, 86),
   (577, 24), (593, 77)]
def testPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def rough (n : ℕ) : Prop := ∀ q ∈ testPrimes, ¬ q ∣ n

instance (n : ℕ) : Decidable (rough n) := by unfold rough; infer_instance

lemma rough_of_prime {n : ℕ} (hp : n.Prime) (hl : 131 < n) : rough n := by
  have ht : ∀ q ∈ testPrimes, 2 ≤ q ∧ q ≤ 31 := by decide
  intro q hq hd
  obtain ⟨h1,h2⟩ := ht q hq
  have := (Nat.dvd_prime_two_le hp h1).mp hd
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma tables :
    (roots.map Prod.fst).Nodup ∧
    (∀ z ∈ roots, z.1.Prime ∧ z.1 % 4 = 1 ∧ z.1 ∣ z.2^2 + 1) ∧
    (∀ m : Fin 601, 131 < m.val → m.val % 4 = 1 → rough m.val →
      m.val ∈ roots.map Prod.fst) ∧
    (∀ q : Fin 35, q.val.Prime → q.val ∈ testPrimes) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma comparisons524 : ∀ i : Fin 100, rough (524+i.val) →
    compareRows roots testPrimes (524+i.val) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma comparisons624 : ∀ i : Fin 100, rough (624+i.val) →
    compareRows roots testPrimes (624+i.val) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma comparisons724 : ∀ i : Fin 100, rough (724+i.val) →
    compareRows roots testPrimes (724+i.val) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma comparisons824 : ∀ i : Fin 100, rough (824+i.val) →
    compareRows roots testPrimes (824+i.val) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma comparisons924 : ∀ i : Fin 100, rough (924+i.val) →
    compareRows roots testPrimes (924+i.val) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma comparisons1024 : ∀ i : Fin 100, rough (1024+i.val) →
    compareRows roots testPrimes (1024+i.val) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma comparisons1124 : ∀ i : Fin 77, rough (1124+i.val) →
    compareRows roots testPrimes (1124+i.val) := by
  decide +kernel

lemma comparisons {p : ℕ} (hl : 524 ≤ p) (hu : p ≤ 1200) (hp : rough p) :
    compareRows roots testPrimes p := by
  by_cases h524 : p < 624
  · have h := comparisons524 ⟨p-524, by omega⟩
    change rough (524+(p-524)) → compareRows roots testPrimes (524+(p-524)) at h
    rw [Nat.add_sub_of_le (by omega : 524 ≤ p)] at h
    exact h hp
  by_cases h624 : p < 724
  · have h := comparisons624 ⟨p-624, by omega⟩
    change rough (624+(p-624)) → compareRows roots testPrimes (624+(p-624)) at h
    rw [Nat.add_sub_of_le (by omega : 624 ≤ p)] at h
    exact h hp
  by_cases h724 : p < 824
  · have h := comparisons724 ⟨p-724, by omega⟩
    change rough (724+(p-724)) → compareRows roots testPrimes (724+(p-724)) at h
    rw [Nat.add_sub_of_le (by omega : 724 ≤ p)] at h
    exact h hp
  by_cases h824 : p < 924
  · have h := comparisons824 ⟨p-824, by omega⟩
    change rough (824+(p-824)) → compareRows roots testPrimes (824+(p-824)) at h
    rw [Nat.add_sub_of_le (by omega : 824 ≤ p)] at h
    exact h hp
  by_cases h924 : p < 1024
  · have h := comparisons924 ⟨p-924, by omega⟩
    change rough (924+(p-924)) → compareRows roots testPrimes (924+(p-924)) at h
    rw [Nat.add_sub_of_le (by omega : 924 ≤ p)] at h
    exact h hp
  by_cases h1024 : p < 1124
  · have h := comparisons1024 ⟨p-1024, by omega⟩
    change rough (1024+(p-1024)) → compareRows roots testPrimes (1024+(p-1024)) at h
    rw [Nat.add_sub_of_le (by omega : 1024 ≤ p)] at h
    exact h hp
  have h := comparisons1124 ⟨p-1124, by omega⟩
  change rough (1124+(p-1124)) → compareRows roots testPrimes (1124+(p-1124)) at h
  rw [Nat.add_sub_of_le (by omega : 1124 ≤ p)] at h
  exact h hp

lemma checked_to_1200 (p : ℕ) (hp : p.Prime) (hl : 524 ≤ p) (hu : p ≤ 1200) :
    target p := by
  obtain ⟨hn, hs, hc, hq⟩ := tables
  refine compareRows_sound hp ?_ hn hs ?_ (comparisons hl hu (rough_of_prime hp (by omega)))
  · intro q hprime hlt
    have h35 : q < 35 := by nlinarith
    exact hq ⟨q,h35⟩ hprime
  · intro m hm
    obtain ⟨_, hprime, hmod, hml, hmu⟩ := mem_filter.mp hm
    exact hc ⟨m, by omega⟩ (by change 131 < m; omega) hmod (rough_of_prime hprime (by change 131 < m; omega))

/- A large square divisor determines at most four residue classes. -/
lemma pair_data {p : ℕ} {x : ℕ × ℕ} (hx : x ∈ pairs p) :
    x.1.Prime ∧ p < 4*x.1 ∧ 2*x.1 < p ∧ x.2 < p ∧
    p^2+x.2^2 = 5*x.1*co p x ∧ 0 < co p x ∧ co p x < p := by
  obtain ⟨h, ha, hd⟩ := mem_filter.mp hx
  obtain ⟨hm, hap⟩ := mem_product.mp h
  obtain ⟨_, hm, _, hl, hu⟩ := mem_filter.mp hm
  obtain ⟨b, he, hb, hb'⟩ := cofactor_bounds hl hu ha hd
  unfold co
  rw [he, Nat.mul_div_cancel_left _ (by omega : 0 < 5*x.1)]
  exact ⟨hm, hl, hu, mem_range.mp hap, rfl, hb, hb'⟩

def slice (p q : ℕ) := (pairs p).filter fun x => q^2 ∣ co p x

lemma slice_unique {p q : ℕ} (hl : 524 ≤ p) (hq : q.Prime)
    {x y : ℕ × ℕ} (hx : x ∈ slice p q) (hy : y ∈ pairs p)
    (he : x.2 = y.2) : x = y := by
  obtain ⟨hx, hd⟩ := mem_filter.mp hx
  obtain ⟨hm, _, _, _, ex, hb, hb'⟩ := pair_data hx
  obtain ⟨hn, hln, _, _, ey, _⟩ := pair_data hy
  rw [he, ey] at ex
  have hny : y.1 ∣ 5*x.1*co p x := ex ▸ dvd_mul_of_dvd_left (dvd_mul_left y.1 5) _
  rcases hn.dvd_mul.mp hny with h | h
  · rcases hn.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 5) h
      omega
    · exact Prod.ext ((Nat.dvd_prime_two_le hm hn.two_le).mp h).symm he
  obtain ⟨k,hk⟩ := h
  have hk4 : k < 4 := Nat.lt_of_mul_lt_mul_left (show y.1*k < y.1*4 by omega)
  rw [hk] at hd
  have hqn : ¬ q ∣ y.1 := by
    intro h
    have hqy := (Nat.dvd_prime_two_le hn hq.two_le).mp h
    have hle := Nat.le_of_dvd (show 0 < y.1*k by omega) hd
    rw [hqy] at hle
    nlinarith
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk; omega
  have hkq := Nat.le_of_dvd hk0 (hq.prime.pow_dvd_of_dvd_mul_left 2 hqn hd)
  nlinarith [hq.two_le]

lemma root_sign {p q a b : ℕ} (hq : q.Prime)
    (ha : q ∣ p^2 + a^2) (hb : q ∣ p^2 + b^2) :
    (a : ZMod q) = b ∨ (a : ZMod q) = -b := by
  let _ : Fact q.Prime := ⟨hq⟩
  have ea := (ZMod.natCast_eq_zero_iff _ _).mpr ha
  have eb := (ZMod.natCast_eq_zero_iff _ _).mpr hb
  push_cast at ea eb
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel (ea.trans eb.symm))

def signBit (q t a : ℕ) : Bool := decide ((a : ZMod q) = t)

lemma signBit_eq {p q t a b : ℕ} (hq : q.Prime) (ht : q ∣ p^2 + t^2)
    (ha : q ∣ p^2 + a^2) (hb : q ∣ p^2 + b^2)
    (he : signBit q t a = signBit q t b) : a ≡ b [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have he' : ((a : ZMod q) = t) ↔ ((b : ZMod q) = t) := by
    simpa [signBit] using he
  by_cases h : (a : ZMod q) = t
  · exact h.trans (he'.mp h).symm
  exact ((root_sign hq ha ht).resolve_left h).trans
    ((root_sign hq hb ht).resolve_left (mt he'.mpr h)).symm

lemma lift_square {p q a b : ℕ} (k : ℕ) (hk : k ≠ 0) (hq : q.Prime)
    (hq2 : 2 < q) (hqp : ¬ q ∣ p)
    (ha : q^k ∣ p^2 + a^2) (hb : q^k ∣ p^2 + b^2)
    (he : a ≡ b [MOD q]) : a ≡ b [MOD q^k] := by
  have hqa : ¬ q ∣ a := by
    intro h
    have hd := (dvd_pow_self q hk).trans ha
    have hqp' := hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_left
      (dvd_pow h (by decide : 2 ≠ 0))).mpr hd)
    exact hqp hqp'
  have hcop : q.Coprime (a+b) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have hsum := ((he.symm.add_left a).dvd_iff dvd_rfl).mp h
    rw [← two_mul] at hsum
    exact hqa ((hq.dvd_mul.mp hsum).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) hq2))
  have hsq : a^2 ≡ b^2 [MOD q^k] := by
    apply (Nat.ModEq.refl (n := q^k) (p^2)).add_left_cancel
    exact (Nat.modEq_zero_iff_dvd.mpr ha).trans (Nat.modEq_zero_iff_dvd.mpr hb).symm
  apply Nat.ModEq.cancel_left_of_coprime (show (q^k).gcd (a+b) = 1 from hcop.pow_left k)
  rw [show (a+b)*a = a^2 + a*b by ring, show (a+b)*b = b^2 + a*b by ring]
  exact hsq.add_right _

lemma slice_data {p q : ℕ} {x : ℕ × ℕ} (hx : x ∈ slice p q) :
    x.2 < p ∧ q^2 < p ∧ 5 ∣ p^2+x.2^2 ∧ q ∣ p^2+x.2^2 ∧ q^2 ∣ p^2+x.2^2 := by
  obtain ⟨hx, hq⟩ := mem_filter.mp hx
  obtain ⟨_, _, _, ha, he, hb, hb'⟩ := pair_data hx
  have hd : q^2 ∣ p^2+x.2^2 := he.symm ▸ dvd_mul_of_dvd_right hq _
  have h5 : 5 ∣ p^2+x.2^2 := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right 5 _) _
  exact ⟨ha, (Nat.le_of_dvd hb hq).trans_lt hb', h5, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd, hd⟩

lemma slice_bound {p q : ℕ} (hp : p.Prime) (hl : 524 ≤ p) (hq : q.Prime) (h5 : 5 < q) :
    (slice p q).card ≤ 4 * (p / (5*q^2) + 1) := by
  by_cases hs : (slice p q).Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨t, ht⟩ := hs
  obtain ⟨_, hqp, ht5, htq, _⟩ := slice_data ht
  let f (x : ℕ × ℕ) := (signBit 5 t.2 x.2, signBit q t.2 x.2, x.2 / (5*q^2))
  let U := (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ range (p / (5*q^2) + 1)
  have hU : U.card = 4 * (p / (5*q^2) + 1) := by
    simp [U]; ring
  rw [← hU]
  apply card_le_card_of_injOn f
  · intro x hx
    have hsize := Nat.div_le_div_right (c := 5*q^2) (slice_data hx).1.le
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le hsize)⟩⟩
  intro x hx y hy he
  apply slice_unique hl hq hx (mem_filter.mp hy).1
  obtain ⟨_, _, hx5, hxq, hx2⟩ := slice_data hx
  obtain ⟨_, _, hy5, hyq, hy2⟩ := slice_data hy
  simp only [f, Prod.mk.injEq] at he
  have hp5 : Nat.Prime 5 := by decide
  have e5 := signBit_eq hp5 ht5 hx5 hy5 he.1
  have eq := signBit_eq hq htq hxq hyq he.2.1
  have e2 := lift_square 2 (by decide) hq (by omega)
    (fun h => (show q < p by nlinarith).ne ((Nat.dvd_prime_two_le hp hq.two_le).mp h)) hx2 hy2 eq
  have e := (Nat.modEq_and_modEq_iff_modEq_mul
    (((Nat.coprime_primes hp5 hq).mpr h5.ne).pow_right 2)).mp ⟨e5, e2⟩
  unfold Nat.ModEq at e
  have h := Nat.div_add_mod x.2 (5*q^2)
  rw [e, he.2.2, Nat.div_add_mod] at h
  exact h.symm

/- Separation of the square terms and summation using spacing modulo four. -/
lemma slice_split {p q : ℕ} (hp : p.Prime) (hl : 524 ≤ p) (hq : q.Prime)
    (hne : (slice p q).Nonempty) : q % 4 = 1 ∧ q^2 < p := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨_, hlt, _, hd, hd2⟩ := slice_data hx
  refine ⟨?_, hlt⟩
  rcases hq.eq_two_or_odd with h | h
  · subst q
    have odd := hp.eq_two_or_odd.resolve_left (by omega)
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd2
    have hno : ∀ u v : ZMod 4, u.val % 2 = 1 → u^2+v^2 ≠ 0 := by decide
    exfalso
    apply hno p x.2
    · rw [ZMod.val_natCast]; omega
    · simpa using h0
  · let _ : Fact q.Prime := ⟨hq⟩
    have hpq : (p : ZMod q) ≠ 0 := by
      intro he
      have hqp := (Nat.dvd_prime_two_le hp hq.two_le).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp he)
      nlinarith
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    have := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hpq
      (show (x.2 : ZMod q)^2 = -(p : ZMod q)^2 by linear_combination h0)
    omega

def splitSquares (p : ℕ) :=
  (range (p.sqrt+1)).filter fun q => q.Prime ∧ q % 4 = 1 ∧ q^2 < p

lemma square_hits {p : ℕ} (hp : p.Prime) (hl : 524 ≤ p) {x : ℕ × ℕ}
    (hx : x ∈ pairs p) :
    sqprimes (co p x) = (splitSquares p).filter fun q => q^2 ∣ co p x := by
  ext q
  constructor
  · intro hq
    obtain ⟨_, hq, hd⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := slice_split hp hl hq ⟨x, mem_filter.mpr ⟨hx, hd⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr h2.le)), hq, h1, h2⟩, hd⟩
  · intro hq
    obtain ⟨h, hd⟩ := mem_filter.mp hq
    have hb := (pair_data hx).2.2.2.2.2.1
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_sqrt'.mpr (Nat.le_of_dvd hb hd))), (mem_filter.mp h).2.1, hd⟩

def fifths (p : ℕ) := (pairs p).filter fun x => 5 ∣ co p x

lemma hits_formula {p : ℕ} (hp : p.Prime) (hl : 524 ≤ p) :
    ∑ x ∈ pairs p, hits p x = (fifths p).card +
      ∑ q ∈ splitSquares p, (slice p q).card := by
  simp only [hits, sum_add_distrib, fifths, slice, card_filter]
  congr 1
  rw [sum_comm (s := splitSquares p)]
  exact sum_congr rfl fun x hx => by rw [square_hits hp hl hx, card_filter]

lemma excess_estimate {p q : ℕ} (hp : p.Prime) (hl : 524 ≤ p) (hq : q.Prime) (h5 : 5 < q) :
    5*q^2*((slice p q).card - 4) ≤ 4*p := by
  have hb := slice_bound hp hl hq h5
  calc
    _ ≤ 5*q^2*(4*(p/(5*q^2))) := Nat.mul_le_mul_left _ (by omega)
    _ = 4*(p/(5*q^2)*(5*q^2)) := by ring
    _ ≤ 4*p := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self _ _)

lemma spaced_sum (p U : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) (t : ℕ) (htu : t ≤ U)
    (h : ∀ q ∈ S, q % 4 = 1 ∧ t+2 ≤ q ∧ q+2 ≤ U ∧ 5*q^2*f q ≤ 4*p) :
    5*t*U*(∑ q ∈ S, f q) + t*p ≤ U*p ∧ t + 4*S.card ≤ U := by
  induction S using Finset.induction_on_min generalizing t with
  | empty => simpa using And.intro (Nat.mul_le_mul_right p htu) htu
  | insert a S hmin ih =>
    have ha := h a (mem_insert_self _ _)
    obtain ⟨ha1, hta, hau, hf⟩ := ha
    have han : a ∉ S := fun ha' => (hmin a ha').false
    obtain ⟨hrec, hsize⟩ := ih (a+2) hau (by
      intro q hq
      obtain ⟨h1, _, h2, h3⟩ := h q (mem_insert_of_mem hq)
      have hlt := hmin q hq
      exact ⟨h1, by omega, h2, h3⟩)
    rw [sum_insert han, card_insert_of_notMem han]
    refine ⟨?_, by omega⟩
    have hstep : 5*t*(a+2)*f a + t*p ≤ (a+2)*p := by
      have hmul := Nat.mul_le_mul_right (f a)
        (show 5*t*(a+2) ≤ 5*a^2 by nlinarith)
      nlinarith [Nat.mul_le_mul_right p hta]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a+2 by omega)
    nlinarith only [Nat.mul_le_mul_left U hstep, Nat.mul_le_mul_left t hrec]

def largeSquares (p t : ℕ) := (splitSquares p).filter fun q => ¬ q < t+2

def smallHits (p t : ℕ) :=
  (fifths p).card + ∑ q ∈ splitSquares p with q < t+2, (slice p q).card

def high (p : ℕ) := p.sqrt+2

lemma tail_estimate {p t : ℕ} (hp : p.Prime) (hl : 524 ≤ p) (ht : 4 ≤ t) (htu : t ≤ high p) :
    5*t*high p*(∑ q ∈ largeSquares p t, (slice p q).card) + t*p ≤
      high p*p + 5*t*high p*(high p - t) := by
  let f (q : ℕ) := (slice p q).card - 4
  let S := largeSquares p t
  obtain ⟨h1,h2⟩ := spaced_sum p (high p) f S t htu (by
    intro q hq
    obtain ⟨h, hlo⟩ := mem_filter.mp hq
    obtain ⟨hsize, hprime, hmod, _⟩ := mem_filter.mp h
    have hqu := mem_range.mp hsize
    exact ⟨hmod, by omega, by unfold high; omega,
      excess_estimate hp hl hprime (by omega)⟩)
  have he : ∑ q ∈ S, (slice p q).card ≤ (∑ q ∈ S, f q) + (high p - t) := by
    calc
      _ ≤ ∑ q ∈ S, (f q + 4) := sum_le_sum fun q _ => by dsimp [f]; omega
      _ = (∑ q ∈ S, f q) + S.card * 4 := by simp [sum_add_distrib]
      _ ≤ _ := by omega
  have hmul := Nat.mul_le_mul_left (5*t*high p) he
  rw [Nat.mul_add] at hmul
  change 5*t*high p*(∑ q ∈ S, (slice p q).card) + t*p ≤ _
  omega

lemma sum_split {p : ℕ} (hp : p.Prime) (hl : 524 ≤ p) (t : ℕ) :
    ∑ x ∈ pairs p, hits p x =
      smallHits p t + ∑ q ∈ largeSquares p t, (slice p q).card := by
  rw [hits_formula hp hl, smallHits, largeSquares, add_assoc,
    Finset.sum_filter_add_sum_filter_not]

lemma target_of_smallHits {p t : ℕ} (hp : p.Prime) (hl : 524 ≤ p)
    (ht : 4 ≤ t) (htu : t ≤ high p)
    (h : 5*t*high p*(2 + smallHits p t + (high p - t)) + (high p - t)*p <
      5*t*high p*(moduli p).card) : target p := by
  have htail := tail_estimate hp hl ht htu
  rw [target, sum_split hp hl t]
  apply Nat.lt_of_mul_lt_mul_left (a := 5*t*high p)
  rw [Nat.sub_mul] at h
  simp only [Nat.mul_add] at h ⊢
  omega

/- Choice of cutoff relative to the actual cardinality of the prime set. -/
def cutoff (p : ℕ) := min (high p) (4 + 5*p / (moduli p).card)

lemma high_le {p : ℕ} (hl : 524 ≤ p) : 5*(high p)^2 ≤ 6*p ∧ 4 ≤ high p := by
  have h22 : 22 ≤ p.sqrt := Nat.le_sqrt'.mpr (by omega)
  unfold high
  exact ⟨by nlinarith [Nat.sqrt_le' p, Nat.mul_le_mul_left p.sqrt h22], by omega⟩

lemma cutoff_le {p : ℕ} (hl : 524 ≤ p) : 4 ≤ cutoff p ∧ cutoff p ≤ high p :=
  ⟨le_min (high_le hl).2 (Nat.le_add_right _ _), min_le_left _ _⟩

lemma budget {p U t N z : ℕ} (hu : 5*U^2 ≤ 6*p) (ht : 4 ≤ t) (htu : t ≤ U)
    (htn : t = U ∨ 5*p ≤ t*N)
    (hz : 5*t*U*z + t*p ≤ U*p + 5*t*U*(U-t)) : 10*z ≤ N := by
  have hpos : 0 < 5*t*U := by have : 0 < t := by omega
                              have : 0 < U := by omega
                              positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  rcases htn with rfl | h
  · rw [Nat.sub_self, mul_zero] at hz
    nlinarith only [hz, Nat.zero_le (5*t*t*N)]
  have he : 10*t*(U-t) ≤ 3*p := by
    rw [Nat.mul_sub_left_distrib]
    have := Nat.mul_le_mul_left (10*t) htu
    zify [this]
    nlinarith [sq_nonneg ((U : ℤ) - 2*t)]
  have h1 := Nat.mul_le_mul_left U he
  have h2 := Nat.mul_le_mul_left U h
  nlinarith only [hz, h1, h2, Nat.zero_le (t*p)]

lemma tail_tenth {p : ℕ} (hp : p.Prime) (hl : 524 ≤ p) (hn : 0 < (moduli p).card) :
    10*(∑ q ∈ largeSquares p (cutoff p), (slice p q).card) ≤ (moduli p).card := by
  obtain ⟨ht, htu⟩ := cutoff_le hl
  apply budget (high_le hl).1 ht htu _ (tail_estimate hp hl ht htu)
  unfold cutoff
  rcases min_choice (high p) (4+5*p/(moduli p).card) with h | h
  · exact Or.inl h
  · right
    rw [h]
    nlinarith [Nat.lt_mul_div_succ (5*p) hn]

lemma small_suffices {p : ℕ} (hp : p.Prime) (hl : 524 ≤ p)
    (h : 10*(2 + smallHits p (cutoff p)) < 9*(moduli p).card) :
    target p := by
  have ht := tail_tenth hp hl (by omega)
  rw [target, sum_split hp hl (cutoff p)]
  omega

lemma reduce_to_small
    (h : ∀ p : ℕ, p.Prime → 1200 < p →
      10*(2 + smallHits p (cutoff p)) < 9*(moduli p).card) : H2 := by
  refine target_iff.mpr fun p hp hl => ?_
  rcases le_or_gt p 1200 with h0 | h0
  · exact checked_to_1200 p hp hl h0
  · exact small_suffices hp hl (h p hp h0)

/- Change variables to roots of the fixed polynomial X² + 1. -/
def unitRoots (n : ℕ) := (range n).filter fun r => n ∣ r^2+1

def window (p d m : ℕ) :=
  (unitRoots (d*m)).filter fun r => p*r % (d*m) ≤ 2*m

def countRoots (p d : ℕ) := ∑ m ∈ moduli p, (window p d m).card

lemma root_translate {p n : ℕ} (hc : p.Coprime n) (r : ℕ) :
    n ∣ p^2 + (p*r % n)^2 ↔ n ∣ r^2+1 := by
  have h : p^2 + (p*r % n)^2 ≡ p^2 * (r^2+1) [MOD n] := by
    rw [show p^2*(r^2+1) = p^2+(p*r)^2 by ring]
    exact ((Nat.mod_modEq _ _).pow 2).add_left _
  rw [h.dvd_iff dvd_rfl]
  exact (hc.symm.pow_right 2).dvd_mul_left

lemma mul_perm {p n : ℕ} (hc : p.Coprime n) (hn : 1 < n) {a : ℕ} (ha : a < n) :
    ∃ r < n, p*r % n = a := by
  obtain ⟨s, _, hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hn
  have h1 : p*s ≡ 1 [MOD n] := hs.trans (Nat.mod_eq_of_lt hn).symm
  refine ⟨s*a % n, Nat.mod_lt _ (by omega), ?_⟩
  have he : p*(s*a % n) ≡ a [MOD n] := calc
    _ ≡ p*(s*a) [MOD n] := (Nat.mod_modEq _ _).mul_left _
    _ = p*s*a := (mul_assoc _ _ _).symm
    _ ≡ 1*a [MOD n] := h1.mul_right _
    _ = a := one_mul _
  exact Eq.trans he (Nat.mod_eq_of_lt ha)

lemma window_card {p m k : ℕ} (hp : p.Prime) (hl : 524 ≤ p)
    (hm : m ∈ moduli p) (hk : 0 < k) (hkp : k < p) :
    (window p (5*k) m).card = ((fiber p m).filter fun a => k ∣ co p (m,a)).card := by
  obtain ⟨_, hprime, _, _, hu⟩ := mem_filter.mp hm
  let n := 5*k*m
  have hbig : 2*m < n := by
    have := hprime.pos
    unfold n
    nlinarith
  have hn : 1 < n := by have := hprime.two_le; omega
  have hc : p.Coprime n := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr
      ⟨hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
       hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkp)⟩,
     (Nat.coprime_primes hp hprime).mpr (by omega)⟩
  have he : n = 5*m*k := by dsimp [n]; ring
  apply card_bij (fun r _ => p*r % n)
  · intro r hr
    obtain ⟨hr, ha⟩ := mem_filter.mp hr
    have hd := (root_translate hc r).mpr (mem_filter.mp hr).2
    have hd' : 5*m*k ∣ p^2 + (p*r%n)^2 := he ▸ hd
    have h0 := (dvd_mul_right (5*m) k).trans hd'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (ha.trans_lt hu), ha, h0⟩,
      (Nat.dvd_div_iff_mul_dvd h0).mpr hd'⟩
  · intro r hr s hs h
    exact (Nat.ModEq.cancel_left_of_coprime hc.symm (show p*r ≡ p*s [MOD n] from h)
      ).eq_of_lt_of_lt (mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1)
        (mem_range.mp (mem_filter.mp (mem_filter.mp hs).1).1)
  intro a ha
  obtain ⟨ha, hk'⟩ := mem_filter.mp ha
  obtain ⟨_, ha, hd⟩ := mem_filter.mp ha
  obtain ⟨r, hr, heq⟩ := mul_perm hc hn (ha.trans_lt hbig)
  refine ⟨r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hr, ?_⟩, ?_⟩, heq⟩
  · apply (root_translate hc r).mp
    rw [heq, he]
    exact (Nat.dvd_div_iff_mul_dvd hd).mp hk'
  · exact heq.trans_le ha

lemma countRoots_card {p k : ℕ} (hp : p.Prime) (hl : 524 ≤ p) (hk : 0 < k) (hkp : k < p) :
    countRoots p (5*k) = ((pairs p).filter fun x => k ∣ co p x).card := by
  rw [countRoots, card_filter, sum_fibers]
  refine sum_congr rfl fun m hm => ?_
  rw [window_card hp hl hm hk hkp, card_filter]

def lessPrimes (p : ℕ) := (splitSquares p).filter fun q => q < cutoff p + 2
def minorPrimes (p : ℕ) := (lessPrimes p).erase 5

lemma five_mem {p : ℕ} (hl : 524 ≤ p) : 5 ∈ lessPrimes p := by
  have ht := (cutoff_le hl).1
  have hsq : 5 ≤ p.sqrt := Nat.le_sqrt'.mpr (by omega)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), by decide, by decide,
    by omega⟩, by omega⟩

lemma window_formula {p : ℕ} (hp : p.Prime) (hl : 524 ≤ p) :
    smallHits p (cutoff p) = countRoots p 25 + countRoots p 125 +
      ∑ q ∈ minorPrimes p, countRoots p (5*q^2) := by
  have he : smallHits p (cutoff p) = (fifths p).card +
      ((slice p 5).card + ∑ q ∈ minorPrimes p, (slice p q).card) :=
    congrArg ((fifths p).card + ·)
      (add_sum_erase (lessPrimes p) (fun q => (slice p q).card) (five_mem hl)).symm
  rw [he, ← add_assoc]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) (sum_congr rfl ?_)
  · exact (countRoots_card hp hl (by decide : 0 < 5) (by omega)).symm
  · exact (countRoots_card hp hl (by decide : 0 < 5^2) (by omega)).symm
  intro q hq
  obtain ⟨_, hq, _, hlt⟩ := mem_filter.mp (mem_filter.mp (mem_erase.mp hq).2).1
  exact (countRoots_card hp hl (pow_pos hq.pos 2) hlt).symm

/- Root counts for prime powers and products. -/
lemma reduce_root {a b r : ℕ} (ha : 0 < a) (hab : a ∣ b) (hr : r ∈ unitRoots b) :
    r%a ∈ unitRoots a := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha), ?_⟩
  exact (((Nat.mod_modEq r a).pow 2 |>.add_right 1).dvd_iff dvd_rfl).mpr
    (hab.trans (mem_filter.mp hr).2)

lemma roots_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    (unitRoots (a*b)).card ≤ (unitRoots a).card * (unitRoots b).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun r => (r%a,r%b))
  · intro r hr
    exact mem_product.mpr ⟨reduce_root ha (dvd_mul_right a b) hr,
      reduce_root hb (dvd_mul_left b a) hr⟩
  intro x hx y hy he
  have hxy := (Nat.modEq_and_modEq_iff_modEq_mul hc (a := x) (b := y)).mp
    (Prod.mk.inj he)
  exact hxy.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)

lemma roots_prime_power {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (k : ℕ) (hk : k ≠ 0) :
    (unitRoots (q^k)).card ≤ 2 := by
  by_cases h : (unitRoots (q^k)).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨t,ht⟩ := h
  have hd {r : ℕ} (hr : r ∈ unitRoots (q^k)) : q^k ∣ 1^2+r^2 := by
    simpa [add_comm] using (mem_filter.mp hr).2
  have hd' {r : ℕ} (hr : r ∈ unitRoots (q^k)) : q ∣ 1^2+r^2 :=
    (dvd_pow_self q hk).trans (hd hr)
  rw [show 2 = (univ : Finset Bool).card by decide]
  apply card_le_card_of_injOn (signBit q t) (fun _ _ => mem_univ _)
  intro x hx y hy he
  have eq := signBit_eq hq (hd' ht) (hd' hx) (hd' hy) he
  exact (lift_square k hk hq hq2 hq.not_dvd_one (hd hx) (hd hy) eq).eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)

lemma roots_prime {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    (unitRoots q).card ≤ 2 := by
  simpa using roots_prime_power hq hq2 1 (by decide)

lemma minor_data {p q : ℕ} (hq : q ∈ minorPrimes p) :
    q.Prime ∧ q % 4 = 1 ∧ 13 ≤ q ∧ q^2 < p := by
  obtain ⟨hne, hmem⟩ := mem_erase.mp hq
  obtain ⟨_, hprime, hmod, hlt⟩ := mem_filter.mp (mem_filter.mp hmem).1
  refine ⟨hprime, hmod, ?_, hlt⟩
  by_contra! h
  have ht : ∀ n : Fin 13, n.val.Prime → n.val % 4 = 1 → n.val = 5 := by decide
  exact hne (ht ⟨q,h⟩ hprime hmod)

lemma roots_five {p m : ℕ} (hl : 524 ≤ p) (hm : m ∈ moduli p) (k : ℕ) (hk : k ≠ 0) :
    (unitRoots (5^k*m)).card ≤ 4 := by
  obtain ⟨_, hprime, _, hml, _⟩ := mem_filter.mp hm
  have h5 : Nat.Prime 5 := by decide
  have hc : (5^k).Coprime m := ((Nat.coprime_primes h5 hprime).mpr (by omega)).pow_left _
  exact (roots_product (by positivity) hprime.pos hc).trans
    (Nat.mul_le_mul (roots_prime_power h5 (by decide) k hk) (roots_prime hprime (by omega)))

lemma roots_minor {p m q : ℕ} (hl : 524 ≤ p) (hm : m ∈ moduli p) (hq : q ∈ minorPrimes p) :
    (unitRoots (5*q^2*m)).card ≤ 8 := by
  obtain ⟨_, hprime, _, hml, _⟩ := mem_filter.mp hm
  obtain ⟨hqp, _, h13, hlt⟩ := minor_data hq
  have h5 : Nat.Prime 5 := by decide
  have hqm : q ≠ m := by nlinarith
  have hc : (5*q^2).Coprime m := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes h5 hprime).mpr (by omega),
      ((Nat.coprime_primes hqp hprime).mpr hqm).pow_left _⟩
  have hc' : Nat.Coprime 5 (q^2) := ((Nat.coprime_primes h5 hqp).mpr (by omega)).pow_right _
  have hr : (unitRoots (5*q^2)).card ≤ 4 :=
    (roots_product (by decide) (by positivity) hc').trans
      (Nat.mul_le_mul (roots_prime h5 (by decide))
        (roots_prime_power hqp (by omega) 2 (by decide)))
  exact (roots_product (by positivity) hprime.pos hc).trans
    (Nat.mul_le_mul hr (roots_prime hprime (by omega)))

/- The uniform contribution is at most 46 percent of the prime count. -/
lemma reciprocal_bound (S : Finset ℕ) (t : ℕ) (ht : 0 < t)
    (h : ∀ q ∈ S, q % 4 = 1 ∧ t+2 ≤ q) :
    ∑ q ∈ S, (4:ℚ)/(q:ℚ)^2 ≤ 1/(t:ℚ) := by
  induction S using Finset.induction_on_min generalizing t with
  | empty => simp
  | insert a S hmin ih =>
    obtain ⟨ha1, hta⟩ := h a (mem_insert_self _ _)
    have hn : a ∉ S := fun ha => (hmin a ha).false
    have hi := ih (a+2) (by omega) (by
      intro q hq
      obtain ⟨h1, _⟩ := h q (mem_insert_of_mem hq)
      have := hmin q hq
      exact ⟨h1, by omega⟩)
    rw [sum_insert hn]
    apply (add_le_add_right hi _).trans
    have hx : (t : ℚ) + 2 ≤ a := by exact_mod_cast hta
    have ha : 0 < (a : ℚ) := by linarith
    have ht' : 0 < (t : ℚ) := by exact_mod_cast ht
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ 4*((a : ℚ)+2) + a^2 by positivity)]

def expected (p d : ℕ) : ℚ :=
  ∑ m ∈ moduli p, (2:ℚ)*(unitRoots (d*m)).card / d

lemma expected_bound {p d k : ℕ} (h : ∀ m ∈ moduli p, (unitRoots (d*m)).card ≤ k) :
    expected p d ≤ ((moduli p).card : ℚ) * (2*k/d) := by
  unfold expected
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply sum_le_sum
  intro m hm
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h m hm) (by norm_num)) (by positivity)

lemma expected_five {p : ℕ} (hl : 524 ≤ p) :
    expected p 25 + expected p 125 ≤ ((moduli p).card : ℚ) * (48/125) := by
  have h1 := expected_bound (p := p) (d := 25) (k := 4) fun _ hm =>
    roots_five hl hm 2 (by decide)
  have h2 := expected_bound (p := p) (d := 125) (k := 4) fun _ hm =>
    roots_five hl hm 3 (by decide)
  norm_num at h1 h2
  linarith

lemma expected_minor {p : ℕ} (hl : 524 ≤ p) :
    ∑ q ∈ minorPrimes p, expected p (5*q^2) ≤ ((moduli p).card : ℚ) * (4/55) := by
  have hs := reciprocal_bound (minorPrimes p) 11 (by decide)
    (fun _ hq => ⟨(minor_data hq).2.1, (minor_data hq).2.2.1⟩)
  let N : ℚ := (moduli p).card
  have hN : 0 ≤ N := by dsimp [N]; positivity
  calc
    _ ≤ ∑ q ∈ minorPrimes p, (N * (4/5)) * (4/(q:ℚ)^2) := by
      apply sum_le_sum
      intro q hq
      apply (expected_bound (fun _ hm => roots_minor hl hm hq)).trans
      dsimp [N]
      push_cast
      apply le_of_eq
      ring
    _ = N * (4/5) * ∑ q ∈ minorPrimes p, (4/(q:ℚ)^2) := (Finset.mul_sum _ _ _).symm
    _ ≤ N * (4/5) * (1/(11:ℕ)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by dsimp [N]; norm_num; ring

def totalMean (p : ℕ) : ℚ :=
  expected p 25 + expected p 125 + ∑ q ∈ minorPrimes p, expected p (5*q^2)

lemma mean_bound {p : ℕ} (hl : 524 ≤ p) :
    totalMean p ≤ 46/100 * (moduli p).card := by
  unfold totalMean
  linarith [expected_five hl, expected_minor hl, Nat.cast_nonneg (α := ℚ) (moduli p).card]

def deviation (p d : ℕ) : ℚ := countRoots p d - expected p d

def excess (p : ℕ) : ℚ :=
  deviation p 25 + deviation p 125 + ∑ q ∈ minorPrimes p, deviation p (5*q^2)

lemma small_decomp {p : ℕ} (hp : p.Prime) (hl : 524 ≤ p) :
    (smallHits p (cutoff p) : ℚ) = totalMean p + excess p := by
  rw [window_formula hp hl]
  unfold totalMean excess deviation
  rw [sum_sub_distrib]
  push_cast
  ring

theorem of_excess (h : ∀ p : ℕ, p.Prime → 1200 < p →
    2 + excess p < 44/100 * (moduli p).card) : H2 := by
  apply reduce_to_small
  intro p hp hl
  have hlo : 524 ≤ p := by omega
  have hgoal : (10:ℚ) * (2 + smallHits p (cutoff p)) < 9 * (moduli p).card := by
    rw [small_decomp hp hlo]
    linarith [h p hp hl, mean_bound hlo]
  exact_mod_cast hgoal

/- Additive characters give an exact expression for the discrepancy. -/
lemma root_coprime {n r : ℕ} (hr : r ∈ unitRoots n) : r.Coprime n := by
  have h : (r^2).Coprime (r^2+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact (h.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0))).of_dvd_right (mem_filter.mp hr).2

lemma root_nonzero {n r p : ℕ} (hn : 1 < n) (hc : p.Coprime n) (hr : r ∈ unitRoots n) :
    1 ≤ p*r % n := by
  by_contra! h
  have hd : n ∣ p*r := Nat.dvd_of_mod_eq_zero (by omega)
  have he : n.Coprime (p*r) := (hc.mul_left (root_coprime hr)).symm
  have hh : n ∣ 1 := he.dvd_of_dvd_mul_left (by simpa using hd)
  exact hn.not_ge (Nat.le_of_dvd (by decide) hh)

lemma residue_count {n r B : ℕ} (hn : 1 < n) (hb : B < n) (hr : r ∈ unitRoots n) :
    ((range n).filter fun y => y*r % n ∈ Icc 1 B).card = B := by
  have hc := root_coprime hr
  have hcard : (Icc 1 B).card = B := by simp
  refine Eq.trans ?_ hcard
  apply card_bij (fun y _ => y*r%n)
  · exact fun _ hy => (mem_filter.mp hy).2
  · intro x hx y hy he
    rw [mul_comm x, mul_comm y] at he
    exact (Nat.ModEq.cancel_left_of_coprime hc.symm
      (show r*x ≡ r*y [MOD n] from he)).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  intro a ha
  obtain ⟨y,hy,he⟩ := mul_perm hc hn ((mem_Icc.mp ha).2.trans_lt hb)
  rw [mul_comm] at he
  exact ⟨y, mem_filter.mpr ⟨mem_range.mpr hy, he.symm ▸ ha⟩, he⟩

noncomputable def mode (n : ℕ) [NeZero n] (p B : ℕ) (h : ZMod n) : ℂ :=
  (∑ r ∈ unitRoots n, ZMod.stdAddChar (h * ((p*r : ℕ) : ZMod n))) *
  (∑ a ∈ Icc 1 B, ZMod.stdAddChar (h * -(a : ZMod n)))

lemma mode_zero (n : ℕ) [NeZero n] (p B : ℕ) :
    mode n p B 0 = (unitRoots n).card * (B:ℂ) := by
  simp [mode, AddChar.map_zero_eq_one]

lemma orthogonal {n : ℕ} [NeZero n] (u : ℕ) {a : ℕ} (ha : a < n) :
    (∑ h : ZMod n, ZMod.stdAddChar (h * ((u : ZMod n) - (a : ZMod n)))) =
      if u % n = a then (n:ℂ) else 0 := by
  have he : (u : ZMod n) - (a : ZMod n) = 0 ↔ u % n = a := by
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt ha]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  by_cases h : u % n = a <;> simp [he, h]

lemma sum_modes {n : ℕ} [NeZero n] {p B : ℕ} (hb : B < n) :
    ∑ h : ZMod n, mode n p B h =
      (((unitRoots n).filter fun r => p*r % n ∈ Icc 1 B).card : ℂ) * n := by
  simp only [mode, sum_mul]
  simp only [mul_sum, ← AddChar.map_add_eq_mul, ← mul_add, ← sub_eq_add_neg]
  rw [sum_comm, card_filter, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  calc
    _ = ∑ a ∈ Icc 1 B, if p*r % n = a then (n : ℂ) else 0 :=
      sum_congr rfl fun a ha => orthogonal (p*r) ((mem_Icc.mp ha).2.trans_lt hb)
    _ = _ := by
      rw [sum_ite_eq]
      split <;> simp

noncomputable def remainder (n p B : ℕ) : ℂ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    (∑ h ∈ (univ : Finset (ZMod n)).erase 0, mode n p B h) / n

lemma remainder_eq {n p B : ℕ} (hn : 1 < n) (hc : p.Coprime n) (hb : B < n) :
    remainder n p B =
      (((unitRoots n).filter fun r => p*r % n ≤ B).card : ℂ) -
        (unitRoots n).card * (B:ℂ) / n := by
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn0⟩
  have he : ((unitRoots n).filter fun r => p*r%n ∈ Icc 1 B) =
      (unitRoots n).filter fun r => p*r%n ≤ B := by
    apply filter_congr
    intro r hr
    exact mem_Icc.trans (and_iff_right (root_nonzero hn hc hr))
  unfold remainder
  rw [dif_neg hn0]
  rw [sum_erase_eq_sub (mem_univ _), mode_zero, sum_modes hb, he, sub_div,
    mul_div_cancel_right₀ _ (by exact_mod_cast hn0 : (n:ℂ) ≠ 0)]

noncomputable def bandSum (p d : ℕ) : ℂ :=
  ∑ m ∈ moduli p, remainder (d*m) p (2*m)

lemma bandSum_eq {p d : ℕ} (hp : p.Prime) (hd : 2 < d) (hpd : p.Coprime d) :
    bandSum p d = (deviation p d : ℂ) := by
  unfold bandSum deviation countRoots expected
  push_cast
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  obtain ⟨_, hprime, _, _, hlt⟩ := mem_filter.mp hm
  have hm0 := hprime.pos
  have hd0 : 0 < d := by omega
  have hbig := Nat.mul_lt_mul_of_pos_right hd hm0
  have hc : p.Coprime (d*m) := Nat.coprime_mul_iff_right.mpr
    ⟨hpd, (Nat.coprime_primes hp hprime).mpr (by omega)⟩
  rw [remainder_eq (by omega) hc hbig]
  unfold window
  push_cast
  congr 1
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  field_simp

noncomputable def spectrum (p : ℕ) : ℂ :=
  bandSum p 25 + bandSum p 125 + ∑ q ∈ minorPrimes p, bandSum p (5*q^2)

lemma spectrum_eq {p : ℕ} (hp : p.Prime) (hl : 524 ≤ p) :
    spectrum p = (excess p : ℂ) := by
  have h5 : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h25 : p.Coprime 25 := h5.pow_right 2
  have h125 : p.Coprime 125 := h5.pow_right 3
  unfold spectrum excess
  rw [bandSum_eq hp (by decide) h25, bandSum_eq hp (by decide) h125,
    Rat.cast_add, Rat.cast_add, Rat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro q hq
  obtain ⟨hprime, _, hlo, hq2⟩ := minor_data hq
  apply bandSum_eq hp (by nlinarith)
  exact Nat.coprime_mul_iff_right.mpr
    ⟨h5, hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by positivity) hq2)⟩

theorem of_spectrum (h : ∀ p : ℕ, p.Prime → 1200 < p →
    2 + (spectrum p).re < 44/100 * (moduli p).card) : H2 := by
  apply of_excess
  intro p hp hl
  have h' := h p hp hl
  rw [spectrum_eq hp (by omega), Complex.ratCast_re] at h'
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact h'

/- Average translated intervals to obtain two geometric factors. -/
def shiftedCount (n p B j : ℕ) :=
  ((unitRoots n).filter fun r => (p*r+j)%n ∈ Icc 1 B).card

noncomputable def smoothMode (n : ℕ) [NeZero n] (p B L : ℕ) (h : ZMod n) : ℂ :=
  (∑ j ∈ range L, ZMod.stdAddChar (h * (j : ZMod n))) * mode n p B h

lemma shift_sum {n : ℕ} [NeZero n] {p B : ℕ} (hb : B < n) (j : ℕ) :
    (∑ h : ZMod n, ZMod.stdAddChar (h * (j : ZMod n)) * mode n p B h) =
      (shiftedCount n p B j : ℂ) * n := by
  simp only [mode, sum_mul]
  simp only [mul_sum, ← AddChar.map_add_eq_mul, ← mul_add]
  rw [sum_comm, shiftedCount, card_filter, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  calc
    _ = ∑ a ∈ Icc 1 B, if (p*r+j) % n = a then (n : ℂ) else 0 := by
      refine sum_congr rfl fun a ha => ?_
      have he : (j : ZMod n) + (↑(p*r : ℕ) + - (a : ZMod n)) =
          ((p*r+j : ℕ) : ZMod n) - (a : ZMod n) := by push_cast; ring
      rw [he]
      exact orthogonal _ ((mem_Icc.mp ha).2.trans_lt hb)
    _ = _ := by rw [sum_ite_eq]; split <;> simp

lemma smooth_sum {n : ℕ} [NeZero n] {p B L : ℕ} (hb : B < n) :
    (∑ h : ZMod n, smoothMode n p B L h) =
      ((∑ j ∈ range L, shiftedCount n p B j : ℕ) : ℂ) * n := by
  simp only [smoothMode, sum_mul, Nat.cast_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => shift_sum hb j

lemma smooth_zero {n : ℕ} [NeZero n] (p B L : ℕ) :
    smoothMode n p B L 0 = (L:ℂ)*((unitRoots n).card*(B:ℂ)) := by
  simp [smoothMode, mode_zero, AddChar.map_zero_eq_one]

noncomputable def smoothError (n p B L : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    (∑ h ∈ (univ : Finset (ZMod n)).erase 0, smoothMode n p B L h).re / (n*L : ℝ)

lemma smooth_identity {n p B L : ℕ} (hb : B < n) (hl : 0 < L) :
    smoothError n p B L =
      ((∑ j ∈ range L, shiftedCount n p B j : ℕ) : ℝ) / L -
      ((unitRoots n).card : ℝ) * B / n := by
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn0⟩
  unfold smoothError
  rw [dif_neg hn0, sum_erase_eq_sub (mem_univ _), smooth_sum hb, smooth_zero]
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, mul_zero, sub_zero]
  have hn : 0 < n := by omega
  field_simp

lemma shift_upper {p d m : ℕ} (hd : 3 ≤ d) (hm : 0 < m) (hc : p.Coprime (d*m))
    {j : ℕ} (hj : j ≤ m/12) :
    (window p d m).card ≤ shiftedCount (d*m) p (2*m + m/12) j := by
  have hdm : 3*m ≤ d*m := Nat.mul_le_mul_right m hd
  apply card_le_card
  intro r hr
  obtain ⟨hr, hsmall⟩ := mem_filter.mp hr
  have hpos := root_nonzero (by omega : 1 < d*m) hc hr
  refine mem_filter.mpr ⟨hr, mem_Icc.mpr ?_⟩
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show p*r%(d*m)+j < d*m by omega)]
  omega

lemma smooth_upper {p d m : ℕ} (hd : 3 ≤ d) (hm : 0 < m) (hc : p.Coprime (d*m)) :
    ((window p d m).card : ℝ) ≤
      25/24 * (2 * ((unitRoots (d*m)).card:ℝ) / d) +
        smoothError (d*m) p (2*m + m/12) (m/12+1) := by
  have hdm : 3*m ≤ d*m := Nat.mul_le_mul_right m hd
  rw [smooth_identity (by omega) (by omega)]
  let L := m/12+1
  have hs : (window p d m).card * L ≤ ∑ j ∈ range L, shiftedCount (d*m) p (2*m + m/12) j := by
    rw [mul_comm, ← card_range L, ← Nat.nsmul_eq_mul, ← sum_const, card_range]
    apply sum_le_sum
    intro j hj
    exact shift_upper hd hm hc (Nat.le_of_lt_succ (mem_range.mp hj))
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.succ_pos _
  have h1 := (le_div_iff₀ hL).mpr (show ((window p d m).card:ℝ) * L ≤
      ((∑ j ∈ range L, shiftedCount (d*m) p (2*m + m/12) j : ℕ) : ℝ) by exact_mod_cast hs)
  have h2 : ((unitRoots (d*m)).card : ℝ) * ↑(2*m + m/12) / ↑(d*m) ≤
      25/24 * (2 * ((unitRoots (d*m)).card:ℝ) / d) := by
    have hd0 : 0 < d := by omega
    have hB : 12 * (↑(2*m+m/12 : ℕ) : ℝ) ≤ 25*m := by exact_mod_cast (by omega : 12*(2*m+m/12) ≤ 25*m)
    rw [Nat.cast_mul]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) (unitRoots (d*m)).card)]
  dsimp [L] at h1
  linarith

noncomputable def smoothBand (p d : ℕ) : ℝ :=
  ∑ m ∈ moduli p, smoothError (d*m) p (2*m + m/12) (m/12+1)

noncomputable def smoothSpectrum (p : ℕ) : ℝ :=
  smoothBand p 25 + smoothBand p 125 + ∑ q ∈ minorPrimes p, smoothBand p (5*q^2)

lemma smooth_band_bound {p d : ℕ} (hp : p.Prime) (hd : 3 ≤ d) (hpd : p.Coprime d) :
    (countRoots p d : ℝ) ≤ 25/24*(expected p d : ℝ) + smoothBand p d := by
  unfold countRoots expected smoothBand
  push_cast
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  obtain ⟨_, hprime, _, _, hlt⟩ := mem_filter.mp hm
  exact smooth_upper hd hprime.pos (Nat.coprime_mul_iff_right.mpr
    ⟨hpd, (Nat.coprime_primes hp hprime).mpr (by omega)⟩)

lemma smoothed_count {p : ℕ} (hp : p.Prime) (hl : 524 ≤ p) :
    (smallHits p (cutoff p) : ℝ) ≤ 25/24 * (totalMean p : ℝ) + smoothSpectrum p := by
  have h5 : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h25 : p.Coprime 25 := h5.pow_right 2
  have h125 : p.Coprime 125 := h5.pow_right 3
  have hsum : ∑ q ∈ minorPrimes p, (countRoots p (5*q^2) : ℝ) ≤
      ∑ q ∈ minorPrimes p, (25/24 * (expected p (5*q^2) : ℝ) + smoothBand p (5*q^2)) := by
    apply sum_le_sum
    intro q hq
    obtain ⟨_, _, hlo, hq2⟩ := minor_data hq
    exact smooth_band_bound hp (by nlinarith) (Nat.coprime_mul_iff_right.mpr
      ⟨h5, hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by positivity) hq2)⟩)
  rw [sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [window_formula hp hl, totalMean, smoothSpectrum]
  push_cast
  linarith only [smooth_band_bound hp (by decide) h25, smooth_band_bound hp (by decide) h125, hsum]

theorem of_smoothed (h : ∀ p : ℕ, p.Prime → 1200 < p →
    2 + smoothSpectrum p < 42/100 * (moduli p).card) : H2 := by
  apply reduce_to_small
  intro p hp hl
  have hlo : 524 ≤ p := by omega
  have hmean := (Rat.cast_le (K := ℝ)).mpr (mean_bound hlo)
  push_cast at hmean
  have hgoal : (10:ℝ) * (2 + smallHits p (cutoff p)) < 9 * (moduli p).card := by
    linarith [h p hp hl, smoothed_count hp hlo, Nat.cast_nonneg (α := ℝ) (moduli p).card]
  exact_mod_cast hgoal

/- The two geometric sums give inverse square decay. -/
lemma range_geometric {n : ℕ} [NeZero n] (h : ZMod n) (L : ℕ) :
    ‖∑ j ∈ range L, ZMod.stdAddChar (h * (j : ZMod n))‖ * ‖ZMod.stdAddChar h - 1‖ ≤ 2 := by
  have e (j : ℕ) : ZMod.stdAddChar (h * (j : ZMod n)) = (ZMod.stdAddChar h)^j := by
    rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp_rw [e]
  rw [← norm_mul, geom_sum_mul]
  apply (norm_sub_le _ _).trans
  simp [norm_pow]
  norm_num

lemma negative_geometric {n : ℕ} [NeZero n] (h : ZMod n) (B : ℕ) :
    ‖∑ j ∈ Icc 1 B, ZMod.stdAddChar (h * -(j : ZMod n))‖ * ‖ZMod.stdAddChar h - 1‖ ≤ 2 := by
  have hI : Icc 1 B = Ico 1 (B+1) := by ext; simp
  have e (j : ℕ) : ZMod.stdAddChar (h * -(↑(1+j : ℕ) : ZMod n)) =
      ZMod.stdAddChar (-h) * ZMod.stdAddChar ((-h) * (j : ZMod n)) := by
    rw [← AddChar.map_add_eq_mul]
    push_cast
    congr 1
    ring
  rw [hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp_rw [e]
  rw [← mul_sum, norm_mul, AddChar.norm_apply, one_mul]
  have he : ‖ZMod.stdAddChar h - 1‖ = ‖ZMod.stdAddChar (-h) - 1‖ := by
    calc
      _ = ‖(ZMod.stdAddChar h - 1) * ZMod.stdAddChar (-h)‖ := by
        rw [norm_mul, AddChar.norm_apply, mul_one]
      _ = _ := by rw [sub_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one, one_mul, norm_sub_rev]
  rw [he]
  exact range_geometric (-h) B

lemma smooth_mode_weight {n : ℕ} [NeZero n] (h : ZMod n) (p B L : ℕ) :
    ‖smoothMode n p B L h‖ * ‖ZMod.stdAddChar h - 1‖^2 ≤ 4 * (unitRoots n).card := by
  let A := ∑ j ∈ range L, ZMod.stdAddChar (h * (j : ZMod n))
  let R := ∑ r ∈ unitRoots n, ZMod.stdAddChar (h * ((p*r : ℕ) : ZMod n))
  let C := ∑ a ∈ Icc 1 B, ZMod.stdAddChar (h * -(a : ZMod n))
  let z := ‖ZMod.stdAddChar h - 1‖
  have hR : ‖R‖ ≤ (unitRoots n).card := by
    apply (norm_sum_le _ _).trans
    simp
  change ‖A * (R * C)‖ * z^2 ≤ _
  rw [norm_mul, norm_mul, show ‖A‖ * (‖R‖ * ‖C‖) * z^2 =
    (‖A‖*z)*(‖C‖*z)*‖R‖ by ring]
  have ha : ‖A‖*z ≤ 2 := range_geometric h L
  have hc : ‖C‖*z ≤ 2 := negative_geometric h B
  have hz : 0 ≤ z := norm_nonneg _
  rw [show (4:ℝ) = 2*2 by norm_num]
  gcongr

def freq {n : ℕ} (h : ZMod n) := min h.val (n-h.val)

lemma chord {n : ℕ} [NeZero n] (h : ZMod n) :
    4 * (freq h : ℝ) / n ≤ ‖ZMod.stdAddChar h - 1‖ := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hx : (h.val:ℝ) < n := by exact_mod_cast h.val_lt
  let y := Real.pi * h.val / n
  have harg : ZMod.stdAddChar h = Complex.exp (Complex.I * ↑(2*y)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    dsimp [y]
    push_cast
    congr 1
    ring
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  let u := Real.pi * freq h / n
  have hu : u ≤ Real.pi / 2 := by
    dsimp [u]
    have hv : 2 * (freq h : ℝ) ≤ n := by
      exact_mod_cast (show 2 * freq h ≤ n by unfold freq; omega)
    rw [div_le_iff₀ hn]
    nlinarith only [mul_le_mul_of_nonneg_left hv Real.pi_pos.le]
  have hsin : Real.sin u = Real.sin y := by
    by_cases hle : h.val ≤ n-h.val
    · simp [u, y, freq, min_eq_left hle]
    · have eq : u = Real.pi - y := by
        dsimp [u, y, freq]
        rw [min_eq_right (by omega : n-h.val ≤ h.val), Nat.cast_sub h.val_lt.le]
        field_simp
      rw [eq, Real.sin_pi_sub]
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  rw [← hsin]
  calc
    _ = 2 * (2/Real.pi*u) := by dsimp [u]; field_simp; ring
    _ ≤ _ := by gcongr; exact Real.mul_le_sin hu0 hu

lemma freq_decay {n : ℕ} [NeZero n] (h : ZMod n) (p B L : ℕ) :
    4 * (freq h:ℝ)^2 * ‖smoothMode n p B L h‖ ≤ (unitRoots n).card * (n:ℝ)^2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 := (div_le_iff₀ hn).mp (chord h)
  have h2 := mul_self_le_mul_self (by positivity) h1
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (smoothMode n p B L h))
  have h4 := mul_le_mul_of_nonneg_right (smooth_mode_weight h p B L) (sq_nonneg (n:ℝ))
  nlinarith only [h3,h4]

lemma inv_sq_sum (S : Finset ℕ) {H : ℕ} (hH : 0 < H) (hs : ∀ k ∈ S, H < k) :
    ∑ k ∈ S, 1 / (k : ℝ)^2 ≤ 1 / (H : ℝ) := by
  induction S using Finset.induction_on_min generalizing H with
  | empty => simp
  | insert a S hmin ih =>
    have ha := hs a (mem_insert_self _ _)
    have ha0 : 0 < a := by omega
    rw [sum_insert (show a ∉ S from fun h => (hmin _ h).false)]
    apply (add_le_add_right (ih ha0 hmin) _).trans
    have h : (H:ℝ)+1 ≤ a := by exact_mod_cast ha
    field_simp
    nlinarith

lemma freq_sum {n : ℕ} [NeZero n] (S : Finset (ZMod n)) {H : ℕ} (hH : 0 < H)
    (hs : ∀ k ∈ S, H < freq k) :
    ∑ k ∈ S, 1 / (freq k : ℝ)^2 ≤ 2 / (H : ℝ) := by
  have hb (T : Finset (ZMod n)) (ht : T ⊆ S) (hinj : Set.InjOn (@freq n) (↑T : Set (ZMod n))) :
      ∑ k ∈ T, 1 / (freq k : ℝ)^2 ≤ 1 / (H : ℝ) := by
    have h := inv_sq_sum (T.image freq) hH (by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      exact hs k (ht hk))
    rwa [sum_image hinj] at h
  let P (k : ZMod n) := k.val ≤ n-k.val
  let _ : DecidablePred P := fun k => Nat.decLe _ _
  rw [← sum_filter_add_sum_filter_not S P, show (2:ℝ)/H = 1/H + 1/H by ring]
  apply add_le_add (hb _ (filter_subset _ _) ?_) (hb _ (filter_subset _ _) ?_)
  · intro x hx y hy e
    have ex : x.val ≤ n-x.val := (mem_filter.mp hx).2
    have ey : y.val ≤ n-y.val := (mem_filter.mp hy).2
    exact ZMod.val_injective n (by simpa [freq, min_eq_left ex, min_eq_left ey] using e)
  · intro x hx y hy e
    have ex : ¬ x.val ≤ n-x.val := (mem_filter.mp hx).2
    have ey : ¬ y.val ≤ n-y.val := (mem_filter.mp hy).2
    have := x.val_lt
    have := y.val_lt
    apply ZMod.val_injective n
    unfold freq at e
    omega

lemma high_frequency_estimate {n : ℕ} [NeZero n] (S : Finset (ZMod n)) {H : ℕ} (hH : 0 < H)
    (hs : ∀ h ∈ S, H < freq h) (p B L : ℕ) :
    ‖∑ h ∈ S, smoothMode n p B L h‖ ≤ (unitRoots n).card * (n:ℝ)^2 / (2 * H) := by
  let C : ℝ := (unitRoots n).card * (n:ℝ)^2 / 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ h ∈ S, ‖smoothMode n p B L h‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ S, C * (1 / (freq h : ℝ)^2) := by
      refine sum_le_sum fun h hh => ?_
      have ht : 0 < freq h := hH.trans (hs h hh)
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      dsimp [C]
      linarith only [freq_decay h p B L]
    _ ≤ C * (2/H) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (freq_sum S hH hs) hC
    _ = _ := by dsimp [C]; ring

lemma high_frequency_normalized {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    [NeZero (d*m)] (S : Finset (ZMod (d*m))) {H : ℕ} (hH : 0 < H)
    (hs : ∀ h ∈ S, H < freq h) (p : ℕ) :
    ‖∑ h ∈ S, smoothMode (d*m) p (2*m + m/12) (m/12+1) h‖ /
        ((↑(d*m : ℕ) : ℝ)*↑(m/12+1 : ℕ)) ≤
      6 * d * ((unitRoots (d*m)).card : ℝ) / H := by
  apply (div_le_div_of_nonneg_right (high_frequency_estimate S hH hs p _ _)
    (by positivity)).trans
  have hL : (m:ℝ) ≤ 12 * ↑(m/12+1 : ℕ) := by
    exact_mod_cast (by omega : m ≤ 12*(m/12+1))
  rw [Nat.cast_mul]
  have hz : 0 < (↑(m/12+1 : ℕ) : ℝ) := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hL
    (Nat.cast_nonneg (α := ℝ) (unitRoots (d*m)).card)]

/- Only frequencies at most 120 times the square of the auxiliary modulus remain. -/
noncomputable def lowError (n p B L d : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    (∑ h ∈ (univ : Finset (ZMod n)).erase 0 with freq h ≤ 120*d^2,
      smoothMode n p B L h).re / (n*L : ℝ)

lemma low_upper {p d m : ℕ} (hd : 3 ≤ d) (hm : 0 < m) (hc : p.Coprime (d*m)) :
    ((window p d m).card : ℝ) ≤
      16/15 * (2 * ((unitRoots (d*m)).card:ℝ) / d) +
        lowError (d*m) p (2*m + m/12) (m/12+1) d := by
  apply (smooth_upper hd hm hc).trans
  have hd0 : 0 < d := by omega
  have hn : d*m ≠ 0 := by positivity
  let _ : NeZero (d*m) := ⟨hn⟩
  let S := (univ : Finset (ZMod (d*m))).erase 0
  let T := S.filter fun h => ¬ freq h ≤ 120*d^2
  let g := smoothMode (d*m) p (2*m + m/12) (m/12+1)
  have h1 := high_frequency_normalized hd0 hm T
    (show 0 < 120*d^2 by positivity) (fun _ h => lt_of_not_ge (mem_filter.mp h).2) p
  have h2 : (∑ h ∈ T, g h).re / ((↑(d*m : ℕ) : ℝ)*↑(m/12+1 : ℕ)) ≤
      1/40 * (2 * ((unitRoots (d*m)).card:ℝ) / d) := by
    apply (div_le_div_of_nonneg_right (Complex.re_le_norm _) (by positivity)).trans
    apply h1.trans
    push_cast
    field_simp
    ring_nf
    exact le_rfl
  unfold smoothError lowError
  rw [dif_neg hn, dif_neg hn, ← sum_filter_add_sum_filter_not S
    (fun h => freq h ≤ 120*d^2) g, Complex.add_re, add_div]
  dsimp only [T, S, g] at h2 ⊢
  linarith only [h2]

noncomputable def lowBand (p d : ℕ) : ℝ :=
  ∑ m ∈ moduli p, lowError (d*m) p (2*m + m/12) (m/12+1) d

noncomputable def lowSpectrum (p : ℕ) : ℝ :=
  lowBand p 25 + lowBand p 125 + ∑ q ∈ minorPrimes p, lowBand p (5*q^2)

lemma low_band_bound {p d : ℕ} (hp : p.Prime) (hd : 3 ≤ d) (hpd : p.Coprime d) :
    (countRoots p d : ℝ) ≤ 16/15*(expected p d : ℝ) + lowBand p d := by
  unfold countRoots expected lowBand
  push_cast
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  obtain ⟨_, hprime, _, _, hlt⟩ := mem_filter.mp hm
  exact low_upper hd hprime.pos (Nat.coprime_mul_iff_right.mpr
    ⟨hpd, (Nat.coprime_primes hp hprime).mpr (by omega)⟩)

lemma low_count {p : ℕ} (hp : p.Prime) (hl : 524 ≤ p) :
    (smallHits p (cutoff p) : ℝ) ≤ 16/15 * (totalMean p : ℝ) + lowSpectrum p := by
  have h5 : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h25 : p.Coprime 25 := h5.pow_right 2
  have h125 : p.Coprime 125 := h5.pow_right 3
  have hsum : ∑ q ∈ minorPrimes p, (countRoots p (5*q^2) : ℝ) ≤
      ∑ q ∈ minorPrimes p, (16/15 * (expected p (5*q^2) : ℝ) + lowBand p (5*q^2)) := by
    apply sum_le_sum
    intro q hq
    obtain ⟨_, _, hlo, hq2⟩ := minor_data hq
    exact low_band_bound hp (by nlinarith) (Nat.coprime_mul_iff_right.mpr
      ⟨h5, hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by positivity) hq2)⟩)
  rw [sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [window_formula hp hl, totalMean, lowSpectrum]
  push_cast
  linarith only [low_band_bound hp (by decide) h25, low_band_bound hp (by decide) h125, hsum]

theorem of_low (h : ∀ p : ℕ, p.Prime → 1200 < p →
    2 + lowSpectrum p < 40/100 * (moduli p).card) : H2 := by
  apply reduce_to_small
  intro p hp hl
  have hlo : 524 ≤ p := by omega
  have hmean := (Rat.cast_le (K := ℝ)).mpr (mean_bound hlo)
  push_cast at hmean
  have hgoal : (10:ℝ) * (2 + smallHits p (cutoff p)) < 9 * (moduli p).card := by
    linarith [h p hp hl, low_count hp hlo, Nat.cast_nonneg (α := ℝ) (moduli p).card]
  exact_mod_cast hgoal

end Sieve443850

theorem OMA.solution : OMA.R_mo_443850_R1.H2 := by
  apply Sieve443850.of_low
