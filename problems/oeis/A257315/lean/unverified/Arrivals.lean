import OneWalk
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

structure Arrives (r j : ℕ) : Prop where
  prime : r.Prime
  pos : 1 ≤ j
  dvd : r ∣ a j
  fresh : ∀ i, 1 ≤ i → i < j → ¬r ∣ a i

structure Birth (p r j : ℕ) : Prop extends Arrives r j where
  late : 3 ≤ j
  shared : Shared p (j-1)

lemma Arrives.unique (h : Arrives r i) (h' : Arrives r j) : i = j := by
  rcases lt_trichotomy i j with hl|hl|hl
  · exact (h'.fresh i h.pos hl h.dvd).elim
  · exact hl
  exact (h.fresh j h'.pos hl h'.dvd).elim

lemma Arrives.before (h : Arrives r j) (hi : 1 ≤ i) (hd : r ∣ a i) : j ≤ i :=
  le_of_not_gt (fun hlt => h.fresh i hi hlt hd)

lemma first_dividing (hp : r.Prime) (hi : 1 ≤ i) (hd : r ∣ a i) :
    ∃ j ≤ i, Arrives r j := by
  have hex : ∃ j, 1 ≤ j ∧ r ∣ a j := ⟨i,hi,hd⟩
  obtain ⟨hj,hjd⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex,Nat.find_min' hex ⟨hi,hd⟩,hp,hj,hjd,
    fun t ht hlt htd => hlt.not_ge (Nat.find_min' hex ⟨ht,htd⟩)⟩

lemma Birth.incoming (h : Birth p r j) : p.Prime ∧ p ∣ a (j-1) ∧ p ∣ a j := by
  have hj := h.late
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using h.shared.2

lemma Birth.ne (h : Birth p r j) : p ≠ r := by
  have hj := h.late
  rintro rfl
  exact h.fresh (j-1) (by omega) (by omega) h.incoming.2.1

lemma Birth.prod (h : Birth p r j) : p*r ∣ a j :=
  ((Nat.coprime_primes h.incoming.1 h.prime).mpr h.ne).mul_dvd_of_dvd_of_dvd
    h.incoming.2.2 h.dvd

lemma Birth.lower (h : Birth p r j) : p*r ≤ a j :=
  Nat.le_of_dvd ((by decide : 0 < 35).trans_le
    (a_odd_and_ge_35 (by have := h.late; omega : 2 ≤ j)).2) h.prod

lemma Birth.above (h : Birth p r j) : r < a j :=
  (show r < p*r by simpa using Nat.mul_lt_mul_of_pos_right h.incoming.1.one_lt h.prime.pos).trans_le h.lower

lemma Birth.later (h : Birth p r j) (hk : j < k) (hd : p ∣ a k) : a j < a k := by
  have hj := h.late
  have he := later_ge h.shared.1 (by omega : j-1+1 ≤ k) h.incoming.1 h.incoming.2.1 hd
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at he
  exact he.lt_of_ne (a_ne_of_lt h.pos hk)

lemma Birth.available (h : Birth p r j) (hy : (Y-32).Prime)
    (hd : r ∣ Y) (hne : Y ≠ a j) : a (j+1) ≤ Y := by
  have hj := h.late
  have he : Y-32+32 = Y := by have := hy.two_le; omega
  by_contra! hl
  obtain ⟨i,hi,hij,hi'⟩ := saturated (by omega : 2 ≤ j) h.prime h.dvd hy
    (by rwa [he]) (by rwa [he])
  rw [he] at hi'
  have hi'' := h.before hi (by rwa [hi'])
  exact hne (by rwa [← show i = j by omega,eq_comm])

#print axioms Birth.available

lemma Birth.bound (h : Birth p r j) (hr : Regime l B) :
    a j ≤ (max B p)^l := by
  have hh := hr.at_divisor h.shared.1 h.incoming.1.two_le h.incoming.2.1
  rwa [Nat.sub_add_cancel h.pos] at hh

lemma Birth.previous (h : Birth p r j) : ∃ i < j, Arrives p i := by
  have hj := h.late
  obtain ⟨i,hi,ha⟩ := first_dividing h.incoming.1 (by omega : 1 ≤ j-1) h.incoming.2.1
  exact ⟨i,by omega,ha⟩

lemma Birth.forbidden (h : Birth p r j) (ha : Arrives s k) (hjk : j < k)
    (hy : (Y-32).Prime) (hp : p ∣ Y) (hs : s ∣ Y) : a j < Y := by
  have hj := h.late
  have he : Y-32+32 = Y := by have := hy.two_le; omega
  apply lt_of_not_ge
  intro hle
  rcases hle.eq_or_lt with h'|h'
  · exact ha.fresh j h.pos hjk (h' ▸ hs)
  obtain ⟨i,hi,hij,hi'⟩ := saturated h.shared.1 h.incoming.1 h.incoming.2.1 hy
    (by rwa [he]) (by rwa [he,Nat.sub_add_cancel h.pos])
  exact ha.fresh i hi (by omega) (by rwa [hi',he])

lemma Birth.simple (h : Birth p r j)
    (hd : p ∣ a k ∨ r ∣ a k) (hk : j < k) (hle : a k ≤ a j) : r ∣ a k :=
  hd.resolve_left (fun h' => (h.later hk h').not_ge hle)

lemma Birth.out_factor (h : Birth p r j) (he : a j = p*r)
    (hle : a (j+1) ≤ a j) : r ∣ a (j+1) := by
  have hj := h.late
  obtain ⟨s,_,hs,hsd,hsa⟩ := has_shared j (by omega)
  rw [he] at hsd
  rcases hs.dvd_mul.mp hsd with hp|hr
  · have hsp := (Nat.prime_dvd_prime_iff_eq hs h.incoming.1).mp hp
    exact ((h.later (Nat.lt_succ_self _) (hsp ▸ hsa)).not_ge hle).elim
  exact (Nat.prime_dvd_prime_iff_eq hs h.prime).mp hr ▸ hsa

lemma Birth.singleton (h : Birth p r j) (he : a j = p*r) :
    a (j+1) = r ↔ (r-32).Prime := by
  constructor
  · intro heq
    rw [← heq]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _))
  intro hr
  have hle := h.available hr (dvd_refl r) h.above.ne
  have hj := h.late
  have hpos := (a_odd_and_ge_35 (by omega : 2 ≤ j+1)).2
  exact hle.antisymm (Nat.le_of_dvd (by omega) (h.out_factor he (hle.trans h.above.le)))

def AfterBirth (r j u : ℕ) : Prop :=
  (u = j+1 ∧ a (j+1) ≠ r) ∨ (u = j+2 ∧ a (j+1) = r)

lemma AfterBirth.time (ha : AfterBirth r j u) : j < u ∧ u ≤ j+2 := by
  rcases ha with h|h <;> omega

lemma after_exists (r j : ℕ) : ∃ u, AfterBirth r j u := by
  by_cases he : a (j+1) = r
  · exact ⟨j+2,Or.inr ⟨rfl,he⟩⟩
  exact ⟨j+1,Or.inl ⟨rfl,he⟩⟩

lemma Birth.after_factor (h : Birth p r j) (he : a j = p*r)
    (ha : AfterBirth r j u) (hle : a u ≤ a j) : r ∣ a u ∧ a u ≠ r := by
  rcases ha with ⟨rfl,hne⟩|⟨rfl,hpr⟩
  · exact ⟨h.out_factor he hle,hne⟩
  obtain ⟨s,_,hs,hsd,hsa⟩ := has_shared (j+1) (by have := h.late; omega)
  rw [hpr] at hsd
  exact ⟨(Nat.prime_dvd_prime_iff_eq hs h.prime).mp hsd ▸ hsa,fun hv =>
    a_ne_of_lt (Nat.succ_pos j) (Nat.lt_succ_self _) (hpr.trans hv.symm)⟩

#print axioms Birth.after_factor

lemma Birth.after_le (h : Birth p r j) (ha : AfterBirth r j u)
    (hy : (Y-32).Prime) (hd : r ∣ Y) (hr : Y ≠ r) (hne : Y ≠ a j) : a u ≤ Y := by
  rcases ha with ⟨rfl,_⟩|⟨rfl,hpr⟩
  · exact h.available hy hd hne
  have hj := h.late
  have he : Y-32+32 = Y := by have := hy.two_le; omega
  by_contra! hl
  obtain ⟨i,hi,hij,hi'⟩ := saturated (by omega : 2 ≤ j+1) h.prime
    (by rw [hpr]) hy (by rwa [he]) (by rwa [he])
  rw [he] at hi'
  have hi'' := h.before hi (by rwa [hi'])
  rcases (by omega : i = j ∨ i = j+1) with hh|hh
  · exact hne (by rw [← hi',hh])
  exact hr (by rw [← hi',hh,hpr])

def LeastMultiplier (r c : ℕ) : Prop :=
  2 ≤ c ∧ (r*c-32).Prime ∧ ∀ d ≥ 2, (r*d-32).Prime → c ≤ d

lemma LeastMultiplier.strict (h : LeastMultiplier r c) (hp : r.Prime) : r < r*c := by
  simpa using Nat.mul_lt_mul_of_pos_left (show 1 < c from h.1) hp.pos

lemma LeastMultiplier.unique (h : LeastMultiplier r c) (h' : LeastMultiplier r d) : c = d :=
  le_antisymm (h.2.2 d h'.1 h'.2.1) (h'.2.2 c h.1 h.2.1)

lemma Birth.least (h : Birth p r j) (he : a j = p*r) :
    ∃ c ≤ p, LeastMultiplier r c := by
  have hpr : (r*p-32).Prime := by
    rw [mul_comm,← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr h.pos)
  have hex : ∃ c ≥ 2, (r*c-32).Prime := ⟨p,h.incoming.1.two_le,hpr⟩
  exact ⟨Nat.find hex,Nat.find_min' hex ⟨h.incoming.1.two_le,hpr⟩,
    (Nat.find_spec hex).1,(Nat.find_spec hex).2,fun d hd hd' => Nat.find_min' hex ⟨hd,hd'⟩⟩

lemma Birth.after_lower (h : Birth p r j) (he : a j = p*r)
    (ha : AfterBirth r j u) (hc : LeastMultiplier r c) (hle : a u ≤ a j) : r*c ≤ a u := by
  obtain ⟨⟨d,hd⟩,hne⟩ := h.after_factor he ha hle
  have hpr : (r*d-32).Prime := by
    rw [← hd]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (h.pos.trans ha.time.1.le))
  have hd2 : 2 ≤ d := by
    have h2 := hpr.two_le
    by_contra! ht
    interval_cases d
    · simp at h2
    exact hne (by simpa using hd)
  rw [hd]
  exact Nat.mul_le_mul_left _ (hc.2.2 d hd2 hpr)

theorem Birth.least_rule (h : Birth p r j) (he : a j = p*r)
    (ha : AfterBirth r j u) (hc : LeastMultiplier r c) :
    (c = p ∧ a j < a u) ∨ (c < p ∧ a u = r*c) := by
  have hpr : (r*p-32).Prime := by
    rw [mul_comm,← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr h.pos)
  rcases (hc.2.2 p h.incoming.1.two_le hpr).eq_or_lt with hh|hh
  · refine Or.inl ⟨hh,lt_of_not_ge (fun hle => ?_)⟩
    have hl := h.after_lower he ha hc hle
    rw [hh,mul_comm,← he] at hl
    exact a_ne_of_lt h.pos ha.time.1 (hl.antisymm hle)
  have hlt : r*c < a j := by rw [he,mul_comm p]; exact Nat.mul_lt_mul_of_pos_left hh h.prime.pos
  have hu := h.after_le ha hc.2.1 (dvd_mul_right r c) (hc.strict h.prime).ne' hlt.ne
  exact Or.inr ⟨hh,hu.antisymm (h.after_lower he ha hc (hu.trans hlt.le))⟩

#print axioms Birth.least_rule
