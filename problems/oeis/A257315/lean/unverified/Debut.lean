import Arrivals
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

structure Debut (r j : ℕ) : Prop where
  shared : Shared r j
  first : ∀ i < j, ¬ Shared r i

lemma Shared.debut (h : Shared r i) : ∃ j ≤ i, Debut r j := by
  classical
  have hex : ∃ t, Shared r t := ⟨i,h⟩
  exact ⟨Nat.find hex,Nat.find_min' hex h,Nat.find_spec hex,
    fun t ht => fun hh => ht.not_ge (Nat.find_min' hex hh)⟩

lemma Debut.unique (h : Debut r j) (h' : Debut r i) : j = i :=
  le_antisymm (le_of_not_gt (fun hi => h.first i hi h'.shared))
    (le_of_not_gt (fun hj => h'.first j hj h.shared))

lemma Debut.prime (h : Debut r j) : r.Prime := h.shared.2.1

lemma Debut.parent (h : Debut r j) (hj : 3 ≤ j) :
    Shared (joint (j-1)) (j-1) ∧ joint (j-1) ≠ r ∧ joint (j-1) * r ∣ a j := by
  have hp := joint_spec (by omega : 2 ≤ j-1)
  have hne : joint (j-1) ≠ r := by
    intro he; exact h.first (j-1) (by omega) (he ▸ hp)
  have hd := hp.2.2.2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hd
  exact ⟨hp,hne,((Nat.coprime_primes hp.2.1 h.prime).mpr hne).mul_dvd_of_dvd_of_dvd
    hd h.shared.2.2.1⟩

lemma Debut.earlier (h : Debut r j) (hr : Regime l B) (hg : 35 < r)
    (hi : 1 ≤ i) (hij : i ≤ j) (he : a i = r*c) :
    ∃ s : ℕ, s.Prime ∧ s ∣ c ∧ Shared s (i-1) ∧ r*c ≤ (max B s)^l := by
  have h3 : 3 ≤ i := by
    have hdiv : r ∣ a i := by rw [he]; exact dvd_mul_right _ _
    by_contra! hlt
    interval_cases i
    · have : r ∣ 34 := hdiv
      have := Nat.le_of_dvd (by decide : 0 < 34) this
      omega
    · have : r ∣ 35 := hdiv
      have := Nat.le_of_dvd (by decide : 0 < 35) this
      omega
  obtain ⟨s,hs⟩ := has_shared (i-1) (by omega)
  have hne : s ≠ r := by
    rintro rfl
    exact h.first (i-1) (by omega) hs
  have hd := hs.2.2.2
  rw [Nat.sub_add_cancel hi,he] at hd
  have hb := hr.at_divisor hs.1 hs.2.1.two_le hs.2.2.1
  rw [Nat.sub_add_cancel hi,he] at hb
  exact ⟨s,hs.2.1, (hs.2.1.dvd_mul.mp hd).resolve_left
    (fun h' => hne ((Nat.prime_dvd_prime_iff_eq hs.2.1 h.prime).mp h')),hs,hb⟩

lemma Debut.unused (h : Debut r j) (hr : Regime l B) (hg : 35 < r)
    (hc : 1 ≤ c) (hsmall : (max B c)^l < r*c)
    (hi : 1 ≤ i) (hij : i ≤ j) : a i ≠ r*c := by
  intro he
  obtain ⟨s,_,hd,_,hb⟩ := h.earlier hr hg hi hij he
  exact hsmall.not_ge (hb.trans (Nat.pow_le_pow_left
    (max_le_max_left _ (Nat.le_of_dvd hc hd)) _))

lemma Debut.no_singleton (h : Debut r j) (hg : 35 < r) (hi : 1 ≤ i) (hij : i ≤ j) :
    a i ≠ r := by
  intro he
  have h3 : 3 ≤ i := by
    by_contra! hlt
    interval_cases i
    · have : 34 = r := he
      omega
    · have : 35 = r := he
      omega
  obtain ⟨s,hs⟩ := has_shared (i-1) (by omega)
  have hd := hs.2.2.2
  rw [Nat.sub_add_cancel hi,he] at hd
  have hsr := (Nat.prime_dvd_prime_iff_eq hs.2.1 h.prime).mp hd
  exact h.first (i-1) (by omega) (hsr ▸ hs)

#print axioms Debut.unused
#print axioms Debut.no_singleton

lemma Debut.singleton (h : Debut r j) (hg : 35 < r) :
    a (j+1) = r ↔ (r-32).Prime := by
  constructor
  · intro heq
    rw [← heq]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _))
  intro hh
  have hj := h.shared.1
  have he : r-32+32 = r := by omega
  apply le_antisymm _ (Nat.le_of_dvd ((by decide : 0 < 35).trans_le
    (a_odd_and_ge_35 (Nat.le_succ_of_le hj)).2) h.shared.2.2.2)
  by_contra! hlt
  obtain ⟨i,hi,hij,hi'⟩ := saturated hj h.prime h.shared.2.2.1 hh
    (by rw [he]) (by rwa [he])
  exact h.no_singleton hg hi hij (hi'.trans he)

lemma Shared.after (h : Shared r j) (ha : AfterBirth r j u) :
    Shared r (u-1) ∧ a u ≠ r := by
  have hj := h.1
  rcases ha with ⟨rfl,hne⟩|⟨rfl,hpr⟩
  · exact ⟨by simpa using h,hne⟩
  have hne : a (j+2) ≠ r := fun hv =>
    a_ne_of_lt (Nat.succ_pos j) (Nat.lt_succ_self _) (hpr.trans hv.symm)
  obtain ⟨s,hs⟩ := has_shared (j+1) (by omega)
  have hd := hs.2.2.1
  rw [hpr] at hd
  have he := (Nat.prime_dvd_prime_iff_eq hs.2.1 h.2.1).mp hd
  rw [he] at hs
  exact ⟨hs,hne⟩

lemma Shared.after_lower (h : Shared r j) (ha : AfterBirth r j u)
    (hc : LeastMultiplier r c) : r*c ≤ a u := by
  have hj := h.1
  have hu := ha.time.1
  obtain ⟨hs,hne⟩ := h.after ha
  have hd := hs.2.2.2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at hd
  obtain ⟨d,hd⟩ := hd
  have hpr : (r*d-32).Prime := by
    rw [← hd]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ u))
  have hd2 : 2 ≤ d := by
    have h2 := hpr.two_le
    by_contra! ht
    interval_cases d
    · simp at h2
    exact hne (by simpa using hd)
  rw [hd]
  exact Nat.mul_le_mul_left _ (hc.2.2 d hd2 hpr)

lemma Shared.after_use (h : Shared r j) (ha : AfterBirth r j u)
    (hc : LeastMultiplier r c) : ∃ i ≥ 1, i ≤ u ∧ a i = r*c := by
  have hl := h.after_lower ha hc
  have hj := h.1
  have hu := ha.time.1
  rcases hl.eq_or_lt with he|hlt
  · exact ⟨u,by omega,le_rfl,he.symm⟩
  have hs := (h.after ha).1
  have he : r*c-32+32 = r*c := by have := hc.2.1.two_le; omega
  obtain ⟨i,hi,hij,hi'⟩ := saturated hs.1 h.2.1 hs.2.2.1 hc.2.1
    (by rw [he]; exact dvd_mul_right _ _) (by rwa [he,Nat.sub_add_cancel (by omega : 1 ≤ u)])
  exact ⟨i,hi,by omega,hi'.trans he⟩

theorem Debut.forced (h : Debut r j) (hr : Regime l B) (hg : 35 < r)
    (hc : LeastMultiplier r c) (hsmall : (max B c)^l < r*c)
    (ha : AfterBirth r j u) : a u = r*c := by
  obtain ⟨i,hi,hiu,he⟩ := h.shared.after_use ha hc
  have hij : j < i := lt_of_not_ge fun hh =>
    h.unused hr hg (by have := hc.1; omega) hsmall hi hh he
  have heu : i = u := by
    rcases ha with ⟨ht,_⟩|⟨ht,hs⟩
    · omega
    by_contra hne
    rw [show i = j+1 by omega,hs] at he
    exact (hc.strict h.prime).ne he
  rwa [← heu]

#print axioms Debut.forced
