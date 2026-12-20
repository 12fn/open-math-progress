import Togni
/-! Togni's Conjecture 1 for k = 4 and 6, restated without the project's definitions.
Vertices u, v of the path are numbered 0..n-1. Each gets a set of m integer labels. Labels a of u and b of v that are not the same
label of the same vertex satisfy |u - v| + |a - b| >= k + 1. The span is the difference of the largest and smallest label. -/
def Lab (k m n : ℕ) (f : ℕ → Finset ℤ) : Prop :=
  (∀ u < n, (f u).card = m) ∧
  ∀ u < n, ∀ v < n, ∀ a ∈ f u, ∀ b ∈ f v, (u, a) ≠ (v, b) → (k : ℤ) + 1 ≤ |(u : ℤ) - v| + |a - b|
def SpanLE (n : ℕ) (f : ℕ → Finset ℤ) (s : ℤ) : Prop :=
  ∀ u < n, ∀ v < n, ∀ a ∈ f u, ∀ b ∈ f v, a - b ≤ s

/-- Translate a labelling with integer labels so that its least label is 0. -/
theorem to_nat {k m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n) {f : ℕ → Finset ℤ} {s : ℤ} (hf : Lab k m n f) (hs : SpanLE n f s) :
    ∃ g : Fin n → Finset ℕ, IsRadioLabelling k m n g ∧ HasSpan g s.toNat := by
  classical
  let U := (Finset.range n).biUnion f
  have ne : U.Nonempty := by
    have : (f 0).Nonempty := Finset.card_pos.mp (by rw [hf.1 0 hn]; omega)
    obtain ⟨a, ha⟩ := this
    exact ⟨a, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hn, ha⟩⟩
  obtain ⟨c, hc, low⟩ := Finset.exists_min_image U id ne
  obtain ⟨u₀, hu₀, hc⟩ := Finset.mem_biUnion.mp hc
  have lo : ∀ v < n, ∀ a ∈ f v, c ≤ a := fun v hv a ha =>
    low a (Finset.mem_biUnion.mpr ⟨v, Finset.mem_range.mpr hv, ha⟩)
  have hi : ∀ v < n, ∀ a ∈ f v, a - c ≤ s := fun v hv a ha => hs v hv u₀ (Finset.mem_range.mp hu₀) a ha c hc
  refine ⟨fun v => (f v).image fun a => (a - c).toNat, ⟨fun v => ?_, ?_⟩, 0, ?_⟩
  · rw [Finset.card_image_of_injOn, hf.1 v v.2]
    intro a ha b hb e
    have := lo v v.2 a ha; have := lo v v.2 b hb
    dsimp only at e; omega
  · intro u v x hx y hy h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have la := lo u u.2 a ha; have lb := lo v v.2 b hb
    have key := hf.2 u u.2 v v.2 a ha b hb (by
      rintro e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      rcases h with h | h
      · exact h (Fin.ext e₁)
      · exact h (by rw [e₂]))
    rw [pathDistance, Int.natCast_natAbs, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    have : a - c - (b - c) = a - b := by ring
    rw [this]; exact_mod_cast key
  · intro v x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have := lo v v.2 a ha; have := hi v v.2 a ha
    omega

theorem from_nat {k m n s : ℕ} {g : Fin n → Finset ℕ} (hg : IsRadioLabelling k m n g) (hs : HasSpan g s) :
    ∃ f, Lab k m n f ∧ SpanLE n f s := by
  classical
  obtain ⟨c, hc⟩ := hs
  let f (u : ℕ) : Finset ℤ := if h : u < n then (g ⟨u, h⟩).image (fun a : ℕ => (a : ℤ)) else ∅
  have mem {u : ℕ} (h : u < n) {x : ℤ} (hx : x ∈ f u) : ∃ a ∈ g ⟨u, h⟩, (a : ℤ) = x := by
    simpa only [f, dif_pos h, Finset.mem_image] using hx
  refine ⟨f, ⟨fun u h => ?_, ?_⟩, ?_⟩
  · simp only [f, dif_pos h]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, hg.1]
  · intro u hu v hv x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := mem hu hx
    obtain ⟨b, hb, rfl⟩ := mem hv hy
    have := hg.2 ⟨u, hu⟩ ⟨v, hv⟩ a ha b hb (by
      by_contra! e
      obtain ⟨e₁, e₂⟩ := e
      exact ne (by rw [Fin.mk.inj e₁, e₂]))
    rw [pathDistance, Int.natCast_natAbs] at this
    exact_mod_cast this
  · intro u hu v hv x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem hu hx
    obtain ⟨b, hb, rfl⟩ := mem hv hy
    have := hc _ a ha; have := hc _ b hb
    omega

/-- k = 4: for n ≥ 104m + 223 the least possible span is 13m - 1. -/
theorem restated4 (m n : ℕ) (hm : 1 ≤ m) (hn : 104 * m + 223 ≤ n) :
    (∃ f, Lab 4 m n f ∧ SpanLE n f (13 * m - 1)) ∧ ∀ f s, Lab 4 m n f → SpanLE n f s → (13 * m - 1 : ℤ) ≤ s := by
  obtain ⟨⟨g, hg, hs⟩, least⟩ := togni4 m n hm hn
  constructor
  · obtain ⟨f, hf, h⟩ := from_nat hg hs
    exact ⟨f, hf, by have e : ((13 * m - 1 : ℕ) : ℤ) = 13 * m - 1 := by omega
                     rwa [e] at h⟩
  · intro f s hf h
    obtain ⟨g, hg, hs⟩ := to_nat hm (by omega) hf h
    have := least ⟨g, hg, hs⟩
    omega

/-- k = 6: for n ≥ 600m + 2268 the least possible span is 25m - 1. -/
theorem restated6 (m n : ℕ) (hm : 1 ≤ m) (hn : 600 * m + 2268 ≤ n) :
    (∃ f, Lab 6 m n f ∧ SpanLE n f (25 * m - 1)) ∧ ∀ f s, Lab 6 m n f → SpanLE n f s → (25 * m - 1 : ℤ) ≤ s := by
  obtain ⟨⟨g, hg, hs⟩, least⟩ := togni6 m n hm hn
  constructor
  · obtain ⟨f, hf, h⟩ := from_nat hg hs
    exact ⟨f, hf, by have e : ((25 * m - 1 : ℕ) : ℤ) = 25 * m - 1 := by omega
                     rwa [e] at h⟩
  · intro f s hf h
    obtain ⟨g, hg, hs⟩ := to_nat hm (by omega) hf h
    have := least ⟨g, hg, hs⟩
    omega

#print axioms restated4
#print axioms restated6
