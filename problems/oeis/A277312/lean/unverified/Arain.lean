import Apalette
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Rainbow (C : Finset ℕ) (F : ℕ → Finset ℕ) (p : ℕ) :=
  ∃ k < p^2, k - carmichael k = p ∧ Hits C F k.primeFactors

lemma after_removal {n m q : ℕ} {F : ℕ → Finset ℕ}
    (hF : Sep (palette n) F) (hm : 2 < m) (hq : q.Prime)
    (hh : Hits (palette n) F (m*q).primeFactors) :
    ∃ i ∈ palette n, Hits ((palette n).erase i) F m.primeFactors := by
  rw [Nat.primeFactors_mul (by omega) hq.ne_zero,hq.primeFactors] at hh
  by_cases h : ∃ i ∈ palette n, q ∈ F i
  · obtain ⟨i,hi,hqi⟩ := h
    refine ⟨i,hi,?_⟩
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    obtain ⟨r,hr,hr'⟩ := hh j hj
    rcases mem_union.mp hr with hr | hr
    · exact ⟨r,hr,hr'⟩
    · obtain rfl := mem_singleton.mp hr
      exact (disjoint_left.mp (hF j hj i hi hne) hr' hqi).elim
  · have h0 : 0 ∈ palette n := mem_range.mpr (by positivity)
    refine ⟨0,h0,?_⟩
    intro j hj
    have hj' := mem_of_mem_erase hj
    obtain ⟨r,hr,hr'⟩ := hh j hj'
    rcases mem_union.mp hr with hr | hr
    · exact ⟨r,hr,hr'⟩
    · obtain rfl := mem_singleton.mp hr
      exact (h ⟨j,hj',hr'⟩).elim

def Fits (n R : ℕ) (F : ℕ → Finset ℕ) :=
  1 ≤ n ∧ R ≤ cutoff n ∧ SmallClasses n F

open scoped Classical in
noncomputable def rainCo (n R Y : ℕ) (F : ℕ → Finset ℕ) :=
  if Fits n R F then saturated n R Y F else ∅

lemma rain_regular (n : ℕ → ℕ) (F : ℕ → ℕ → Finset ℕ) :
    Regular fun R p => Fits (n R) R (F R) → ¬ Rainbow (palette (n R)) (F R) p := by
  classical
  let A := fun R Y => rainCo (n R) R Y (F R)
  have ha : ∀ R Y, A R Y ⊆ Icc 3 (Y / levelR R ^ 1000) := by
    intro R Y
    unfold A rainCo
    split
    · exact saturated_sub ..
    · exact empty_subset _
  have hb : Light fun R Y => anyCover Y (levelR R) (A R Y) := by
    apply cover_light ha saving_ten
    filter_upwards [log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,
      size_tendsto.eventually (eventually_ge_atTop 2)] with R hl hr hx Y hy
    unfold A rainCo
    split
    · rename_i h
      exact saturated_mass h.1 hr h.2.1 hy hx hl h.2.2
    · rw [sum_empty]
      positivity
  refine ⟨_,(smooth_light.image (fun k => k - carmichael k)).union hb,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hpr he Y h2p hy hout hfit h
  obtain ⟨k,hk,hkp,hh⟩ := h
  rw [mem_union,not_or] at hout
  let V := levelR R
  have hV := level_ge R
  have hvp := scale_prime he hr
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk hkp
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  have hq : ∃ q ∈ k.primeFactors, V^1000 < q := by
    by_contra! h
    apply hout.1
    apply mem_image.mpr
    exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq => Nat.mem_primesLE.mpr ⟨h q hq,Nat.prime_of_mem_primeFactors hq⟩⟩,hkp⟩
  apply hout.2
  refine anyCover_mem_prime hV hpr hvp hpk hx hsq hkp hn hq ?_
  intro m hm hs' hd hmul q hprq heq
  rw [heq] at hh
  obtain ⟨i,hi,hm'⟩ := after_removal hfit.2.2.1 hm hprq hh
  unfold A rainCo
  rw [if_pos hfit]
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,
    (Nat.le_div_iff_mul_le (pow_pos (show 0 < V by unfold V; omega) 1000)).mpr hmul⟩,hs',hm'⟩⟩

lemma rain_uniform : ∀ᶠ R : ℕ in atTop, ∀ n F, Fits n R F →
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ scale p = R ∧ Rainbow (palette n) F p) →
      mass s ≤ errRate R := by
  let P := fun (R : ℕ) (w : ℕ × (ℕ → Finset ℕ)) => Fits w.1 R w.2 →
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ scale p = R ∧ Rainbow (palette w.1) w.2 p) →
      mass s ≤ errRate R
  have h : ∀ᶠ R : ℕ in atTop, ∀ w, P R w := by
    apply uniform_eventually
    intro g
    filter_upwards [(rain_regular (fun R => (g R).1) (fun R => (g R).2)).mass_bound] with
      R hR hf s hs
    refine le_trans (mass_mono ?_) hR
    intro p hp
    obtain ⟨hpr,he,hr⟩ := hs p hp
    exact mem_omitted _ hpr he fun hn => hn hf hr
  filter_upwards [h] with R hr n F
  exact hr (n,F)

#print axioms rain_uniform
