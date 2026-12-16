import RayRigid
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {s r t w : Multiset ℕ} {B : ℝ}

def manyMatches (s r t w : Multiset ℕ) :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ u : ℝ, MatchAt (s+n • r) (t+n • w) u

lemma choose_matches (h : manyMatches s r t w) :
    ∃ (k : ℕ → ℕ) (u : ℕ → ℝ), Tendsto k atTop atTop ∧
      ∀ i, MatchAt (s+k i • r) (t+k i • w) (u (k i)) := by
  classical
  let H := fun (n : ℕ) u => MatchAt (s+n • r) (t+n • w) u
  have hall : ∀ n : ℕ, ∃ y : ℝ, (∃ x, H n x) → H n y := by
    intro n
    by_cases he : ∃ x, H n x
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    exact ⟨0,fun ha => (he ha).elim⟩
  choose u hu using hall
  unfold manyMatches at h
  choose k hk hh using h
  exact ⟨k,u,tendsto_atTop_mono hk tendsto_id,fun i => hu _ (hh i)⟩

lemma onRay_exists (h : manyMatches s r t w) (hp : Peak r B) (ht : ∀ i, rayRate w B i ≤ 1) :
    ∃ (l : Filter ℕ) (v : ℝ) (x : ℕ → ℝ), l.NeBot ∧ OnRay l s r B v x ∧ OnRay l t w B v x := by
  obtain ⟨k,u,hk,hu⟩ := choose_matches h
  let x := fun n => u n/B^n
  have hx (n) : u n = x n*B^n := (div_mul_cancel₀ _ (pow_ne_zero _ hp.pos.ne')).symm
  obtain ⟨i,hi⟩ := hp.attains
  have hs (j : ℕ) : (x ∘ k) j ∈ Set.Icc (0:ℝ) 5 := by
    have hh := hu j
    have hn : 0 ≤ x (k j) := div_nonneg hh.hu.le (pow_nonneg hp.pos.le _)
    exact ⟨hn,hh.ray_le (hx _) hp.pos hn hi⟩
  obtain ⟨v,hv,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hs
  let l := Filter.map (k ∘ φ) atTop
  have hn : l.NeBot := by unfold l; infer_instance
  have htend : Tendsto x l (𝓝 v) := tendsto_map'_iff.mpr hl
  have hle : l ≤ atTop := hk.comp hφ.tendsto_atTop
  refine ⟨l,v,x,hn,⟨hle,hp.pos,hp.lt,hp.top,htend,?_⟩,⟨hle,hp.pos,hp.lt,ht,htend,?_⟩⟩
  · apply eventually_map.mpr
    refine Eventually.of_forall fun j => ?_
    have hh := hu (φ j)
    exact ⟨hs (φ j),(hx _).symm.trans_lt hh.hv,
      by rw [← hx]; exact hh.ray_sum (hx _)⟩
  · apply eventually_map.mpr
    refine Eventually.of_forall fun j => ?_
    have hh := (hu (φ j)).flip
    exact ⟨hs (φ j),(hx _).symm.trans_lt hh.hv,
      by rw [← hx]; exact hh.ray_sum (hx _)⟩

lemma no_ray_peak (h : manyMatches s r t w) (hp : Peak r B) (ht : ∀ i, rayRate w B i ≤ 1)
    (hr0 : r ≠ 0) (hw0 : w ≠ 0) : False := by
  obtain ⟨l,v,x,hn,hf,hg⟩ := onRay_exists h hp ht
  obtain ⟨n,h1,u,hu⟩ := h 1
  have hs : ∀ i ∈ s, 1 ≤ i := fun i hi => hu.hs _ (Multiset.mem_add.mpr (.inl hi))
  have ht' : ∀ i ∈ t, 1 ≤ i := fun i hi => hu.ht _ (Multiset.mem_add.mpr (.inl hi))
  have hr : ∀ i ∈ r, 1 ≤ i := fun i hi => hu.hs _
    (Multiset.mem_add.mpr (.inr (Multiset.mem_nsmul.mpr ⟨by omega,hi⟩)))
  have hw : ∀ i ∈ w, 1 ≤ i := fun i hi => hu.ht _
    (Multiset.mem_add.mpr (.inr (Multiset.mem_nsmul.mpr ⟨by omega,hi⟩)))
  obtain ⟨he,hq⟩ := hf.rigid hg hp hs ht' hr hw hr0 hw0
  exact hu.ne (by rw [he,hq])

lemma bounded_affine (s r t w : Multiset ℕ) (hr0 : r ≠ 0) (hw0 : w ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u : ℝ, ¬ MatchAt (s+n • r) (t+n • w) u := by
  by_contra! h
  obtain ⟨n,h1,u,hu⟩ := h 1
  have hr : ∀ i ∈ r, 1 ≤ i := fun i hi => hu.hs _
    (Multiset.mem_add.mpr (.inr (Multiset.mem_nsmul.mpr ⟨by omega,hi⟩)))
  have hw : ∀ i ∈ w, 1 ≤ i := fun i hi => hu.ht _
    (Multiset.mem_add.mpr (.inr (Multiset.mem_nsmul.mpr ⟨by omega,hi⟩)))
  obtain ⟨B,hb⟩ := peak_exists hr hr0
  obtain ⟨C₀,hc⟩ := peak_exists hw hw0
  rcases le_total B C₀ with hl|hl
  · exact no_ray_peak (s := s) (t := t) h hb
      (fun i => (rayRate_mono _ hb.pos hl _).trans (hc.top i)) hr0 hw0
  · apply no_ray_peak (s := t) (t := s) _ hc
      (fun i => (rayRate_mono _ hc.pos hl _).trans (hb.top i)) hw0 hr0
    intro M
    obtain ⟨k,hk,z,hz⟩ := h M
    exact ⟨k,hk,z,hz.flip⟩

end
end Granvik
