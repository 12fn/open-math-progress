import RayModel
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {l : Filter ℕ} [l.NeBot] {s r t w : Multiset ℕ} {B v z : ℝ} {u : ℕ → ℝ}
  {j k p m : ℕ} [Fact p.Prime]

lemma rate_cutoff {B : ℝ} {r : Multiset ℕ} (h : ∀ i, rayRate r B i ≤ 1) (j : ℕ)
    {x : ℝ} (hx : x < 1) : ∃ y, x < y ∧ y < 1 ∧
      ∀ i < j, rayRate r B i = 1 ∨ rayRate r B i < y := by
  induction j generalizing x with
  | zero =>
    obtain ⟨y,h1,h2⟩ := exists_between hx
    exact ⟨y,h1,h2,by simp⟩
  | succ j ih =>
    obtain ⟨y,h1,h2,h3⟩ := ih hx
    rcases (h j).eq_or_lt with he|he
    · refine ⟨y,h1,h2,fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
      · exact h3 _ hlt
      · exact .inl he
    obtain ⟨z,hz,hz'⟩ := exists_between (max_lt h2 he)
    obtain ⟨hy,hr⟩ := max_lt_iff.mp hz
    refine ⟨z,h1.trans hy,hz',fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
    · exact (h3 _ hl).imp_right (fun hh => hh.trans hy)
    · exact .inr hr

lemma OnRay.model (h : OnRay l s r B v u) (hb : Clean p m B) (hz : B < z) (hu : z < 1)
    (hc : ∀ i < j, Clean p m (rayRate r B i))
    (ht : ∀ i < j, rayRate r B i = 1 ∨ rayRate r B i < z)
    (hj : rayRate r B j < z) (hd : ∀ i ≥ j, rayRate r B (i+1) < rayRate r B i) :
    Model p m l z v (rayPoly s r B j) 0 (rayD s r B v j) ∧ 0 < v ∧ 0 < rayD s r B v j := by
  have hm := ray_model h.hl hb hz hu hc ht s v
  have he := hm.initial h.hl (rayRate_pos _ h.hb j) hj hu h.lim (h.leading hd)
  rw [he] at hm
  have hv := ge_of_tendsto h.lim (h.data.mono fun _ hn => hn.1.1)
  exact ⟨hm,ray_positive hv (sub_eq_zero.mp he)⟩

lemma OnRay.compare (h : OnRay l s r B v u) (g : OnRay l t w B v u)
    (hb : Clean p m B) (hc : ∀ i < j, Clean p m (rayRate r B i))
    (hf : ∀ i < k, Clean p m (rayRate w B i))
    (hj : rayRate r B j < 1) (hk : rayRate w B k < 1)
    (hd : ∀ i ≥ j, rayRate r B (i+1) < rayRate r B i)
    (he : ∀ i ≥ k, rayRate w B (i+1) < rayRate w B i)
    (hn : ¬ Clean p m (rayRate r B j)) (hn' : ¬ Clean p m (rayRate w B k)) :
    0 < v ∧ 0 < rayD s r B v j ∧ 0 < rayD t w B v k ∧
    rayRate r B j = rayRate w B k ∧
    rayLead s v j * rayD t w B v k = rayLead t v k * rayD s r B v j := by
  obtain ⟨y,hy,hy',hry⟩ := rate_cutoff h.ht j (max_lt h.hu (max_lt hj hk))
  obtain ⟨z,hz,hz',hwz⟩ := rate_cutoff g.ht k hy'
  obtain ⟨hbz,hm⟩ := max_lt_iff.mp (hy.trans hz)
  obtain ⟨hjz,hkz⟩ := max_lt_iff.mp hm
  obtain ⟨hs,hv,hA⟩ := h.model hb hbz hz' hc
    (fun i hi => (hry i hi).imp_right (fun he => he.trans hz)) hjz hd
  obtain ⟨ht,_,hC⟩ := g.model hb hbz hz' hf hwz hkz he
  refine ⟨hv,hA,hC,?_⟩
  have h1 := h.leading hd
  have h2 := g.leading he
  have hr := rayRate_pos r h.hb j
  have hw := rayRate_pos w h.hb k
  rcases lt_trichotomy (rayRate r B j) (rayRate w B k) with hl|hl|hl
  · have hh := hs.eliminate ht hA.ne' h.hl hw hkz hz' h.lim (h1.weaken h.hl hr hl) h2 hn'
    have hp : 0 < rayLead t v k := mul_pos (val_pos _ _) (by positivity)
    linarith [mul_pos hp hA]
  · rw [← hl] at h2
    have hh := hs.eliminate ht hA.ne' h.hl hr hjz hz' h.lim h1 h2 hn
    exact ⟨hl, by linarith⟩
  · have hh := hs.eliminate ht hA.ne' h.hl hr hjz hz' h.lim h1 (h2.weaken h.hl hw hl) hn
    have hp : 0 < rayLead s v j := mul_pos (val_pos _ _) (by positivity)
    linarith [mul_pos hp hC]

end
end Granvik
