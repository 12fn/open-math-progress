import SeriesOrder
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.common (h : MatchAt s t u) (p : ℕ) [Fact p.Prime] :
    ∃ q : (ZMod p)[X], q.Monic ∧ 2 ≤ q.natDegree ∧
      q ∣ (radix s).map (Int.castRingHom (ZMod p)) ∧
      q ∣ (radix t).map (Int.castRingHom (ZMod p)) :=
  common_mod h.hu h.hv h.integral (radix_eval h.hs h.sn h.hu h.hv h.es)
    (radix_eval h.ht h.tn h.hu h.hv h.et) p

lemma MatchAt.deficit (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k) :
    bits s + 2 ≤ s.sum := by
  by_contra! hmax
  exact exclude_two h.hd hk (by omega) h.hu h.hv h.integral
    (radix_eval h.hs h.sn h.hu h.hv h.es) (radix_eval h.ht h.tn h.hu h.hv h.et)

lemma sig_total (n : ℕ) (hn : 0 < n) : (signature n).sum = 0 ↔ n = 1 := by
  rw [← signature_eq_zero_iff hn]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hne
  obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero hne
  have hh := Multiset.sum_eq_zero_iff.mp h e he
  have h1 := signature_pos he
  omega

lemma at_radius {n : ℕ} (hn : 2 ≤ n) : ∃ u : ℝ, 0 < u ∧ u < 1 ∧
    HR (signature n) u = 1 ∧ b n = u⁻¹ := by
  have hne : signature n ≠ 0 := by rw [Ne, signature_eq_zero_iff (by omega)]; omega
  obtain ⟨u,⟨hu,hv,he⟩,_⟩ := exists_unique_HR_root (fun _ => signature_pos) hne
  exact ⟨u,hu,hv,he,b_eq_inv_of_HR_eq_one hn hu hv he⟩

lemma possible_match {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : (signature m).sum = (signature n).sum) (hr : b m = b n)
    (hne : signature m ≠ signature n) : ∃ u, MatchAt (signature m) (signature n) u := by
  have he : m = 1 ↔ n = 1 := by rw [← sig_total _ hm, hd, sig_total _ hn]
  have hm' : 2 ≤ m := by
    by_contra! h
    exact hne (congrArg signature (by omega))
  have hn' : 2 ≤ n := by omega
  obtain ⟨u, hu, hv, hs, h1⟩ := at_radius hm'
  obtain ⟨v, _, _, ht, h2⟩ := at_radius hn'
  rw [h1,h2,inv_inj] at hr
  subst v
  refine ⟨u, fun _ => signature_pos, fun _ => signature_pos, ?_, ?_, hd, hne, hu, hv, hs, ht⟩
  · rw [Ne, signature_eq_zero_iff hm]; omega
  · rw [Ne, signature_eq_zero_iff hn]; omega

lemma sufficient (h : ∀ s t u, MatchAt s t u → False) : OMA.R_oeis_a275345_R1.H2 := by
  intro m n hm hn hd B' r hr
  have he : b m = b n := by
    rw [radius_normalized hm, radius_normalized hn]
    exact congrArg (fun x : NNReal => (x : ℝ)) hr
  by_contra hne
  obtain ⟨u,hu⟩ := possible_match hm hn hd he hne
  exact h _ _ _ hu

end
end Granvik
