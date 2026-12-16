import Cadvance
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma same_scale_card {k R : ℕ} (hr : 1 ≤ R) (hk : 0 < k) (hx : k ≤ sizeR R) :
    (sliceAt k.primeFactors R).card ≤ 64 := by
  let S := sliceAt k.primeFactors R
  let X := sizeR (R-1)
  have hd := (prod_dvd_prod_of_subset S k.primeFactors id (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd k)
  have hm : X^S.card ≤ k^2 := by
    have h1 : (∏ _ ∈ S, X) ≤ ∏ q ∈ S, (id q)^2 := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      obtain ⟨hq,he⟩ := mem_filter.mp hq
      have h2 := (Nat.prime_of_mem_primeFactors hq).two_le
      have hh := scale_lt he hr
      exact hh.le.trans (by simp only [id]; nlinarith)
    rw [prod_const,prod_pow] at h1
    exact h1.trans (Nat.pow_le_pow_left (Nat.le_of_dvd hk hd) _)
  have hx2 : 2 ≤ X :=
    (level_ge _).trans (Nat.le_self_pow (by unfold exponentR; omega) _)
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hx0 : 0 < X := by omega
  have hh := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hx0 _) : 0 < ((X^S.card:ℕ):ℝ))
    (Nat.cast_le.mpr (hm.trans (Nat.pow_le_pow_left hx 2)))
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hh
  have ha : Real.log (sizeR R) ≤ 32 * Real.log X := adjacent_log hr
  have hb : (S.card:ℝ) ≤ 64 := by
    apply le_of_mul_le_mul_right _ hl
    push_cast at hh
    linarith
  exact_mod_cast hb

noncomputable def links (w : ℕ → ℕ) (p : ℕ) :=
  insert ((w p).primeFactors.sup id) (sliceAt (w p).primeFactors (scale p))

lemma link_bounds {w : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hs : 1 ≤ scale p)
    (hk : w p < p^2) (he : w p - carmichael (w p) = p) :
    (links w p).card < 70 ∧ ∀ q ∈ links w p, q < p := by
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp (by omega) hk he
  have hl := two_lam_lt (by omega) ho hsq hn
  have hx : w p ≤ sizeR (scale p) := le_trans (by omega) (scale_le p)
  have hc := same_scale_card hs (by omega : 0 < w p) hx
  have h1 := (card_insert_le ((w p).primeFactors.sup id)
    (sliceAt (w p).primeFactors (scale p))).trans (Nat.succ_le_succ hc)
  refine ⟨h1.trans_lt (by decide),?_⟩
  intro q hq
  rcases mem_insert.mp hq with heq|hq
  · subst q
    by_cases h : (w p).primeFactors.Nonempty
    · obtain ⟨l,hl',heq⟩ := exists_mem_eq_sup _ h id
      rw [heq]
      exact witness_factor_lt hp hp2 hk he hl'
    · rw [not_nonempty_iff_eq_empty.mp h,sup_empty]
      exact hp.pos
  exact witness_factor_lt hp hp2 hk he (mem_filter.mp hq).1

lemma label_links {L : ℕ → Finset ℕ} {s : Finset ℕ}
    (h : ∀ p ∈ s, (L p).card < 70 ∧ ∀ q ∈ L p, q < p) :
    ∃ c : ℕ → ℕ, ∀ p ∈ s, c p ∈ range 70 ∧ ∀ q ∈ L p, q ∈ s → c q ≠ c p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · let p := s.max' hne
      have hp : p ∈ s := max'_mem s hne
      obtain ⟨c,hc⟩ := ih (s.erase p) (erase_ssubset hp)
        (fun q hq => h q (mem_of_mem_erase hq))
      have hn : ¬ range 70 ⊆ (L p).image c := by
        intro ha
        have hh := (card_le_card ha).trans card_image_le
        rw [card_range] at hh
        exact (h p hp).1.not_ge hh
      obtain ⟨a,ha,hout⟩ := not_subset.mp hn
      let d := fun q => if q=p then a else c q
      have he (q : ℕ) (hq : q ≠ p) : d q = c q := if_neg hq
      have he' : d p = a := if_pos rfl
      refine ⟨d,fun x hx => ?_⟩
      by_cases hxp : x = p
      · subst x
        rw [he']
        refine ⟨ha,fun q hq _ => ?_⟩
        rw [he q (h p hp |>.2 q hq).ne]
        exact fun heq => hout (mem_image.mpr ⟨q,hq,heq⟩)
      · have hh := hc x (mem_erase.mpr ⟨hxp,hx⟩)
        rw [he x hxp]
        refine ⟨hh.1,fun q hq hqs => ?_⟩
        have hqp := ((h x hx).2 q hq).trans_le (le_max' s _ hx)
        rw [he q hqp.ne]
        exact hh.2 q hq (mem_erase.mpr ⟨hqp.ne,hqs⟩)
    · exact ⟨id,fun p hp => (hne ⟨p,hp⟩).elim⟩

#print axioms link_bounds
#print axioms label_links
