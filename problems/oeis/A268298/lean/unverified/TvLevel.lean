import TvRows
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

theorem semiprime_fourth :
    ∃ A : ℝ, 0<A ∧ ∀ (D R : ℕ), 4096≤R → 1≤D → D≤R → R≤2^D → ∀ S : Finset ℕ,
      (∀ n ∈ S, 3*n≤R^4 ∧ a n=1 ∧ ∃ k p q : ℕ,
        p.Prime ∧ q.Prime ∧ p<q ∧ ¬3∣p*q ∧ n=3^k*(p*q)) →
      (S.card:ℝ)≤(4*(D:ℝ)+1)*((2*(R:ℝ)+1)*A+(2*(R:ℝ)*(1500*D)+1)*16) := by
  obtain ⟨A,hA,ha⟩ := semiprime_uniform
  refine ⟨A,hA,?_⟩
  intro D R hr hd hd' hu S hs
  let W := fun (k n : ℕ) => ∃ p q : ℕ, tvRow k p q ∧ n=3^k*(p*q) ∧ 3^(k+1)*p*q≤R^4
  apply count_layer (fun k n => k≤4*D ∧ W k n) (by positivity)
  · intro n hn
    obtain ⟨hb,he,k,p,q,hp,hq,hpq,h3,rfl⟩ := hs n hn
    have hp0 := hp.pos
    have hq0 := hq.pos
    have hk : k≤4*D := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      calc
        2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) _
        _ ≤ 3*(3^k*(p*q)) := (Nat.le_mul_of_pos_right _ (by positivity : 0<p*q)).trans
          (Nat.le_mul_of_pos_left _ (by decide))
        _ ≤ R^4 := hb
        _ ≤ 2^(4*D) := by rw [mul_comm, pow_mul];exact Nat.pow_le_pow_left hu _
    refine ⟨k,hk,p,q,⟨hp,hq,hpq,h3,he⟩,rfl,?_⟩
    rw [pow_succ',mul_assoc,mul_assoc]
    exact hb
  · intro I hI
    have hh := Finset.card_le_card (show I ⊆ Finset.range (4*D+1) from
      fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hI i hi).choose_spec.1))
    rw [Finset.card_range] at hh
    exact_mod_cast hh
  intro k T ht
  apply count_split (fun n => ∃ p ∈ Finset.range (2*R+1), ∃ q, tvRow k p q ∧ n=3^k*(p*q))
    (fun n => ∃ p q, TvBig R k p q ∧ n=3^k*(p*q))
  · intro n hn
    obtain ⟨p,q,h,h1,h2⟩ := (ht n hn).2
    by_cases hp : p≤2*R
    · exact .inl ⟨p,Finset.mem_range.mpr (by omega),q,h,h1⟩
    obtain ⟨h3,h4,h5,_,h6⟩ := h
    exact .inr ⟨p,q,⟨h3,h4,by omega,h5,h2,h6⟩,h1⟩
  · intro V hv
    apply (ent_cover _ (fun p n => ∃ q, tvRow k p q ∧ n=3^k*(p*q)) (fun _ => A) hv ?_).trans
    · simp [Finset.sum_const]
    intro p _ I hi
    apply fc_card_image (by decide : 0<1) (tvRow k p) (fun q => 3^k*(p*q))
    · intro n hn
      simpa only [one_mul] using hi n hn
    exact ha k p
  exact fun _ h => big_semiprime_count hr hd hd' hu h
