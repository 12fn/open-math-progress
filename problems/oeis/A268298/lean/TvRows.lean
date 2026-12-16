import TvTop
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def tvRow (k p q : ℕ) := p.Prime ∧ q.Prime ∧ p<q ∧ ¬3∣p*q ∧ a (3^k*(p*q))=1

lemma tv_split {k p q : ℕ} (h : tvRow k p q) :
    3^(k+1)*p≤200000*q ∨ (256≤p ∧ TvTop p q (3^(k+1))) := by
  obtain ⟨hp,hq,hpq,h3,he⟩ := h
  by_cases hh : 256≤p
  · rcases (semiprime_window hp hq (by omega) hpq he).2 with h|h
    · exact .inr ⟨hh,tv_top hp hq hpq hh rfl h.1 h.2 he⟩
    left
    nlinarith [h.1]
  left
  have hp0 := hp.one_lt
  have ht : 2*3^(k+1)<5*(p*q) := lt_of_not_ge fun hh =>
    high_cofactor_gap (by nlinarith : 1<p*q) h3 hh he
  have h0 : 3^(k+1)≤640*q := by nlinarith
  nlinarith [Nat.mul_le_mul h0 (show p≤256 by omega)]

theorem semiprime_uniform :
    ∃ A : ℝ, 0<A ∧ ∀ k p : ℕ, ∀ S : Finset ℕ, (∀ q ∈ S, tvRow k p q) → (S.card:ℝ)≤A := by
  obtain ⟨A,hA,ha⟩ := prime_uniform (by decide : 0<200000)
  refine ⟨A+1,by positivity,?_⟩
  intro k p S hs
  apply count_split (fun q => tvRow k p q ∧ 3^(k+1)*p≤200000*q)
    (fun q => tvRow k p q ∧ 256≤p ∧ TvTop p q (3^(k+1)))
  · intro q hq
    exact (tv_split (hs q hq)).imp (fun h => ⟨hs q hq,h⟩) (fun h => ⟨hs q hq,h⟩)
  · intro T ht
    rcases T.eq_empty_or_nonempty with rfl|⟨q,hq⟩
    · simpa using hA.le
    have h3 : ¬3∣p := fun h => (ht q hq).1.2.2.2.1 (dvd_mul_of_dvd_left h _)
    exact ha _ _ h3 T fun q hq => ⟨(ht q hq).1.2.1,(ht q hq).2,(ht q hq).1.2.2.2.2⟩
  intro T ht
  have h : T.card≤1 := by
    apply Finset.card_le_one.mpr
    intro q hq r hr
    obtain ⟨h1,hp,h2⟩ := ht q hq
    obtain ⟨h3,_,h4⟩ := ht r hr
    rcases lt_trichotomy q r with h|h|h
    · exact (tv_top_unique hp h1.2.2.1 h2 h4 h).elim
    · exact h
    exact (tv_top_unique hp h3.2.2.1 h4 h2 h).elim
  exact_mod_cast h
