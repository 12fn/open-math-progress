import TfFinish
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tf_seq_bounds {L : ℕ} (hL : 2<L) {t q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop)
    (h : ∀ i, 0<q i ∧ q i<9*(t i*L) ∧ t i<9*(L*q i)) :
    ∃ (φ : ℕ → ℕ) (c : ℝ), TfSeq (t ∘ φ) (q ∘ φ) c := by
  have hl : 0<L := by omega
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [hq.eventually (eventually_ge_atTop (9*(b*L)))] with i hi
    by_contra! hf
    nlinarith [(h i).2.1,Nat.mul_le_mul_right L hf.le]
  have hh : ∀ i, (t i:ℝ)/q i ∈ Set.Icc (1/(9*(L:ℝ))) (9*L) := by
    intro i
    have h0 := (h i).1
    have ha : (q i:ℝ)<9*((t i:ℝ)*L) := by exact_mod_cast (h i).2.1
    have hb : (t i:ℝ)<9*((L:ℝ)*q i) := by exact_mod_cast (h i).2.2
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by positivity)];linarith
    · rw [div_le_iff₀ (by positivity)];linarith
  obtain ⟨c,hc,φ,hφ,hh'⟩ := isCompact_Icc.tendsto_subseq hh
  exact ⟨φ,c,ht.comp hφ.tendsto_atTop,hq.comp hφ.tendsto_atTop,hh',lt_of_lt_of_le (by positivity) hc.1⟩

theorem fixed_cofactor_prime {L : ℕ} (hL : 0<L) :
    ∀ᶠ q : ℕ in atTop, q.Prime → ¬3 ∣ L*q → ∀ k : ℕ, a (3^k*(L*q))≠1 := by
  by_cases h : L≤2
  · filter_upwards [eventually_ge_atTop (5:ℕ)] with q hq hp h3 k
    rcases (show L=1 ∨ L=2 by omega) with rfl|rfl
    · rw [one_mul];exact prime_cofactor hp (by omega) k
    exact cofactor_twice_prime hp hq k
  by_contra hf
  rw [not_eventually,frequently_atTop] at hf
  push Not at hf
  choose q hq hp h3 k he using hf
  let t := fun i => 3^(k i+1)
  have hq' : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
  have hb : ∀ i, 0<q i ∧ q i<9*(t i*L) ∧ t i<9*(L*q i) := by
    intro i
    have h0 := (hp i).one_lt
    exact ⟨(hp i).pos,lt_of_not_ge (fun hh => large_prime (hp i) hL (h3 i) hh (he i)),
      lt_of_not_ge (fun hh => high_cofactor (by nlinarith : 1<L*q i) (h3 i) hh (he i))⟩
  obtain ⟨φ,c,s⟩ := tf_seq_bounds (by omega : 2<L) hq' hb
  obtain ⟨i,hi⟩ := (tf_seq_exclude s (by omega : 2<L)).exists
  exact hi (hp (φ i)) (h3 (φ i)) (k (φ i)) rfl (he (φ i))
