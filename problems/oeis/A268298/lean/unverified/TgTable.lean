import TgGap
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def tgBad (p q k l : ℕ) : Prop :=
  let t := 3^(k+1)
  0 ≡ lucasG l (t*q) p + lucasG l (t*p) q + lucasG l t (p*q) [ZMOD (l:ℤ)]

instance (p q k l : ℕ) : Decidable (tgBad p q k l) := by unfold tgBad;infer_instance

set_option maxHeartbeats 12000000 in
lemma tg_table : ∀ p : Fin 20, 5≤p.val → p.val.Prime → ∀ q : Fin 120,
    p.val<q.val → q.val≤6*p.val → q.val.Prime → ∀ k : Fin 6, 1≤k.val →
    3^(k.val+1)<p.val*q.val →
    ¬(tgBad p q k 2 ∧ tgBad p q k 5 ∧ tgBad p q k 7 ∧ tgBad p q k 11 ∧
      tgBad p q k 3 ∧ tgBad p q k 13 ∧ tgBad p q k 19) := by decide +kernel
