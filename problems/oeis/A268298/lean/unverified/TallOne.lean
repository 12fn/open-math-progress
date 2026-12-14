import TopOddFinish
open Finset OMA.S_oeis_a268298
namespace A268298


def sumWeights (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumWeights W i + W/(i+1)

lemma sumWeights_eq (W L : ℕ) :
    sumWeights W L = ∑ i ∈ range L, W/(i+1) := by
  induction L with
  | zero => simp [sumWeights]
  | succ i ih => rw [sumWeights,ih,sum_range_succ]

def tallW1269 : ℕ := 229731161216890347880946873829648207797167360633731124334799294326244958098867517334706380745988724398711669391676090753617724786542891981693542825174627892497413419144963660403818198359669560034654865833040301189533363471370554309681375343100224809253772239688463971270080000

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma tall_factor_1269 : ∀ l : Fin 635, 0 < l.val → l.val ∣ tallW1269 := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma tall_test_1269 :
    ¬3^(5+1) ∣ sumWeights tallW1269 634 + 2*(tallW1269/1269) := by
  decide +kernel
#print axioms tall_factor_1269
#print axioms tall_test_1269
