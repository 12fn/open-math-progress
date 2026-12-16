import OddLow
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma odd_few_9_23 {p : ℕ} (hp : p.Prime) (hh : p=23 ∨ p=31) :
    a (p*2^9)≠1 := by
  apply dy_few hp (by omega) (by decide)
  unfold dyFew
  rcases hh with rfl|rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma odd_few_7_7 {p : ℕ} (hp : p.Prime) (hh : p=7 ∨ p=23 ∨ p=31) :
    a (p*2^7)≠1 := by
  apply dy_few hp (by omega) (by decide)
  unfold dyFew
  rcases hh with rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma odd_few_7_223 {p : ℕ} (hp : p.Prime) (hh : p=223 ∨ p=287 ∨ p=319) :
    a (p*2^7)≠1 := by
  apply dy_few hp (by omega) (by decide)
  unfold dyFew
  rcases hh with rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma odd_few_5_7 {p : ℕ} (hp : p.Prime) (hh : p=7 ∨ p=23 ∨ p=31 ∨ p=47 ∨ p=71 ∨ p=79) :
    a (p*2^5)≠1 := by
  apply dy_few hp (by omega) (by decide)
  unfold dyFew
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma odd_few_3_7 {p : ℕ} (hp : p.Prime) (hh : p=7 ∨ p=23) :
    a (p*2^3)≠1 := by
  apply dy_few hp (by omega) (by decide)
  unfold dyFew
  rcases hh with rfl|rfl <;> decide +kernel

