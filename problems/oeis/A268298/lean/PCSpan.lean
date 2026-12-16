import PCClose
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pc_width {t b p q : ℕ} (hb : 0<b) (hp : pcBand t b p) (hq : pcBand t b q)
    (hpq : p ≤ q) : q ≤ p+6 := by
  by_cases hq0 : q=0
  · omega
  have hh := Nat.pow_le_pow_left hpq (b-1)
  have h1 : q^b=q*q^(b-1) := by rw [← pow_succ',Nat.sub_add_cancel hb]
  have h2 : p^b=p*p^(b-1) := by rw [← pow_succ',Nat.sub_add_cancel hb]
  apply (Nat.mul_le_mul_right_iff (by positivity : 0<q^(b-1))).mp
  nlinarith only [hq.1,hp.2,h1,h2,hh,Nat.mul_le_mul_left p hh]

lemma pc_row {S : Finset ℕ} {t b : ℕ} (hb : 0<b)
    (h : ∀ p ∈ S, p<256 ∨ pcBand t b p) : (S.card:ℝ) ≤ 263 := by
  rw [show (263:ℝ)=256+7 by norm_num]
  apply count_split (fun p => p<256) (pcBand t b) h
  · intro T ht
    have hh := card_le_card (show T ⊆ range 256 from fun p hp => mem_range.mpr (ht p hp))
    rw [card_range] at hh
    exact_mod_cast hh
  intro T ht
  rw [show (7:ℝ)=6+1 by norm_num]
  apply ent_card_size (by norm_num)
  intro i hi j hj hij
  exact_mod_cast pc_width hb (ht i hi) (ht j hj) hij
