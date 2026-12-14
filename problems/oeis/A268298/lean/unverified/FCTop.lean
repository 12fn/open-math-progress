import FCLevel
open Finset OMA.S_oeis_a268298
namespace A268298

def fcTop (T n : ℕ) : Prop :=
  ∃ M k : ℕ, M ≤ 2*T ∧ 2*M < 3*3^(k+1) ∧ 3^(k+1) < M ∧ n=3^k*M

lemma fc_top_unique {M i j : ℕ} (hi : 2*M < 3*3^(i+1)) (hj : 3^(j+1) < M) :
    j ≤ i := by
  by_contra! h
  have h1 : 3*3^(i+1) ≤ 3^(j+1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma fc_top_card {T : ℕ} {S : Finset ℕ} (hs : ∀ n ∈ S, fcTop T n) :
    (S.card:ℝ) ≤ 2*T+1 := by
  apply (ent_cover (range (2*T+1)) (fun M n => ∃ k : ℕ, 2*M < 3*3^(k+1) ∧
    3^(k+1) < M ∧ n=3^k*M) (fun _ => 1) ?_ ?_).trans
  · simp
  · intro n hn
    obtain ⟨M,k,hM,h⟩ := hs n hn
    exact ⟨M,mem_range.mpr (Nat.lt_succ_of_le hM),k,h⟩
  intro M _ V hv
  exact_mod_cast card_le_one.mpr (by
    intro a ha b hb
    obtain ⟨i,hi,hi',rfl⟩ := hv a ha
    obtain ⟨j,hj,hj',rfl⟩ := hv b hb
    rw [le_antisymm (fc_top_unique hj hi') (fc_top_unique hi hj')])

lemma fc_top_or_large {T p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p<q) (h3 : ¬3 ∣ p*q) (he : a (3^k*(p*q))=1)
    (hu : 3*(3^k*(p*q)) ≤ T^2) :
    fcTop T (3^k*(p*q)) ∨ 3*(3^k*(p*q)) ≤ 1024*q^2 := by
  have h1 := hp.one_lt
  have h2 := hq.one_lt
  rw [← mul_assoc 3,← pow_succ'] at hu ⊢
  by_cases hh : 20 ≤ p
  · rcases (semiprime_window hp hq hh hpq he).2 with h|h
    · left
      have h3' := Nat.mul_le_mul_right (p*q) h.1.le
      have hm : p*q ≤ 2*T := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
        nlinarith only [h3',hu,Nat.zero_le (T^2)]
      exact ⟨p*q,k,hm,h.1,h.2,rfl⟩
    right
    nlinarith [Nat.mul_le_mul_right q h.1.le]
  right
  have ht : 2*3^(k+1) < 5*(p*q) := lt_of_not_ge fun h =>
    high_cofactor_gap (by nlinarith : 1 < p*q) h3 h he
  have hq' : 3^(k+1) ≤ 50*q := by nlinarith
  have h3' : 3^(k+1)*p ≤ 1024*q := by nlinarith
  rw [← mul_assoc,sq,← mul_assoc]
  exact Nat.mul_le_mul_right _ h3'
