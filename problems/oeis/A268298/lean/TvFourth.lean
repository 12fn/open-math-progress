import TvPure
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

theorem fourth_root_level :
    ∃ A : ℝ, 0<A ∧ ∀ D : ℕ, 12≤D → ∀ S : Finset ℕ,
      (∀ n ∈ S, 3*n≤2^(4*D) ∧ a n=1 ∧ ∃ k M : ℕ, 1<M ∧ ¬3∣M ∧ n=3^k*M ∧
        (IsPrimePow M ∨ M.primeFactorsList.length≤2)) →
      (S.card:ℝ)≤A*2^D*D^2 := by
  obtain ⟨A,hA,ha⟩ := semiprime_fourth
  refine ⟨300000+15*A,by positivity,?_⟩
  intro D hd S hs
  have hR : 4096≤2^D := Nat.pow_le_pow_right (by decide : 0<2) hd
  have hD := (Nat.lt_two_pow_self (n:=D)).le
  apply le_trans _ (tv_final_bound (by exact_mod_cast (by omega : 1≤D))
    (by exact_mod_cast hD : (D:ℝ)≤2^D) hA)
  apply count_split (fun n => n≤2^(4*D) ∧ a n=1 ∧ ∃ k p r : ℕ, p.Prime ∧ 0<r ∧ n=3^k*p^r)
    (fun n => 3*n≤(2^D)^4 ∧ a n=1 ∧ ∃ k p q : ℕ,
      p.Prime ∧ q.Prime ∧ p<q ∧ ¬3∣p*q ∧ n=3^k*(p*q))
  · intro n hn
    obtain ⟨hu,he,k,M,hm,h3,heq,h⟩ := hs n hn
    rcases h.elim Or.inl (tv_classify hm) with h1|⟨p,q,hp,hq,hpq,rfl⟩
    · obtain ⟨p,r,hp,hr,rfl⟩ := (isPrimePow_nat_iff _).mp h1
      exact .inl ⟨by omega,he,k,p,r,hp,hr,heq⟩
    exact .inr ⟨by rw [←pow_mul,mul_comm D];exact hu,he,k,p,q,hp,hq,hpq,h3,heq⟩
  · intro T ht
    exact_mod_cast pure_level_card ht
  intro T ht
  have h := ha _ _ hR (by omega : 1≤D) hD le_rfl T ht
  push_cast at h
  exact h
