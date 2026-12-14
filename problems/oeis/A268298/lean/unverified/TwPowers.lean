import TwFiber
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

theorem central_many (D A B : ℕ) :
    ∀ᶠ c : ℕ in atTop, ∀ k L R : ℕ, 1<L*R → ¬3 ∣ L*R →
      min (3^(k+1)) (L*R).minFac ≤ D → L.divisors.card≤B →
      (c*D+1)^2 ≤ 3^(k+1)*(L*R) → a (3^k*(L*R))=1 →
      ∃ S ⊆ R.divisors, A<S.card ∧ ∀ x ∈ S, ∀ y ∈ S, x≤4*c^2*y := by
  let T := Finset.Icc 2 D
  have hh : ∀ᶠ c : ℕ in atTop, ∀ d ∈ T, ∀ k M : ℕ, 1<M → ¬3∣M →
      (3^(k+1)=d ∨ d.Prime ∧ d∣M) → c*d<Nat.sqrt (3^(k+1)*M) →
      a (3^k*M)=1 → B*A < (twBand (Nat.sqrt (3^(k+1)*M)) c M).card :=
    (eventually_all_finset _).mpr fun d hd => central_divisors (mem_Icc.mp hd).1 _
  filter_upwards [hh] with c hc k L R hM h3 hD hb hq he
  obtain ⟨d,hd,hd'⟩ : ∃ d ∈ T, 3^(k+1)=d ∨ d.Prime ∧ d∣L*R := by
    rcases min_le_iff.mp hD with ht|hp
    · exact ⟨_,mem_Icc.mpr ⟨(tm_three k).le,ht⟩,.inl rfl⟩
    have h := Nat.minFac_prime hM.ne'
    exact ⟨_,mem_Icc.mpr ⟨h.two_le,hp⟩,.inr ⟨h,Nat.minFac_dvd _⟩⟩
  rw [sq] at hq
  exact tw_fiber (Nat.zero_lt_of_lt hM) hb (hc d hd k (L*R) hM h3 hd'
    (lt_of_le_of_lt (Nat.mul_le_mul_left c (mem_Icc.mp hd).2) (Nat.le_sqrt.mpr hq)) he)

theorem uniform_large_power (D B : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ k L r : ℕ, 0<L → 0<r → ¬3∣L*p^r →
      min (3^(k+1)) (L*p^r).minFac ≤ D → L.divisors.card≤B → a (3^k*(L*p^r))≠1 := by
  obtain ⟨c,hc⟩ := (central_many D 1 B).exists
  filter_upwards [eventually_ge_atTop ((c*D+1)^2),eventually_gt_atTop (4*c^2)]
    with p hq hp hp' k L r hL hr h3 hD hb he
  have hM : p≤L*p^r := (Nat.le_self_pow hr.ne' p).trans (Nat.le_mul_of_pos_left _ hL)
  obtain ⟨S,hs,hcard,h⟩ := hc k L (p^r) (hp'.one_lt.trans_le hM) h3 hD hb
    ((hq.trans hM).trans (Nat.le_mul_of_pos_left _ (by positivity))) he
  have hn : ∀ x ∈ S, ∀ y ∈ S, ¬x<y := by
    intro x hx y hy hlt
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hp (Nat.pos_of_mem_divisors (hs hx))))
      ((tw_pow_le hp' (hs hx) (hs hy) hlt).trans (h y hy x hx))
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hcard
  exact hxy (by have := hn x hx y hy;have := hn y hy x hx;omega)
