import LongCheck
open Finset OMA.S_oeis_a268298
namespace A268298

theorem long_top {p k W j r : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hpj : 3^(j+2) ≤ p) (hj : 5 ≤ 3^(j+1)) (hr' : 2 ≤ r)
    (hc : p ≡ 2 [MOD 3]) (hw : 0 < W) (hW : 3^j ∣ W)
    (hi : ∀ i, 0 < i → i < r → i ∣ W) (hr : 2*r ∣ W) (hd : 9 ∣ W/(2*r))
    (ht : ∀ x : Fin 9, x.val%3=2 → longValue (3^(j+2)) x.val W r % 3^(j+2) ≠ 0)
    (hl : 2*p^r<3*3^(k+1)) : a (3^k*p^r) ≠ 1 := by
  intro he
  have h3 : ¬3 ∣ p := by rw [Nat.ModEq] at hc;omega
  obtain ⟨b,hb,hs,hu⟩ := tall_fine hp hp' hr' hj hpj hl he
  have hf := long_front hp.one_lt (by omega) hb hr' hs hi
  have hi' := inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel hr'])
  rw [Nat.sub_add_cancel hr'] at hi'
  rw [hi'.2] at hf
  have hm := geo_end_precise (by omega) hb (by omega : 3^(k+1) ≤ p^r+1) hu
  rw [Nat.cast_pow p] at hm
  have hv := dvd_trans (by decide : (3:ℤ) ∣ 9) (geoLast_nine h3 hd)
  have he' : F (p^r) (3^(k+1))*((p:ℤ)^W-1) ≡
      (↑(3^(k+1):ℕ):ℤ)*geoLast p W r [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+2)] := by
    rw [Int.modEq_iff_dvd,← geoLast_eq (p:=p) hr]
    obtain ⟨v,hv⟩ := hv
    obtain ⟨u,hu⟩ := hm.dvd
    rw [hv,pow_succ (3:ℤ) (j+1)]
    exact ⟨u*v,by linear_combination 3*v*hu⟩
  exact long_nonzero hc hw hW hi hr ht (stride_cancel (by positivity) hf he')
#print axioms long_top

theorem top_three_left {p k r : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=423 ∨ r=3591) := by
  obtain ⟨hc,h⟩ := top_seven hp hp' hr hl he
  refine ⟨hc,?_⟩
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · exact (long_top (j:=4) (W:=longW133) (r:=133) hp (by omega) (by omega)
      (by decide) (by decide) hc (by decide) (by decide)
      (fun i hi hu => long_factor_133 ⟨i,hu⟩ hi)
      (by decide) (by decide) long_test_133 hl he).elim
  · exact (long_top (j:=4) (W:=longW141) (r:=141) hp (by omega) (by omega)
      (by decide) (by decide) hc (by decide) (by decide)
      (fun i hi hu => long_factor_141 ⟨i,hu⟩ hi)
      (by decide) (by decide) long_test_141 hl he).elim
  · exact (long_top (j:=5) (W:=longW399) (r:=399) hp (by omega) (by omega)
      (by decide) (by decide) hc (by decide) (by decide)
      (fun i hi hu => long_factor_399 ⟨i,hu⟩ hi)
      (by decide) (by decide) long_test_399 hl he).elim
  · omega
  · exact (long_top (j:=6) (W:=longW1197) (r:=1197) hp (by omega) (by omega)
      (by decide) (by decide) hc (by decide) (by decide)
      (fun i hi hu => long_factor_1197 ⟨i,hu⟩ hi)
      (by decide) (by decide) long_test_1197 hl he).elim
  · omega
#print axioms top_three_left
