import TaGrow
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma ta_common {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hp' : 256≤p) (he : a (3^k*(p*q))=1) {x y : ℕ}
    (h : (x=3^(k+1) ∧ y=q) ∨ (x=q ∧ y=3^(k+1))) (hx : p<x) (hxy : x≤y)
    (hy : y+x≤p*x) (ℓ : ℕ) (_hl : ℓ.Prime) (h1 : ℓ ∣ (p*x).choose (y-1))
    (h2 : ℓ ∣ (p*y).choose (x-1)) : ℓ ∣ (x*y).choose (p-1) := by
  have ht : Odd (3^(k+1) : ℕ) := (by decide : Odd 3).pow
  have ho := hq.odd_of_ne_two (by omega)
  have hm := semi_variable (k:=k) hp hq (by omega) (by omega) hpq
  rw [he,sub_self,G_swap (3^(k+1)) (p*q),mul_comm (3^(k+1)) p] at hm
  have ox : Odd x := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have oy : Odd y := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have hf : G (x*y) p = G (p*y) x - G (p*x) y ∨ G (x*y) p = G (p*x) y - G (p*y) x := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left;omega
    · right;rw [mul_comm x];omega
  rw [G_F hp.one_lt (by nlinarith),G_F (by omega : 1<x) (by nlinarith),G_F (by omega : 1<y)
      (by omega), F_odd _ (hp.odd_of_ne_two (by omega)),F_odd _ ox,F_odd _ oy] at hf
  have hu : (ℓ:ℤ) ∣ ((p*x).choose (y-1):ℤ) := by exact_mod_cast h1
  have hv : (ℓ:ℤ) ∣ ((p*y).choose (x-1):ℤ) := by exact_mod_cast h2
  have hw : (ℓ:ℤ) ∣ ((x*y).choose (p-1):ℤ) := by
    rcases hf with hf|hf <;> rw [hf]
    · exact dvd_sub hv hu
    · exact dvd_sub hu hv
  exact_mod_cast hw

theorem fixed_semiprime_large {p : ℕ} (hp : p.Prime) (hp' : 256≤p) :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ k : ℕ, a (3^k*(p*q))≠1 := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ta_common_large hp')
  filter_upwards [eventually_gt_atTop (2*(B+p)*p),eventually_gt_atTop (B+p)] with q hq0 hq1 hq k he
  have hpq : p<q := by omega
  let t := 3^(k+1)
  have hw := (semiprime_window hp hq (by omega) hpq he).2
  have ht : B+p<t := by
    change (2*(p*q)<3*t ∧ _) ∨ (_ ∧ 2*q<3*(t*p)) at hw
    by_contra! hh
    rcases hw with hw|hw
    · nlinarith [hw.1]
    · nlinarith [hw.2,Nat.mul_le_mul_right p hh]
  have h := semiprime_tight hp hq hpq hp' (by omega : 256≤t) he
  change (t<p ∧ _) ∨ (p<t ∧ t<q ∧ 2*t<t*p+1-q ∧ 2*(t*p+1-q)<5*t) ∨
    (q<t ∧ 2*q<p*q+1-t ∧ 2*(p*q+1-t)<5*q) at h
  rcases h with ⟨hf,_⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3⟩
  · omega
  · rw [mul_comm t p] at h3 h4
    exact hB t (by omega) q (by omega) (by omega)
      (ta_common hp hq hpq hp' he (.inl ⟨rfl,rfl⟩) h1 h2.le (by omega))
  · exact hB q (by omega) t (by omega) (by omega)
      (ta_common hp hq hpq hp' he (.inr ⟨rfl,rfl⟩) hpq h1.le (by omega))
