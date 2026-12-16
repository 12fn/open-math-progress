import TuCompare
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tu_rough {k L C p : ℕ} (hc : 0<C) (hL : 1<L)
    (ht : 256*C≤3^(k+1)) (hm : 256*C≤L.minFac) (h3 : ¬3∣L)
    (hp : p.Prime) (hu : 3^(k+1)*L≤C*p) (he : a (3^k*(L*p))=1) :
    TuNear p (3^(k+1)*L) (tuQ (3^(k+1)) L) ∧
      ((p<3^(k+1)*L ∧ L.minFac≤3^(k+1)) ∨ (3^(k+1)*L<p ∧ 3^(k+1)<L.minFac)) := by
  let Q := tuQ (3^(k+1)) L
  obtain ⟨hq,h1,h2⟩ := tu_size hc hL ht hm
  have h4 : 256*Q≤p := by
    apply (Nat.mul_le_mul_left_iff hc).mp
    rw [←mul_assoc,mul_comm C]
    exact h1.trans hu
  have h5 : 256*Q≤3^(k+1)*L := le_trans (Nat.mul_le_mul_right _ (by omega)) h1
  have h0 : 256≤Q := hq
  have hl : L<p := by have : L≤Q := le_max_left _ _; omega
  have hp3 : ¬3∣p := fun h => (hp.eq_one_or_self_of_dvd 3 h).elim (by decide) (by omega)
  have h3' : ¬3∣L*p := fun h => (Nat.prime_three.dvd_or_dvd h).elim h3 hp3
  have hn : 3^(k+1)*L≠p := fun h => hp3 (h ▸ dvd_mul_of_dvd_left
    (dvd_pow_self 3 (by omega : k+1≠0)) _)
  have ho := odd_of_large_minFac (show 20≤L.minFac by omega)
  refine ⟨tu_near hp hL ho h3' rfl rfl hq h4 h5 h2 hn he,?_⟩
  rcases lt_or_gt_of_ne hn with h|h
  · exact .inr ⟨h,larger_minFac hp hL ho h3 h he⟩
  exact .inl ⟨h,middle_odd_factor (s:=0) hp hL ho h3 hl h (by simpa using he)⟩

theorem rough_prime_unique {k L C p q : ℕ} (hc : 0<C) (hL : 1<L)
    (ht : 256*C≤3^(k+1)) (hm : 256*C≤L.minFac) (h3 : ¬3∣L)
    (hp : p.Prime) (hu : 3^(k+1)*L≤C*p) (he : a (3^k*(L*p))=1)
    (hq : q.Prime) (hv : 3^(k+1)*L≤C*q) (hf : a (3^k*(L*q))=1) : p=q := by
  obtain ⟨h1,h1'⟩ := tu_rough hc hL ht hm h3 hp hu he
  obtain ⟨h2,h2'⟩ := tu_rough hc hL ht hm h3 hq hv hf
  obtain ⟨h4,_,h5⟩ := tu_size hc hL ht hm
  have h6 := Nat.le_of_dvd (by positivity : 0<3^(k+1)*L) h5
  rcases lt_trichotomy p q with h|h|h
  · exact False.elim (tu_unique (by omega) h6 h1 h2 h (by omega))
  · exact h
  exact False.elim (tu_unique (by omega) h6 h2 h1 h (by omega))
