import TgClose
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

theorem twin_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q=p+2) (k : ℕ) :
    a (3^k*(p*q))≠1 := by
  have hp' := hp.two_le
  by_cases h5 : 5≤p
  · exact fun he => tg_twin h (tg_close hp hq h5 (by omega) (by omega) he).2.2.2
  interval_cases p
  · rw [h] at hq;norm_num at hq
  · rw [← mul_assoc,←pow_succ]
    exact prime_cofactor hq (by omega) _
  norm_num at hp

lemma tg_square_gap {p q z : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p<q)
    (hl : 2*q<p*q+1-z^2) (hu : 2*(p*q+1-z^2)<5*q) :
    6*p < (q-p)^2+2*(q-p)+12 := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  have h1 : z < i+j := by
    by_contra! h
    nlinarith [Nat.sub_add_cancel (show z^2 ≤ (2*i+1)*(2*j+1)+1 by omega),
      Nat.pow_le_pow_left h 2,Nat.mul_le_mul (show i≤j by omega) (show i≤j by omega)]
  have h3 : z^2+2*(i+j)≤(i+j)^2+1 := by nlinarith
  let d := 2*j+1-(2*i+1)
  have hd : d+2*i=2*j := by unfold d;omega
  change 6*(2*i+1)<d^2+2*d+12
  have he : d^2+8*i*j=4*j^2+4*i^2 := by
    nlinarith [congrArg (fun n : ℕ => n^2) hd,congrArg (fun n => n*i) hd]
  nlinarith [Nat.sub_add_cancel (show z^2 ≤ (2*i+1)*(2*j+1)+1 by omega)]

theorem semiprime_even_gap {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p<q) (hp' : 256≤p) (he : a (3^k*(p*q))=1)
    (ht : q<3^(k+1)) (hk : Even (k+1)) : 6*p < (q-p)^2+2*(q-p)+12 := by
  have hh := semiprime_tight hp hq hpq hp' (by omega) he
  obtain ⟨i,hi⟩ := hk
  dsimp only at hh
  rcases hh with ⟨_,h,_⟩|⟨_,h,_⟩|⟨_,hl,hu⟩
  · exact (not_lt.mpr (Nat.le_mul_of_pos_right _ hp.pos) (h.trans ht)).elim
  · omega
  rw [hi,pow_add,←sq] at hl hu
  exact tg_square_gap (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega)) hpq hl hu
