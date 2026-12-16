import SRBitsEnt
open Finset OMA.S_oeis_a268298
namespace A268298

lemma sr_mag {p q t k : ℕ} (hp : p.Prime) (hq : q.Prime) (hp' : 256 ≤ p)
    (ht : t=3^(k+1)) (hpt : p<t) (htq : t<q)
    (hl : 2*t<t*p+1-q) (he : a (3^k*(p*q))=1) :
    mag (t*p*q) p + mag (t*p*q) q = mag (t*p*q) t := by
  have h := semi_variable (k:=k) hp hq (by omega) (by omega) (by omega)
  have hh : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  rw [← ht,he,sub_self,G_F hp.one_lt (by nlinarith),G_F hq.one_lt (by omega),
    G_swap t,G_F (by omega : 1<t) (by nlinarith), F_odd _ (hp.odd_of_ne_two (by omega)),
    F_odd _ (hq.odd_of_ne_two (by omega)),F_odd _ hh] at h
  rw [mag_prod hp.pos (show t*p*q=p*(t*q) by ring),
    mag_prod hq.pos (show t*p*q=q*(t*p) by ring),
    mag_prod (by omega : 0<t) (show t*p*q=t*(p*q) by ring)]
  omega

lemma sr_entropy {p q t k : ℕ} (hp : p.Prime) (hq : q.Prime) (hp' : 256 ≤ p)
    (ht : t=3^(k+1)) (hpt : p<t) (htq : t<q)
    (hl : 2*t<t*p+1-q) (he : a (3^k*(p*q))=1) :
    |entDiff 1 p t q| ≤ 4*Real.log (2*(t*p*q:ℕ):ℝ) := by
  have hm := sr_mag hp hq hp' ht hpt htq hl he
  have h1 : 18*t^2 ≤ t*p*q := by
    calc
      _ = t*18*t := by ring
      _ ≤ _ := by gcongr;omega
  have ht0 : 0<t := by omega
  have h2 := mag_total_four ht0 h1
  have h3 := single_le_sum (f:=mag (t*p*q)) (fun i _ => Nat.zero_le _)
    (show p ∈ Ico 1 t from mem_Ico.mpr ⟨hp.pos,hpt⟩)
  have h4 : 0<t*p*q := Nat.mul_pos (Nat.mul_pos ht0 hp.pos) hq.pos
  have h5 : mag (t*p*q) t ≤ 4*(t*p*q)*mag (t*p*q) q := by
    nlinarith [Nat.mul_le_mul_right (mag (t*p*q) q) h4]
  have h6 : mag (t*p*q) q ≤ 4*(t*p*q)*mag (t*p*q) t := by
    nlinarith [Nat.mul_le_mul_right (mag (t*p*q) t) h4]
  have ha : t < p*q := by nlinarith
  have hb : q < p*t := by rw [mul_comm];omega
  have hx : t*p*q=t*(p*q) := by ring
  have hy : t*p*q=q*(p*t) := by ring
  have h7 := ent_rate_cmp ht0 ha hq.pos hb hx hy h5
  have h8 := ent_rate_cmp hq.pos hb ht0 ha hy hx h6
  simp only [entDiff,one_mul, Nat.cast_mul] at h7 h8 ⊢
  exact abs_le.mpr ⟨by linarith only [h8],h7⟩
