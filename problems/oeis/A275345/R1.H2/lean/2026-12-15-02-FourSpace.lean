import FourLinear
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {s t a b x y w : Multiset ℕ} {u v : ℝ} {k : ℕ}

lemma MatchAt.four_product (h : MatchAt s t u) (g : MatchAt a b v)
    (ht : Quartet t) (ha : Quartet a)
    (hk : 1 ≤ k) (hd : 400*(k+1) ≤ t.sum) (he : 400*(k+1) ≤ a.sum) :
    rayRate s u 3 * rayRate b v 3 ≤
      rayRate t u 3 * rayRate a v 3 + 250*(1/2:ℝ)^k := by
  have hm := mul_le_mul_of_nonneg_right (h.four_error ht hk (ht.length hd))
    (rayRate_pos b g.hu 3).le
  have hn := mul_le_mul_of_nonneg_left (g.flip.four_error ha hk (ha.length he))
    (rayRate_pos t h.hu 3).le
  have hp := show 0 ≤ (1/2:ℝ)^k by positivity
  linarith [mul_le_mul_of_nonneg_right (h.flip.rate_bound 3) hp,
    mul_le_mul_of_nonneg_right (g.flip.rate_bound 3) hp]

lemma cross_rate (hs : s+b=w+x) (u v : ℝ) :
    rayRate s u 3 * rayRate b v 3 = sigPolyVal x 4 * rayRate w (u*v) 3 := by
  rw [← split_rate,← hs]
  unfold rayRate
  rw [sigPolyVal_add,Nat.cast_mul,mul_pow,mul_mul_mul_comm]

lemma MatchAt.four_space (h : MatchAt s t u) (g : MatchAt a b v)
    (hs : Quartet s) (ht : Quartet t) (ha : Quartet a) (hb : Quartet b)
    (hx : s+b=w+x) (hy : t+a=w+y) (hd : 400*(2*x.sum+11) ≤ s.sum)
    (he : 400*(2*x.sum+11) ≤ a.sum) : s+b=t+a := by
  let k := 2*x.sum+10
  have hk : 6 ≤ k := by unfold k; omega
  have hd' : 400*(k+1) ≤ s.sum := hd
  have he' : 400*(k+1) ≤ a.sum := he
  have hl := h.four_product g ht ha (by omega) (hd'.trans h.hd.le) he'
  have hr := h.flip.four_product g.flip hs hb (by omega) hd' (he'.trans g.hd.le)
  have hp := mul_le_mul (h.four_lower hs hk (hs.length hd'))
    (g.flip.four_lower hb hk (hb.length (he'.trans g.hd.le))) (by norm_num)
    (rayRate_pos s h.hu 3).le
  rw [cross_rate hx,cross_rate hy] at hl hr
  rw [cross_rate hx] at hp
  have h1 := hs.add hb
  have h2 := ht.add ha
  have h3 : (s+b).sum = (t+a).sum := by rw [Multiset.sum_add,Multiset.sum_add,h.hd,g.hd]
  rw [hx] at h1 h3
  rw [hy] at h2 h3
  rw [Multiset.sum_add,Multiset.sum_add] at h3
  by_contra hn
  have hm := h1.right.gap h2.right (by omega) (fun hxy => hn (by rw [hx,hy,hxy]))
    (rayRate_pos w (mul_pos h.hu g.hu) 3).le hl hr
  unfold k at hm
  rw [cancel_four_power] at hm
  linarith

end
end Granvik
