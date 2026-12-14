import RationalWin6
namespace FourSquareRefinement.RationalSum
open Finset Moment Weight Transfer
variable {p q N M U V L i j : ℕ} {P : Finset ℕ}
variable [Fact p.Prime]


lemma estimate (hp : 6400≤p) (ho : p%2=1) (hu : U<p) (h : Supply P M U)
    (hs : N*U<p) (hv : V<p) (hc : p≤V^64) (b : Bool) (k : ℝ) (hk : 0≤k) :
    k*(∑ z∈good P N,|line p b V z|)≤
      ((N:ℝ)*P.card+(10000+32^64)*k^64*V^32)*V := by
  have he := mean (ZMod.card p) hp ho (shifts p V) (by rwa [shifts_card hv])
    _ _ (inject (by omega) hu h hs) k hk
  rw [shifts_card hv] at he
  have hq : (good P N).card≤N*P.card := by rw [← pair_count];exact card_le_card (filter_subset _ _)
  apply le_trans _ (he.trans (by gcongr;exact_mod_cast hq))
  apply mul_le_mul_of_nonneg_left _ hk
  apply sum_le_sum
  rintro ⟨i,q⟩ hz
  have hq' : q∈P := (mem_product.mp (mem_filter.mp hz).1).2
  exact line_win (by omega) hv (h.prime q hq').pos ((h.upper q hq').trans_lt hu) _ _

lemma amplify (hp : 6400≤p) (ho : p%2=1) (hu : U<p) (h : Supply P M U)
    (hs : N*U<p) (hm : N≤M^2) (hv : V<p) (hc : p≤V^64)
    (b : Bool) (k : ℝ) (hk : 0≤k) :
    k*((P.card:ℝ)*V*|total (probe p b) N|)≤
      ((N:ℝ)*P.card+(10000+32^64)*k^64*V^32)*V+
      k*(N*V:ℝ)+k*((P.card:ℝ)*V*(8*U*V)) := by
  have ht := move (bounded_probe (p:=p) b) N h.upper V
  have hh := trim h hm (line_bound (p:=p) b V)
  have he := estimate hp ho hu h hs hv hc b k hk
  change (P.card:ℝ)*V*|total (probe p b) N|≤|∑ z∈pairs P N,line p b V z|+_ at ht
  linarith only [mul_le_mul_of_nonneg_left ht hk,mul_le_mul_of_nonneg_left hh hk,he]

end FourSquareRefinement.RationalSum
