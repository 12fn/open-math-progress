import TzGroup
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tz_out {C d : ℕ} (hc : 0<C) (hd : 1<d) :
    ∀ᶠ B : ℕ in atTop, ∀ {p k n L U : ℕ} (r : TmRow k n),
      B≤p → 18*d<p → U≤C*p → p≤18*U → U=3^(k+1)*L → r.M=L*p →
      (3^(k+1)=d ∨ d.Prime ∧ d∣r.M) →
      ∀ i, (∀ j, |r.W j|≤|r.W i|) → ∀ j, j∉tzGood p B r →
        (4:ℤ)*↑(U*p:ℕ)*|r.W j| < |r.W i| := by
  filter_upwards [tz_small hc (show 0<100*d by positivity)] with B hb p k n L U r
    hp hp' hu hu' hU he hm i hi j hj
  have hh := tz_max r hd hp' hm he hU hu' i hi
  obtain ⟨hx,hy,_,hw⟩ := tz_mag r j
  obtain ⟨hm0,_,hm'⟩ := tz_m hx hy
  have hy' : 0<r.y j := by omega
  have h1 : r.y j*tzM (r.x j) (r.y j) ≤ C*p^2 := by
    calc
      _ ≤ r.y j*r.x j := Nat.mul_le_mul_left _ (by unfold tzM;omega)
      _ = U*p := by rw [mul_comm,←tm_row_factor r j,he,hU,mul_assoc]
      _ ≤ C*p^2 := by nlinarith [Nat.mul_le_mul_right p hu]
  have h2 := hb p _ _ hp hy' hm0 h1 (lt_of_not_ge fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))
  have h3 : (8*(C:ℤ)*p^2*((r.y j).choose (tzM (r.x j) (r.y j)):ℤ))^(100*d)<2^p :=
    by exact_mod_cast h2
  have h4 := lt_of_pow_lt_pow_left₀ _ (by positivity : 0≤|r.W i|) (h3.trans_le hh)
  apply lt_of_le_of_lt _ h4
  rw [hm'] at hw
  have h5 : (U:ℤ)*p≤C*p^2 := by exact_mod_cast (show U*p≤C*p^2 by nlinarith)
  rw [Nat.cast_mul]
  calc
    _ ≤ 4*(C*(p:ℤ)^2)*(2*↑((r.y j).choose (tzM (r.x j) (r.y j)))) := by gcongr
    _ = _ := by ring
