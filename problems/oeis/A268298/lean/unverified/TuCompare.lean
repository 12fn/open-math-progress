import TuHeight
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

set_option maxHeartbeats 800000 in
lemma tu_near {p k L Q U : ℕ} (hp : p.Prime) (hL : 1<L)
    (ho : Odd L) (h3 : ¬3∣L*p) (hU : U=3^(k+1)*L) (hQ : Q=tuQ (3^(k+1)) L)
    (hq : 256≤Q) (h1 : 256*Q≤p) (h2 : 256*Q≤U) (h3' : Q∣U)
    (hne : U≠p) (he : a (3^k*(L*p))=1) : TuNear p U Q := by
  have ht : 0<3^(k+1) := by positivity
  have hodd := ho.mul (hp.odd_of_ne_two (by omega))
  obtain ⟨u,v,hu,huq⟩ := tu_max (p:=p) hL (show tuQ (3^(k+1)) L≤p by omega) ht
  rw [←hQ] at huq
  have hsmall (x y : ℕ) (hxy : x*y=L*p) (hxp : x≠p) (hxu : x≠u) :
      min (3^(k+1)*y) x < Q := by
    have hh := tu_height (t:=3^(k+1)) hp hL hxy hxp
    rw [←hQ] at hh
    refine hh.lt_of_ne fun h => hxu ?_
    have hj := min_inj ht (dvd_pow_self _ (by omega)) h3
    have h' : (x,y)=(u,v) := hj (Nat.mem_divisorsAntidiagonal.mpr ⟨hxy,hodd.pos.ne'⟩)
      (Nat.mem_divisorsAntidiagonal.mpr ⟨hu,hodd.pos.ne'⟩) (h.trans huq.symm)
    exact congrArg Prod.fst h'
  have hc : (3^(k+1)*L=max U p ∧ p=min U p) ∨ (3^(k+1)*L=min U p ∧ p=max U p) := by omega
  have hf : p*L=L*p := mul_comm _ _
  have hlt : min U p+1 < max U p := by
    have hao : Odd U := hU.symm ▸ ((by decide : Odd 3).pow.mul ho)
    obtain ⟨a,ha⟩ := hao
    obtain ⟨b,hb⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hw := separated_window hodd h3 hf hu hc huq hq (by omega) (by omega) (by omega) hsmall he
  have hsmall' (x y : ℕ) (hxy : x*y=L*p) (hxp : x≠p) (hxu : x≠u) :
      min (3^(k+1)*y) x ≤ Q-2 := by
    have odd {a b : ℕ} (h : a*b=L*p) : Odd (min (3^(k+1)*b) a) := by
      obtain ⟨h₁,h₂⟩ := Nat.odd_mul.mp (h.symm ▸ hodd)
      rcases min_choice (3^(k+1)*b) a with h|h
      · rw [h];exact (by decide : Odd 3).pow.mul h₂
      rw [h];exact h₁
    obtain ⟨c,hc⟩ := odd hxy
    obtain ⟨d,hd⟩ := odd hu
    have := hsmall x y hxy hxp hxu
    omega
  have hs : 9*Q^2 ≤ max U p*min U p := by
    rw [max_mul_min]
    nlinarith [Nat.mul_le_mul (by omega : 9*Q≤U) (by omega : Q≤p)]
  have hh := two_term_compare hodd.pos h3 hf hu hc huq (by omega) (by omega) (by omega)
    hlt hs hsmall' he
  have hP : max U p*min U p=Q*(U/Q*p) := by rw [max_mul_min,←mul_assoc,Nat.mul_div_cancel' h3']
  rw [mag_prod (by omega) hP,←hU,tmG_exact (by omega) (by omega) hlt] at hh
  exact ⟨h1,hw.2.1,by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
