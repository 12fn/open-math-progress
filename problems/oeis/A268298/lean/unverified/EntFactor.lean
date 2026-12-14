import EntRate
open Finset OMA.S_oeis_a268298
namespace A268298


structure EntPair (N : ℕ) (L : ℝ) (g h x y : ℕ) : Prop where
  gpos : 0 < g
  xpos : 0 < x
  xy : x < y
  low : g*y < h*x
  high : h*x < 18*(g*y)
  bound : g*y*(h*x) ≤ N
  near : |entDiff g h x y| ≤ L

lemma mag_factor {P a b : ℕ} (_hp : 0 < P) (h : magClose P a b) :
    ∃ g h x y : ℕ, P=g*y*(h*x) ∧ a=g*x ∧ b=g*y ∧ 0 < g ∧ 0 < x ∧ x < y := by
  obtain ⟨ha,hab,haP,hbP,_⟩ := h
  let g := Nat.gcd a b
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hx : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hx0 : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg
  have hxy : a/g < b/g := (Nat.mul_lt_mul_left hg).mp (by rwa [hx,hy])
  have hcop : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨v,hv⟩ := hbP
  have hd : a/g ∣ b/g*v := by
    apply (mul_dvd_mul_iff_left hg.ne').mp
    rw [hx,← mul_assoc,hy,← hv];exact haP
  obtain ⟨u,hu⟩ := hcop.dvd_of_dvd_mul_left hd
  exact ⟨g,u,a/g,b/g,by rw [hy,mul_comm u,← hu,← hv],hx.symm,hy.symm,hg,hx0,hxy⟩

lemma ent_from_close {P N a b : ℕ} {L : ℝ} (hp : 0 < P) (hN : P ≤ N)
    (hL : 4*Real.log (2*P:ℝ) ≤ L) (h : magClose P a b) :
    ∃ g h x y : ℕ, P=g*y*(h*x) ∧ EntPair N L g h x y := by
  obtain ⟨g,v,x,y,he,rfl,rfl,hg,hx,hxy⟩ := mag_factor hp h
  obtain ⟨ha,hab,_,_,hb,hp',hm,hm'⟩ := h
  have hb0 : 0 < g*y := by omega
  rw [he,Nat.mul_div_cancel_left _ hb0] at hb
  have hu : v*x < 18*(g*y) := by
    apply (Nat.mul_lt_mul_left hb0).mp
    rw [← he];nlinarith
  have ha' := hab.trans (hb.trans (Nat.mul_lt_mul_of_pos_left hxy (by
    exact Nat.pos_of_mul_pos_right (hb0.trans hb))))
  have he' : P=g*x*(v*y) := by rw [he];ring
  refine ⟨g,v,x,y,he,hg,hx,hxy,hb,hu,he ▸ hN,?_⟩
  unfold entDiff
  rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]
  exact abs_le.mpr ⟨by linarith [(ent_rate_cmp hb0 hb ha ha' he he' hm').trans hL],
    (ent_rate_cmp ha ha' hb0 hb he' he hm).trans hL⟩

