import CubeSize
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxHeartbeats 800000 in
lemma small_cube_check : ∀ i : Fin 15, ∀ j : Fin 17,
    let p := 18*i.val+7
    let t := 3^j.val
    2*p^3 < 3*t → t < p^3 → ¬ p ∣ t+t/p ∧ ¬ p ∣ t-1 := by decide +kernel

lemma cube_big {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^3)=1) : 256 ≤ p := by
  by_contra! h
  have hc := cofactor_cube_digit hp hp3 he
  rw [Nat.ModEq] at hc
  have hp2 : p ≠ 2 := by omega
  have ht : 2*p^3 < 3*3^(k+1) := lt_of_not_ge fun h =>
    cofactor_cubic hp hp3 (by decide : 0 < 3) h he
  have hlt : 3^(k+1) < p^3 := (inner_endpoint (r:=1) hp hp3 hp2 he).1
  have h17 : k+1 < 17 := by
    by_contra! hn
    have := Nat.pow_le_pow_left h.le 3
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hn
    omega
  obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2
  have hh := small_cube_check ⟨p/18,by omega⟩ ⟨k+1,h17⟩
  dsimp only at hh
  rw [show 18*(p/18)+7=p by omega] at hh
  obtain ⟨h1,h2⟩ := hh ht hlt
  rcases (pure_odd_obstruction (s:=1) hp hp3 hp2 (by decide) he).2 with h|⟨w,hw,_⟩
  · exact h1 h.1
  exact h2 ⟨w,by simpa using hw⟩
#print axioms cube_big

lemma cube_equation {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^3)=1) :
    let t := 3^(k+1)
    t < p^3 ∧ 2*p^3 < 3*t ∧
    (t*p^2).choose (p-1)+(t*p).choose (p^2-1) = (p^3).choose (p^3+1-t) ∧
    2*p^2 < p^3+1-t ∧ 2*(p^3+1-t) < 5*p^2 := by
  let t := 3^(k+1)
  have hp' := cube_big hp hp3 he
  have hp0 := hp.pos
  have ho := hp.odd_of_ne_two (by omega)
  have ht : 2*p^3 < 3*t := lt_of_not_ge fun h =>
    cofactor_cubic hp hp3 (by decide : 0 < 3) h he
  obtain ⟨hlt,hinner⟩ := inner_endpoint (r:=1) hp hp3 (by omega) he
  change t < p^3 at hlt
  have ht0 : 0 < t := by unfold t;positivity
  have hp2 : 256 ≤ p^2 := by nlinarith
  have hp3' : 256*p^2 ≤ p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp']
  have h1 : p+1 < t*p^2 := by nlinarith [Nat.le_mul_of_pos_left (p^2) ht0]
  have h2 : p^2+1 < t*p := by nlinarith [Nat.le_mul_of_pos_right t hp0]
  change inner p 1 t 1 = F (p^3) t at hinner
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    pow_one,one_mul] at hinner
  rw [G_F hp.one_lt h1,G_F (by omega : 1 < p^2) h2,F_odd _ ho,F_odd _ ho.pow,
    F_odd _ ((show Odd 3 by decide).pow (n:=k+1)),
    Nat.choose_symm_of_eq_add (show p^3=t-1+(p^3+1-t) by omega)] at hinner
  have heq : (t*p^2).choose (p-1)+(t*p).choose (p^2-1) = (p^3).choose (p^3+1-t) := by
    exact_mod_cast hinner
  have h9 : 9*p^2 ≤ t*p := by nlinarith [Nat.le_mul_of_pos_right t hp0]
  have hm := mag_total (P:=p^2*(t*p)) (by positivity : 0 < p^2)
    (by nlinarith [Nat.mul_le_mul_left (p^2) h9])
  have hsmall := lt_of_le_of_lt (single_le_sum (f:=mag (p^2*(t*p))) (fun _ _ => Nat.zero_le _)
    (mem_Ico.mpr ⟨hp0,(by nlinarith : p < p^2)⟩)) hm
  rw [mag_prod hp0 (show p^2*(t*p)=p*(t*p^2) by ring),mag_prod (by positivity : 0 < p^2) rfl] at hsmall
  exact ⟨hlt,ht,heq,cube_size_lower (h:=p^3+1-t) hp' hlt (by omega) (by omega),
    cube_size_upper (h:=p^3+1-t) hp' ho hlt ht (by omega) (by omega)⟩
#print axioms cube_equation
