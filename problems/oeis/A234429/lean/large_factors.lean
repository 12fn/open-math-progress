import brun

open Finset OMA.S_oeis_a234429
namespace A234429

lemma brun_power_parameter (v : ℕ) :
    (4*v+6) * (2^v)^(4*v+5) * (2*2^v) ≤ 2^(10*(v+1)^2) := by
  have h1 : 4*v+6 ≤ (2:ℕ)^(4*v+6) := (Nat.lt_pow_self (by decide)).le
  calc
    _ ≤ 2^(4*v+6) * (2^v)^(4*v+5) * (2*2^v) := by gcongr
    _ = 2^((4*v+6)+v*(4*v+5)+(1+v)) := by simp only [pow_add,pow_one,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem rough_progression_index (a d L v : ℕ) (hcop : a.Coprime d)
    (hL : 2^(10*(v+1)^2)<L) :
    ∃ i<L, ∀ p : ℕ, p.Prime → p≤2^v → ¬p∣a+d*i := by
  let q := (2:ℕ)^v
  have hq : 1≤q := by dsimp [q]; exact Nat.one_le_pow _ _ (by decide)
  have hq' : 1≤(q:ℝ) := by exact_mod_cast hq
  have hq0 : 0<(q:ℝ) := by linarith
  have hden : (2:ℝ)^(4*v+5)=32*(q:ℝ)^4 := by
    rw [pow_add,show 4*v=v*4 by omega,pow_mul]
    dsimp [q]
    push_cast
    ring
  have ht : (q+1:ℝ)^2/2^(4*v+5) ≤ 1/(2*(q:ℝ)) := by
    rw [hden,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (q+1:ℝ)^2≤(2*(q:ℝ))^2 := by gcongr; linarith
    have hp : (q:ℝ)^3≤(q:ℝ)^4 := pow_le_pow_right₀ hq' (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0≤2*(q:ℝ) by positivity)]
  have hsur : 1/(2*(q:ℝ)) ≤ 1/(q:ℝ)-(q+1:ℝ)^2/2^(4*v+5) := by
    have he : 1/(q:ℝ) = 1/(2*(q:ℝ))+1/(2*(q:ℝ)) := by field_simp; ring
    linarith
  have hc : ((4*v+6:ℕ):ℝ)*(q:ℝ)^(4*v+5)*(2*(q:ℝ)) < (L:ℝ) := by
    exact_mod_cast (brun_power_parameter v).trans_lt hL
  have hCard := (lt_div_iff₀ (by positivity : 0<2*(q:ℝ))).2 hc
  have h : ((4*v+5+1:ℕ):ℝ)*((q-1:ℕ)+1:ℝ)^(4*v+5) <
      (L:ℝ)*(1/((q-1:ℕ)+1:ℝ)-((q-1:ℕ)+2:ℝ)^2/2^(4*v+5)) := by
    have h1 : ((q-1:ℕ):ℝ)+1=(q:ℝ) := by exact_mod_cast (by omega : q-1+1=q)
    have h2 : ((q-1:ℕ):ℝ)+2=(q:ℝ)+1 := by linarith
    rw [h1,h2]
    refine hCard.trans_le ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hsur (Nat.cast_nonneg L)
  obtain ⟨i,hi,hp⟩ := sieve_survivor a d L (q-1) (4*v+5) hcop ⟨2*v+2,by omega⟩ h
  exact ⟨i,hi,fun p hpr hz => hp p hpr (by change p≤q at hz; omega)⟩

theorem exponential_rough_witness (s v : ℕ) (hs : 2000*(v+1)^2 ≤ s) (hm : s%3=1) :
    ∃ x : ℕ, x<10^(s/5) ∧ digitSum (x^2)=s ∧ ∀ p : ℕ, p.Prime → p∣x → 2^v<p := by
  have h0 : 1≤(v+1)^2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨a,d,k,hk,hlo,hhi,hc,_,hterms⟩ := same_sum_progression s (by omega) hm
  let g := (k-4)/2
  have hgl : 10*(v+1)^2≤g := by dsimp [g]; omega
  have hL : 2^(10*(v+1)^2) < (10:ℕ)^g := calc
    _ ≤ 2^g := Nat.pow_le_pow_right (by decide) hgl
    _ < _ := Nat.pow_lt_pow_left (by decide) (by dsimp [g]; omega)
  obtain ⟨i,hi,hp⟩ := rough_progression_index _ _ _ v hc hL
  obtain ⟨hx,he⟩ := hterms i hi
  refine ⟨_,hx.trans_le ?_,he,fun p hpr hd => lt_of_not_ge (fun h => hp p hpr h hd)⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end A234429
