import UniformPhase
import Verified
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open Sift (badCount bad_even)
open OMA.S_oeis_a270706

def signed (n H B : ℕ) : Finset ℤ := by
  classical
  exact (Icc (-(5*H:ℤ)) (5*H:ℤ)).filter (fun x => x ≠ 0 ∧ ¬ (5:ℤ) ∣ shift n x ∧
    ∀ p ∈ small B, ¬(p:ℤ) ∣ shift n x)

lemma signed_info {n H B : ℕ} {x : ℤ} (h : fits n H B) (hx : x ∈ signed n H B) :
    x ≠ 0 ∧ 1 < shift n x ∧ Even (badCount (shift n x).toNat) := by
  classical
  obtain ⟨hx',hx,_,_⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx'
  have h1 : x^2 ≤ (5*(H:ℤ))^2 := by nlinarith
  have h2 : x^4 < n := by
    have h0 : (5*(H:ℤ))^4 < n := by exact_mod_cast h.2.1
    nlinarith [pow_le_pow_left₀ (sq_nonneg x) h1 2]
  have h3 : x^3 ≤ x^4 := by
    rcases lt_or_ge x 0 with he|he
    · have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) he.le
      nlinarith [sq_nonneg (x^2)]
    · nlinarith [mul_nonneg (show 0 ≤ x^3 by positivity) (by omega : 0 ≤ x-1)]
  have hm : 1 < shift n x := by unfold shift;nlinarith
  exact ⟨hx,hm,bad_even (by have := shift_mod n x;omega)⟩

lemma contains_track {n H B a : ℕ} (ha : nonsquare n a) :
    (track n H B a).card ≤ (signed n H B).card := by
  classical
  apply card_le_card_of_injOn (fun i : ℕ => (i:ℤ)+1)
  · intro i hi
    obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,by dsimp;omega,
      fun h => (ha i hr).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h),hb⟩
  · intro i _ j _ h;dsimp at h;omega

lemma signed_min {n H B : ℕ} (h : fits n H B) : 18 ≤ (signed n H B).card := by
  obtain ⟨a,ha⟩ := choose_progression n
  apply le_trans _ (contains_track (H:=H) (B:=B) (show nonsquare n a from ha))
  rcases lt_or_ge B 7 with h'|h'
  · rw [track_empty h'];exact h.1
  · exact le_trans (by decide) (track_full h' h.2.2.2.1 n a)

def splitsOnly (n H B : ℕ) : Finset ℤ :=
  (signed n H B).filter (fun x => badCount (shift n x).toNat = 0)

lemma clear_rep {n H B : ℕ} {x : ℤ} (hn : fits n H B) (hx : x ∈ splitsOnly n H B) :
    ∃ v, Represents n v ∧ v.1 = x := by
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx0,hm,_⟩ := signed_info hn hx
  apply represents_of_survives
  refine ⟨hx0,hm,fun p hp hd _ => ?_⟩
  by_contra he
  have hs : (shift n x).toNat % 8 = 1 := by have := shift_mod n x;omega
  exact (bad_pos (by omega) (inert_of_dvd hs hp hd he) hd).ne' hb

lemma signed_few {n H B : ℕ} (h : fits n H B) (hf : ¬DoubleRep n) :
    (splitsOnly n H B).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨u,hu,eu⟩ := clear_rep h hi
  obtain ⟨v,hv,ev⟩ := clear_rep h hj
  have e : u = v := by by_contra ne;exact hf ⟨u,v,hu,hv,ne⟩
  exact eu.symm.trans (e ▸ ev : u.1 = j)


def damp (n H B : ℕ) (r : ℝ) :=
    ∑ x ∈ signed n H B, (-r)^(badCount (shift n x).toNat/2)

lemma damp_term {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {k : ℕ} (hk : Even k) :
    (-r)^(k/2) ≤ r^2 + if k=0 then 1-r^2 else 0 := by
  split
  · rename_i he;subst k;simp
  · rename_i he
    rw [add_zero]
    obtain ⟨l,hl⟩ := hk
    rw [show k/2=l by omega]
    by_cases h : l=1
    · rw [h,pow_one]; nlinarith
    · exact (le_abs_self _).trans (by rw [abs_pow,abs_neg,abs_of_nonneg hr]
                                      exact pow_le_pow_of_le_one hr hr' (by omega))

theorem damp_upper {n H B : ℕ} (h : fits n H B) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    damp n H B r ≤ ((signed n H B).card:ℝ)*r^2 + ((splitsOnly n H B).card:ℝ)*(1-r^2) := by
  have he := sum_le_sum (s:=signed n H B) fun x hx => damp_term hr hr' (signed_info h hx).2.2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at he
  exact he

theorem damp_failure {n H B : ℕ} (h : fits n H B) (hf : ¬DoubleRep n)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    damp n H B r ≤ 1 + (((signed n H B).card:ℝ)-1)*r^2 := by
  apply (damp_upper h hr hr').trans
  have hc : ((splitsOnly n H B).card:ℝ) ≤ 1 := by exact_mod_cast signed_few h hf
  linarith [mul_le_mul_of_nonneg_right hc (by nlinarith : 0 ≤ 1-r^2)]

theorem damp_sufficient
    (h : ∀ n : ℕ, 67108864 ≤ n → ∀ H B, fits n H B → ∃ r ∈ Set.Icc (0:ℝ) 1,
      1 + (((signed n H B).card:ℝ)-1)*r^2 < damp n H B r) :
    ((∀ n : ℕ, 0 < n → ∃ t : ℤ × ℤ × ℤ, Represents n t) ∧
     (∀ n : ℕ, (∃! t : ℤ × ℤ × ℤ, Represents n t) →
       n = 1 ∨ n = 3 ∨ n = 90 ∨ n = 438 ∨ n = 480 ∨ n = 7108)) := by
  apply exact_tail26.mpr
  intro n hn
  obtain ⟨H,B,hf⟩ := set_size hn
  obtain ⟨r,hr,hh⟩ := h n hn H B hf
  apply (score_four n).mpr
  by_contra he
  exact hh.not_ge (damp_failure hf he hr.1 hr.2)

#print axioms damp_sufficient

end
end A270706.Grid
