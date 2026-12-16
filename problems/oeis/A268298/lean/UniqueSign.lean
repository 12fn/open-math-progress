import NegLink
open Finset OMA.S_oeis_a268298
namespace A268298


lemma sign_small {q u v : ℕ} (hq : 2 < q) (hv : 1 < v)
    (hb : 2*(u*v)<q*(q-1)) (hs : q ∣ v-1 ∨ q ∣ v+1) :
    2*u < q := by
  have hl : q ≤ v+1 := hs.elim (fun h => by have := Nat.le_of_dvd (by omega) h;omega)
    (Nat.le_of_dvd (by omega))
  by_contra! h
  rw [← mul_assoc] at hb
  exact (not_le.mpr hb) (Nat.mul_le_mul h (by omega))

lemma sign_mod {q u v : ℕ} (hv : 1 < v) (hd : q ∣ v-1) : u*v ≡ u [MOD q] := by
  symm
  rw [Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_right u (by omega))]
  simpa [Nat.mul_sub] using dvd_mul_of_dvd_right hd u

lemma sign_plus {q u v : ℕ} (hd : q ∣ v+1) : u*v+u ≡ 0 [MOD q] := by
  rw [Nat.modEq_zero_iff_dvd,← Nat.mul_succ]
  exact dvd_mul_of_dvd_right hd _



lemma sign_residue {q u v : ℕ} (hq : 2 < q) (hu : 0 < u) (hv : 1 < v)
    (hb : 2*(u*v)<q*(q-1)) (hs : q ∣ v-1 ∨ q ∣ v+1) :
    (u*v)%q=u ∨ (u*v)%q=q-u := by
  have hl := sign_small hq hv hb hs
  rcases hs with hs|hs
  · left
    exact Eq.trans (sign_mod (u:=u) hv hs) (Nat.mod_eq_of_lt (by omega : u < q))
  · right
    have hm : q-u+u ≡ 0 [MOD q] := by rw [Nat.sub_add_cancel (by omega),Nat.modEq_zero_iff_dvd]
    have hr := Nat.ModEq.add_right_cancel (Nat.ModEq.refl u) ((sign_plus hs).trans hm.symm)
    exact Eq.trans hr (Nat.mod_eq_of_lt (by omega : q-u<q))

lemma sign_unique {q u v a b : ℕ} (hq : 2 < q) (hu : 0 < u) (hv : 1 < v)
    (hb : 2*(u*v)<q*(q-1)) (hs : q ∣ v-1 ∨ q ∣ v+1)
    (ha : 0 < a) (hb' : 1 < b) (he : a*b=u*v) (hs' : q ∣ b-1 ∨ q ∣ b+1) :
    b=v := by
  have hb2 : 2*(a*b)<q*(q-1) := by rwa [he]
  have h1 := sign_small hq hv hb hs
  have h2 := sign_small hq hb' hb2 hs'
  have h3 := sign_residue hq hu hv hb hs
  have h4 := sign_residue hq ha hb' hb2 hs'
  rw [he] at h4
  have h : a=u := by omega
  subst a
  exact Nat.eq_of_mul_eq_mul_left hu he

