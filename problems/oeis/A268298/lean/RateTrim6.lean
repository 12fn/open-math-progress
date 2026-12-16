import DyMiddle
open Finset OMA.S_oeis_a268298
namespace A268298

lemma choose_trim6 {n k b : ℕ} (hk : 1 < k) (hn : 2*k+3≤n)
    (hu : n≤6*k) (hb : b≤6) :
    n.choose k ≤ 384 * (n-b).choose (k-1) := by
  have h0 := choose_prev_lower (by omega : 0<k) (by omega : k≤n) (by omega : n-k+1≤6*k)
  have h1 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n)
  have h2 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-1)
  have h3 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-1-1)
  have h4 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-3)
  have h5 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-4)
  have h6 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-5)
  have h7 := Nat.choose_le_choose (k-1) (by omega : n-6≤n-b)
  norm_num [Nat.sub_sub] at h1 h2 h3 h4 h5 h6
  omega

lemma rate_trim6 {A B D b : ℕ} (ha : 0<A) (hl : 2*A<B) (hu : B≤6*A)
    (hd : 3≤D) (hb : b≤6) :
    rateNum B ^ D ≤ (B*D+1)*384*((B*D-b).choose (A*D-1)*rateDen A B ^ D) := by
  have h1 := (rate_bin (D:=D) ha (by omega : A<B)).2
  have h2 := choose_trim6 (by nlinarith : 1<A*D) (by nlinarith : 2*(A*D)+3≤B*D)
    (by nlinarith : B*D≤6*(A*D)) hb
  rw [mul_assoc (B*D+1),← mul_assoc 384]
  exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))

def rateFive6 (A B U V : ℕ) : Prop :=
  3840*(B*64+1)*(U*rateDen A B)^64 < (rateNum B*V)^64 ∧
    65*(U*rateDen A B) ≤ 64*(rateNum B*V)

instance (A B U V : ℕ) : Decidable (rateFive6 A B U V) := by unfold rateFive6;infer_instance

lemma rate_five6 {A B D b U V x : ℕ} (ha : 0 < A) (hl : 2*A < B) (hu : B ≤ 6*A)
    (hd : 64 ≤ D) (hb : b ≤ 6) (hv : 0 < V)
    (hx : x*V^D ≤ 2*U^D) (hgap : rateFive6 A B U V) :
    5*x < (B*D-b).choose (A*D-1) := by
  have hr := rate_num_pos (by omega : 0 < B)
  have hr' := rate_den_pos ha (by omega : A < B)
  have h := exp_poly (by decide : 0<64) (by positivity : 0 < rateNum B*V) hd hgap.1 hgap.2
  have h2 := rate_trim6 ha hl hu (by omega : 3≤D) hb
  apply (Nat.mul_lt_mul_right (by positivity : 0 < (B*D+1)*384*(V^D*rateDen A B^D))).mp
  calc
    _ = 5*(B*D+1)*384*(x*V^D)*rateDen A B^D := by ring
    _ ≤ 5*(B*D+1)*384*(2*U^D)*rateDen A B^D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
    _ = 3840*(B*D+1)*(U*rateDen A B)^D := by rw [mul_pow];ring
    _ < (rateNum B*V)^D := h
    _ = rateNum B ^ D * V^D := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

