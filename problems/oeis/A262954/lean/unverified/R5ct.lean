import salvage
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

theorem small_part (hi : i ∈ clean n N H) (hd : a ∣ Sift.residual n i)
    (ha : a%4=1) (hl : a ≤ N^2) : splitOnly a := by
  rcases hl.eq_or_lt with he|he
  · subst a
    intro p hp hv
    have hq : 0 < N := Nat.pos_of_ne_zero (by intro hb; rw [hb] at ha; norm_num at ha)
    have hb := Nat.le_of_dvd hq (hp.dvd_of_dvd_pow hv)
    have ht : p%4 ≠ 3 := fun h => (clean_spec.mp hi).2 p (mem_primes.mpr ⟨hp,h,hb⟩)
      (hv.trans hd)
    obtain ⟨c,hc⟩ := hv
    rw [hc,Nat.mul_mod] at ha
    have hh := Nat.mod_lt p (by decide : 0 < 4)
    interval_cases p%4 <;> omega
  exact cofactor ha he (fun p hp hv => (clean_spec.mp hi).2 p hp (hv.trans hd))

theorem big_part (hw : (2*H)^4 ≤ n) (hi : i ∈ clean n N H)
    (hd : a ∣ Sift.residual n i) (ha : a%4=1)
    (hl : Sift.residual n i ≤ a*N^2) (hh : a ≤ N^2 ∨ splitOnly a) :
    ∃ y, P n (point n i) y := by
  have hs : splitOnly a := hh.elim (small_part hi hd ha) id
  obtain ⟨b,hb⟩ := hd
  have hu : b ≤ N^2 := by
    rw [hb] at hl
    exact Nat.le_of_mul_le_mul_left hl (by omega)
  have ht : Sift.residual n i % 4=1 := by unfold Sift.residual; omega
  rw [hb,Nat.mul_mod,ha] at ht
  have hs' := small_part hi (show b ∣ Sift.residual n i from ⟨a,by rw [hb,mul_comm]⟩)
    (by simpa using ht) hu
  by_contra hf
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (factors n N i).card from
    (by decide : 0 < 2).trans_le (clean_many hw hi hf))
  obtain ⟨hp,hv⟩ := mem_filter.mp hp
  obtain ⟨hp,hr,_,_⟩ := mem_pool.mp hp
  rw [hb] at hv
  rcases hp.dvd_mul.mp hv with hd|hd
  · have := hs p hp hd; omega
  have := hs' p hp hd; omega

end
end LastPair

namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

def middle (n r : ℕ) := (clean n (r^315) (r^209)).filter fun i =>
  ∃ d : ℕ, d ∣ Sift.residual n i ∧ d%4=1 ∧ r^207 ≤ d ∧ d ≤ r^630

theorem middle_pair (h : Located Y r n) (hi : i ∈ middle n r) :
    ∃ y, P n (point n i) y := by
  obtain ⟨hc,d,hd,h₁,h₂,h₃⟩ := mem_filter.mp hi
  have hh := base_upper h.big h.below
  rw [step,limit,← pow_add] at hh
  apply big_part h.fits hc hd h₁
  · apply ((RedLog.residual_le n i).trans hh).trans
    rw [← pow_mul]
    apply le_trans _ (Nat.mul_le_mul_right _ h₂)
    rw [← pow_add]
  · rw [← pow_mul]
    exact .inl h₃

theorem middle_lower (h : Located Y r n) : (middle n r).card ≤ OMA.S_oeis_a262954.a n := by
  choose! y hy using fun i => fun hi : i ∈ middle n r => middle_pair h hi
  let f : ℕ → ℕ × ℕ := fun i => (point n i,y i)
  have hf : Function.Injective f := by
    intro i j hij
    have ht := congrArg Prod.fst hij
    change point n i = point n j at ht
    unfold point at ht
    omega
  have hs : ↑((middle n r).image f) ⊆ {t : ℕ × ℕ | P n t.1 t.2} := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hy i hi
  simpa only [Set.ncard_coe_finset,card_image_of_injective _ hf,OMA.S_oeis_a262954.a] using Set.ncard_le_ncard hs (finitePairs n)

end
end LastPair

namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

open DivSum

def Simple (a : ℕ) := a.Prime ∧ a%8=7 ∨
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%8=3 ∧ q%8=5 ∧ a=p*q

theorem simple_factor (ha : a%8=7) : ∃ d : ℕ, Simple d ∧ d ∣ a := by
  have h₃ : ¬Allowed a 3 := fun h => by
    have := allowed_residue (.inl rfl) h (by omega); omega
  have h₅ : ¬Allowed a 5 := fun h => by
    have := allowed_residue (.inr rfl) h (by omega); omega
  unfold Allowed at h₃ h₅
  push Not at h₃ h₅
  obtain ⟨p,hp,hd,h₁,h₂⟩ := h₅
  obtain ⟨q,hq,he,h₃,h₄⟩ := h₃
  by_cases ht : p%8=7
  · exact ⟨p,.inl ⟨hp,ht⟩,hd⟩
  by_cases hu : q%8=7
  · exact ⟨q,.inl ⟨hq,hu⟩,he⟩
  have hv := odd_dvd (by omega : a%2=1) hd
  have hw := odd_dvd (by omega : a%2=1) he
  exact ⟨p*q,.inr ⟨p,q,hp,hq,by omega,by omega,rfl⟩,
    ((Nat.coprime_primes hp hq).mpr (by omega)).mul_dvd_of_dvd_of_dvd hd he⟩

theorem simple_mod (ha : Simple a) : a%8=7 := by
  rcases ha with ha|⟨p,q,_,_,h₁,h₂,rfl⟩
  · exact ha.2
  rw [Nat.mul_mod,h₁,h₂]

theorem coupled (hw : (2*H)^4 ≤ n) (hi : i < H)
    (hf : ¬∃ y, P n (point n i) y) :
    ∃ a b : ℕ, Simple a ∧ Simple b ∧ a*b ∣ sf (Sift.residual n i) := by
  obtain ⟨hx,h₀⟩ := phase_spec hw hi
  obtain ⟨k,he,hb⟩ := sf_spec (res_pos n i)
  by_contra hc
  apply hf
  apply classify.mpr
  refine ⟨hx,⟨k,_,he,hb,?_⟩,fun t ht => (h₀ t ht).elim⟩
  rintro ⟨s,t,hh⟩
  obtain ⟨a,ha,hd⟩ := simple_factor (by omega : (8*s+7)%8=7)
  obtain ⟨b,hb,hv⟩ := simple_factor (by omega : (8*t+7)%8=7)
  exact hc ⟨a,b,ha,hb,hh.symm ▸ Nat.mul_dvd_mul hd hv⟩

end
end LastPair


end A262954
