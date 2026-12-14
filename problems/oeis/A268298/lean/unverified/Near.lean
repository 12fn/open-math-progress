import Alt
open Finset OMA.S_oeis_a268298
namespace A268298

lemma one_exception {α : Type*} [DecidableEq α] {P Q : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) {i j : α} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ a ∈ S, 0 < z a)
    (hq : 2 ≤ Q) (hs : 9*Q^2 ≤ P) (hi' : |w i| ≤ (mag P (Q-1) : ℤ))
    (hj' : |w j| = (mag P Q : ℤ))
    (hsmall : ∀ a ∈ S, a ≠ i → a ≠ j → z a ≤ Q-2 ∧ |w a| ≤ (mag P (z a) : ℤ)) :
    ∑ a ∈ S, w a ≠ 0 := by
  let T := (S.erase j).erase i
  have hsub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hT (a : α) (ha : a ∈ T) := hsmall a (hsub ha) (mem_erase.mp ha).1
    (mem_erase.mp (mem_erase.mp ha).2).1
  have hS : T.image z ⊆ Ico 1 (Q-1) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have hh := (hT a ha).1
    exact mem_Ico.mpr ⟨hpos a (hsub ha),by omega⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag P) hS (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono hsub)] at h1
  have h2 := h1.trans_lt (mag_total (by omega) ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.sub_le Q 1) 2)).trans hs))
  have h3 : |∑ a ∈ T, w a| < (mag P (Q-1):ℤ) := by
    apply lt_of_le_of_lt (abs_sum_le_sum_abs w T)
    apply lt_of_le_of_lt (sum_le_sum (s:=T) (fun a ha => (hT a ha).2))
    exact_mod_cast h2
  have hh := mag_double (by omega : 0 < Q-1) (P:=P) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Q)])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Q)] at hh
  intro he
  rw [← sum_erase_add _ _ hj,← sum_erase_add _ _ (mem_erase.mpr ⟨hne,hi⟩)] at he
  change (∑ a ∈ T,w a) + w i + w j = 0 at he
  have h4 := abs_add_le (∑ a ∈ T,w a) (w i)
  rw [eq_neg_of_add_eq_zero_left he,abs_neg,hj'] at h4
  omega
#print axioms one_exception

lemma central_small {D T Q : ℕ} (hq : 2 ≤ Q) (ht : Q ≤ T) (hd : 2*Q ≤ D)
    (hlt : T+1 < D) (hclose : D+3 ≤ T+Q) :
    |G D T| ≤ (mag (D*T) (Q-1) : ℤ) := by
  rw [G_F (by omega) hlt,F,abs_mul]
  simp only [abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
  rw [← Nat.choose_symm (by omega : T-1 ≤ D)]
  norm_cast
  apply le_trans _ (Nat.choose_le_choose (Q-1-1) (show D ≤ D*T/(Q-1) by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < Q-1)]
    exact Nat.mul_le_mul_left D (by omega)))
  suffices ∀ i : ℕ, D-(T-1) ≤ i → i ≤ Q-1-1 →
      D.choose (D-(T-1)) ≤ D.choose i from this _ (by omega) le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ i h ih =>
    intro h'
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
#print axioms central_small

theorem pair_exclude {k M f g u v D T Q : ℕ}
    (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hu : u*v=M)
    (hc : (3^(k+1)*g=D ∧ f=T) ∨ (3^(k+1)*g=T ∧ f=D))
    (huq : min (3^(k+1)*v) u=Q)
    (hq : 2 ≤ Q) (ht : Q < T) (hd : 2*Q ≤ D)
    (hbig : |G D T| ≤ (mag (D*T) (Q-1) : ℤ)) (hs : 9*Q^2 ≤ D*T)
    (hsmall : ∀ x y : ℕ, x*y=M → x ≠ f → x ≠ u → min (3^(k+1)*y) x ≤ Q-2) :
    a (3^k*M) ≠ 1 := by
  let t := 3^(k+1)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have ht2 : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hP : t*M=D*T := by
    rw [← hf,mul_comm f,← mul_assoc]
    change 3^(k+1)*g*f=D*T
    rcases hc with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] ; ring
  have h1 : (f,g) ∈ M.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨hf,hm.ne'⟩
  have h2 : (u,v) ∈ M.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨hu,hm.ne'⟩
  have hn : (f,g) ≠ (u,v) := by
    intro hh
    have h := Prod.mk.inj hh
    rw [← h.1,← h.2] at huq
    omega
  intro he
  have hz := residual (k:=k) hm h3
  rw [he,sub_self] at hz
  refine one_exception M.divisorsAntidiagonal (fun z => min (t*z.2) z.1)
    (fun z => G (t*z.2) z.1) h1 h2 hn (min_inj (by omega) ht3 h3) ?_ hq hs ?_ ?_ ?_ hz.symm
  · intro z hz
    exact lt_min (Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors
      (Nat.snd_mem_divisors_of_mem_antidiagonal hz)))
      (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz))
  · change |G (3^(k+1)*g) f| ≤ _
    rcases hc with ⟨h,h'⟩|⟨h,h'⟩
    · rwa [h,h']
    rw [h,h',G_swap,abs_neg];exact hbig
  · change |G (3^(k+1)*v) u| = _
    have hv := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal h2)
    have hv' := Nat.le_mul_of_pos_right (3^(k+1)) hv
    rw [G,if_neg (by omega : u ≠ 1),if_neg (by dsimp [t] at ht2;omega : 3^(k+1)*v ≠ 1),
      sub_zero,add_zero,← huq]
    exact abs_B_min (by positivity) (by omega) (by rw [← hP,← hu];dsimp [t];ring) (by rwa [huq])
  · intro z hz hf' hu'
    have hx := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hy := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have heq := (Nat.mem_divisorsAntidiagonal.mp hz).1
    have heq' : ∀ a b, a*b=M → z.1=a → z=(a,b) := by
      intro a b hab ha
      exact Prod.ext ha (Nat.eq_of_mul_eq_mul_left hx (by rw [heq,ha,hab]))
    have hh := hsmall z.1 z.2 heq (fun h => hf' (heq' f g hf h)) (fun h => hu' (heq' u v hu h))
    exact ⟨hh,abs_G_small ht2 hx hy (by rw [← hP,← heq];ring)
      ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (hh.trans (Nat.sub_le Q 2)) 2)).trans hs)⟩
#print axioms pair_exclude

theorem near_exclude {k M f g u v D T Q : ℕ}
    (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hu : u*v=M)
    (hc : (3^(k+1)*g=D ∧ f=T) ∨ (3^(k+1)*g=T ∧ f=D))
    (huq : min (3^(k+1)*v) u=Q)
    (hq : 2 ≤ Q) (ht : Q < T) (hd : 2*Q ≤ D)
    (hlt : T+1 < D) (hclose : D+3 ≤ T+Q) (hs : 9*Q^2 ≤ D*T)
    (hsmall : ∀ x y : ℕ, x*y=M → x ≠ f → x ≠ u → min (3^(k+1)*y) x ≤ Q-2) :
    a (3^k*M) ≠ 1 := by
  exact pair_exclude hm h3 hf hu hc huq hq ht hd (central_small hq ht.le hd hlt hclose) hs hsmall
#print axioms near_exclude
