import AnyFront
open Finset OMA.S_oeis_a268298
namespace A268298

lemma any_cancel {t S j : ℕ} (ht : 0 < t)
    (h : (0:ℤ) ≡ -(↑t*↑S) [ZMOD (t:ℤ)*3^(j+1)]) : 3^(j+1) ∣ S := by
  have h1 := h.neg
  rw [neg_zero,neg_neg,← mul_zero (t:ℤ)] at h1
  have h2 := Int.ModEq.mul_left_cancel' (by exact_mod_cast ht.ne') h1
  exact_mod_cast (Int.modEq_zero_iff_dvd.mp h2.symm)

theorem any_top {M k b j W : ℕ} (h3 : ¬3 ∣ M) (ht : 3^(k+1)=3^(b+j))
    (hs : M/M.minFac < 3^(k+1)) (hm : 3^(k+1)+1<M) (hd : M+1 ∣ W)
    (hw : ∀ x : ℕ, x ∣ M → 1 < x → x < M → x-1 ∣ W ∧ (x ≤ 3^b ∨ 3^j ∣ W/(x-1)))
    (he : a (3^k*M)=1) :
    3^(j+1) ∣ ∑ z ∈ M.divisorsAntidiagonal, anyWeight W M (3^(k+1)) z.1 z.2 := by
  have ht' : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0<3) k;omega
  have h := residual (k:=k) (by omega : 0<M) h3
  rw [he,sub_self] at h
  apply any_cancel (by positivity : 0 < 3^(k+1))
  have hh := congrArg (fun x : ℤ => x*W) h
  rw [zero_mul,sum_mul] at hh
  rw [hh,Nat.cast_sum,mul_sum,← sum_neg_distrib]
  exact Int.ModEq.sum fun z hz => any_term ht ht' hs hm hd hw (Nat.mem_divisorsAntidiagonal.mp hz).1
#print axioms any_top
