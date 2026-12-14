import J91
namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem pay (hy : 0 < Y) (hk : 160*rank (order Y)^2 ≤ order Y)
    (hs : 4 ≤ rank (order Y)) (hm : 0 < M) (hu : (H*M)^2 ≤ Y) :
    2^128*fee Y M*H ≤ Y := by
  let k := order Y
  let s := rank k
  have ha : M+s ≤ 2*s*M := by
    have hb := Nat.le_mul_of_pos_right s hm
    have hc := Nat.le_mul_of_pos_left M (rank_pos k)
    have h : M ≤ s*M := hc
    rw [mul_assoc]
    omega
  have he : 2^128*fee Y M*H ≤ 2^(136+3*s)*(H*M) := by
    calc
      _ ≤ 2^128*(128*k^2*(2*s*M))*H :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
      _ ≤ 2^128*(128*(2^s)^2*(2*2^s*M))*H := by
        have ht : k ≤ 2^s := pow_rank k
        have hh : s ≤ 2^s := Nat.lt_two_pow_self.le
        gcongr
      _ = _ := by rw [pow_add,mul_comm 3 s,pow_mul];ring
  have hh : (2^(136+3*s))^2 ≤ Y := by
    rw [← pow_mul]
    apply le_trans _ (Nat.pow_log_le_self 2 hy.ne')
    apply Nat.pow_le_pow_right (by decide)
    change (136+3*s)*2 ≤ k
    have hv : s ≤ s^2 := Nat.le_self_pow (by decide) _
    change 160*s^2 ≤ k at hk
    change 4 ≤ s at hs
    omega
  refine he.trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  rw [mul_pow,sq Y]
  exact Nat.mul_le_mul hh hu

theorem geometry (hx : 0 < X) (hh : 0 < H)
    (hy : H ≤ Y) (hu : 5*Y ≤ X) :
    ∃ N, X ≤ N ∧ 2*N+3*Y ≤ 3*X ∧ 2*Y ≤ N ∧
      H ∣ N ∧ order N ≤ order X+1 := by
  let N := X/H*H+H
  have hn : X < N := by
    unfold N
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self _)
  have hm : N ≤ X+H := Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  refine ⟨N,hn.le,by omega,by omega,dvd_add (dvd_mul_left ..) (dvd_refl _),?_⟩
  have hl : N ≤ X*2 := by omega
  exact (Nat.log_mono_right hl).trans (Nat.log_mul_base (by decide : 1 < 2) hx.ne').le

end
end A239428.Asymmetric
