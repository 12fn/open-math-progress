import RelTerms
open Finset OMA.S_oeis_a268298
namespace A268298

lemma rel_mod_scale {j m t : ℕ} {x y : ℤ} (ht : t=3^(m+j))
    (h : RelUnit 3 (j+1) x (y*(-(t:ℤ)))) {a : ℕ} (hy : (3:ℤ)^a ∣ y) :
    x ≡ y*(-(t:ℤ)) [ZMOD (t:ℤ)*3^(j+1+a)] := by
  have hd : (3:ℤ)^(a+(m+j)) ∣ y*(-(t:ℤ)) := by
    rw [pow_add,ht,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_dvd_mul hy (dvd_neg.mpr (dvd_refl _))
  rw [show (t:ℤ)*3^(j+1+a)=(3:ℤ)^(j+1+(a+(m+j))) by
    rw [ht,Nat.cast_pow,Nat.cast_ofNat,show j+1+(a+(m+j))=m+j+(j+1+a) by omega,pow_add _ (m+j) (j+1+a)]]
  exact h.modEq Nat.prime_three hd

lemma rel_difference {b j t W f g m : ℕ} (ht : t=3^(b+j)) (ht3 : 2<t)
    (hf : 0<f) (hg : 0<g) (hw : 1<f → f-1 ∣ W ∧ f+1 ∣ W)
    (h1 : (3:ℤ)^m ∣ frontBlock b j W f g) (h2 : (3:ℤ)^m ∣ rearBlock b j W f g) :
    G (t*g) f*W ≡ (frontBlock b j W f g - rearBlock b j W f g)*(-(t:ℤ))
      [ZMOD (t:ℤ)*3^(j+1+m)] := by
  have hh := ht3.trans_le (Nat.le_mul_of_pos_right _ hg)
  by_cases he : f=1
  · simp [he,frontBlock,rearBlock,G_unit hh]
  have hf1 : 1<f := by omega
  rw [G,if_neg he,if_neg (by omega : t*g ≠ 1),sub_zero,add_zero,B,sub_mul,sub_mul]
  exact (rel_mod_scale ht (rel_front_block ht hf1 hg (hw hf1).1) h1).sub
    (rel_mod_scale ht (rel_rear_block ht hf1 hg (hw hf1).2) h2)

theorem relative_sum {M k b j W m : ℕ} (hM : 0<M) (h3 : ¬3 ∣ M)
    (hb : k+1=b+j) (hw : ∀ f : ℕ, f ∣ M → 1<f → f-1 ∣ W ∧ f+1 ∣ W)
    (hd : ∀ f g : ℕ, f*g=M →
      (3:ℤ)^m ∣ frontBlock b j W f g ∧ (3:ℤ)^m ∣ rearBlock b j W f g)
    (he : a (3^k*M)=1) :
    (3:ℤ)^(j+1+m) ∣ ∑ z ∈ M.divisorsAntidiagonal,
      (frontBlock b j W z.1 z.2 - rearBlock b j W z.1 z.2) := by
  let t := 3^(k+1)
  have ht : t=3^(b+j) := by rw [← hb]
  have ht3 : 2<t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0<3) k;omega
  have hh : (∑ z ∈ M.divisorsAntidiagonal, G (t*z.2) z.1*W) ≡
      (∑ z ∈ M.divisorsAntidiagonal, (frontBlock b j W z.1 z.2 - rearBlock b j W z.1 z.2)*(-(t:ℤ)))
      [ZMOD (t:ℤ)*3^(j+1+m)] := by
    apply Int.ModEq.sum
    intro z hz
    have h := (Nat.mem_divisorsAntidiagonal.mp hz).1
    exact rel_difference ht ht3 (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz))
      (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz))
      (hw _ ⟨_,h.symm⟩) (hd _ _ h).1 (hd _ _ h).2
  have hr := residual (k:=k) hM h3
  rw [he,sub_self] at hr
  rw [← sum_mul,← sum_mul,← hr,zero_mul,Int.modEq_iff_dvd,sub_zero,mul_neg,dvd_neg,
    mul_comm _ (t:ℤ),mul_dvd_mul_iff_left (by omega : (t:ℤ)≠0)] at hh
  exact hh
