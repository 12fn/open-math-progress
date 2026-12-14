import BriefStep
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
lemma brief_choices : ∀ i : Fin 122, (fastC (243+i.val) i.val ≡ 217 [MOD 729] ∨
    fastC (243+i.val) i.val ≡ 163 [MOD 729]) →
    i.val=18 ∨ i.val=20 ∨ i.val=54 ∨ i.val=56 ∨ i.val=61 ∨ i.val=67 := by decide +kernel

lemma brief_none : ∀ i : Fin 5, ¬ fastC (9+i.val) i.val ≡ 22 [MOD 27] := by decide +kernel

lemma brief_read {M t a k : ℕ} (ha : a < k+1) (ht : t=3^(k+1)) (hl : 2*M<3*t)
    (hu : t<M) :
    ∃ h, h ≤ 3^a/2 ∧ h*t ≤ 3^a*(M+1-t) ∧ 3^a*(M+1-t) < (h+1)*t ∧
    (M+1).choose t ≡ fastC (3^a+h) h [MOD 3^(a+1)] := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ha.le
  rw [add_comm a b] at hb
  rw [hb] at ht
  let e := M+1-t
  let h := e/3^b
  have hp := pow_pos (by decide : 0 < 3) b
  have hp' := pow_pos (by decide : 0 < 3) a
  have he := brief_step (e:=e) ht (by dsimp [e];omega)
  have ht' := show t=3^b*3^a by rw [ht,pow_add]
  have h1 : h*3^b ≤ e := Nat.div_mul_le_self _ _
  have h2 : e < (h+1)*3^b := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  refine ⟨h,?_,?_,?_,?_⟩
  · have h' : 2*h ≤ 3^a := by
      dsimp [e] at h1
      by_contra! hn
      have h3 := Nat.mul_le_mul_right (3^b) (by omega : 3^a+1 ≤ 2*h)
      rw [add_mul,one_mul,mul_comm (3^a),← ht',mul_assoc] at h3
      have hh' : 3 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ b)
      omega
    omega
  · rw [← show e=M+1-t from rfl,ht']
    rw [← mul_assoc,mul_comm (3^a)]
    exact Nat.mul_le_mul_right _ h1
  · rw [← show e=M+1-t from rfl,ht']
    rw [← mul_assoc,mul_comm (3^a)]
    exact Nat.mul_lt_mul_of_pos_right h2 hp'
  rw [show t+e=M+1 by unfold e;omega] at he
  rw [← Nat.choose_symm (by omega : t ≤ M+1),fastC,← Nat.choose_eq_descFactorial_div_factorial]
  exact he
