import BriefFinish
open Finset OMA.S_oeis_a268298
namespace A268298

lemma any_front {t f g b j W : ℕ} (hf : 1 < f) (hg : 1 < g) (ht : t=3^(b+j))
    (hs : f < t) (hd : f-1 ∣ W) (hw : f ≤ 3^b ∨ 3^j ∣ W/(f-1)) :
    G (t*g) f*W ≡ -((t:ℤ)*↑(g*(W/(f-1)):ℕ)) [ZMOD (t:ℤ)*3^(j+1)] := by
  have hfg : f+1 < t*g := lt_of_le_of_lt hs (by nlinarith)
  have h := front_shift hf hfg
  have he : (W:ℤ)=((f:ℤ)-1)*↑(W/(f-1):ℕ) := by
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1≤f),← Nat.cast_mul,Nat.mul_div_cancel' hd]
  have hh := weighted_front_shift hf (by omega : 0 < g) ht hs hw
  have h1 := (hh.mul_left (g:ℤ)).mul_left' (c:=(t:ℤ))
  rw [he,← mul_assoc,h,Nat.cast_mul,Nat.cast_mul]
  convert! h1.neg using 1;ring

lemma any_rear {t M W : ℕ} (ht : Odd t) (ht' : 1 < t) (hs : t+1 < M)
    (hd : M+1 ∣ W) :
    G t M*W = -((t:ℤ)*↑((W/(M+1))*(M+1).choose t:ℕ)) := by
  have he : (W:ℤ)=((M:ℤ)+1)*↑(W/(M+1):ℕ) := by
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,Nat.mul_div_cancel' hd]
  have h := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ht.pos] at h
  rw [G_swap,G_F ht' hs,F_odd _ ht,he,← mul_assoc,neg_mul,
    mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h]
  push_cast
  ring

def anyWeight (W M t f g : ℕ) : ℕ :=
  if f=1 then 0 else if g=1 then (W/(M+1))*(M+1).choose t else g*(W/(f-1))

lemma any_term {t f g b j W M : ℕ} (ht : t=3^(b+j)) (ht' : 2 < t)
    (hs : M/M.minFac < t) (hm : t+1<M) (hd : M+1 ∣ W)
    (hw : ∀ x : ℕ, x ∣ M → 1 < x → x < M → x-1 ∣ W ∧ (x ≤ 3^b ∨ 3^j ∣ W/(x-1)))
    (he : f*g=M) :
    G (t*g) f*W ≡ -((t:ℤ)*↑(anyWeight W M t f g)) [ZMOD (t:ℤ)*3^(j+1)] := by
  have hf0 : 0 < f := Nat.pos_of_mul_pos_right (by omega : 0 < f*g)
  have hg0 : 0 < g := Nat.pos_of_mul_pos_left (by omega : 0 < f*g)
  unfold anyWeight
  split
  · subst f;rw [G_unit (ht'.trans_le (Nat.le_mul_of_pos_right _ hg0)),zero_mul,Nat.cast_zero,mul_zero,neg_zero]
  split
  · subst g
    rw [mul_one] at he ⊢
    subst f
    rw [any_rear (by rw [ht];exact (by decide : Odd 3).pow) (by omega) hm hd]
  obtain ⟨h1,h2⟩ := hw f ⟨g,he.symm⟩ (by omega) (by nlinarith [show 1 < g by omega])
  exact any_front (by omega) (by omega) ht ((proper_divisor he (by omega)).1.trans_lt hs) h1 h2
