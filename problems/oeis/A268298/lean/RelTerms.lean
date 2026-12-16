import RelPower
open Finset OMA.S_oeis_a268298
namespace A268298

def frontBlock (b j W f g : ℕ) : ℤ :=
  if f=1 then 0 else
    F (3^j*g-1) ((f-2)/3^b+1) * (g:ℤ) * ↑(W/(f-1))
def rearBlock (b j W f g : ℕ) : ℤ :=
  if f=1 then 0 else
    F ((f+1)/3^b) (3^j*g+1) * (g:ℤ) * ↑(W/(f+1))

lemma rel_front_block {t f g b j W : ℕ} (ht : t=3^(b+j)) (hf : 1<f) (hg : 0<g)
    (hw : f-1 ∣ W) :
    RelUnit 3 (j+1) (F (t*g) f*W) (frontBlock b j W f g * (-(t:ℤ))) := by
  have h := (rel_front Nat.prime_three (by positivity : 0<3^j*g) (dvd_mul_right (3^j) g) hf b).scale
    (↑(W/(f-1):ℕ))
  have he : 3^j*g*3^b=t*g := by rw [ht,pow_add];ring
  rw [he,mul_assoc,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1≤f),
    ← Nat.cast_mul,Nat.mul_div_cancel' hw,Nat.cast_mul] at h
  rw [frontBlock,if_neg (by omega : f ≠ 1)]
  convert! h using 1
  ring

lemma rel_rear_block {t f g b j W : ℕ} (ht : t=3^(b+j)) (hf : 1<f) (hg : 0<g)
    (hw : f+1 ∣ W) :
    RelUnit 3 (j+1) (F f (t*g)*W) (rearBlock b j W f g * (-(t:ℤ))) := by
  have h := (rel_rear Nat.prime_three (by decide) (by positivity : 0<3^j*g) (dvd_mul_right (3^j) g) f b).scale
    (↑(W/(f+1):ℕ))
  have he : 3^j*g*3^b=t*g := by rw [ht,pow_add];ring
  rw [he,mul_assoc,← Nat.cast_one (R:=ℤ),← Nat.cast_add,
    ← Nat.cast_mul,Nat.mul_div_cancel' hw,Nat.cast_mul] at h
  rw [rearBlock,if_neg (by omega : f ≠ 1)]
  convert! h using 1
  ring
