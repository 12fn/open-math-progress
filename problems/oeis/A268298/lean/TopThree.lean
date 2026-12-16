import LargeEven
open Finset OMA.S_oeis_a268298
namespace A268298

lemma top_side {t g y : ℕ} (hy : 1 < y) (ht : y+1<t) (hg : 0 < g) (k : ℕ)
    (h : y ≤ 3^k) (he : t=3^(k+2)) :
    ∃ z : ℤ, z ≡ 1 [ZMOD 27] ∧
      G (t*g) y * ((y:ℤ)-1) = -((t:ℤ)*g*z) := by
  have htg : y+1 < t*g := ht.trans_le (Nat.le_mul_of_pos_right _ hg)
  have hd : 0 < t*g := by omega
  refine ⟨_,alt_many (d:=t*g-1) (b:=k) (m:=2) (i:=y-2) Nat.prime_three
    (by rw [Nat.sub_add_cancel hd,he];exact dvd_mul_right _ _) (by omega),?_⟩
  rw [G_F hy htg,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ y),F_mul hd hy,
    Nat.cast_mul,Nat.cast_one]
#print axioms top_side

lemma top_weight {p k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (h : 9*p^(r+1) ≤ 3^(k+1)) (ht : 2*p^(r+2)<3*3^(k+1))
    (he : a (3^k*p^(r+2))=1)
    (W V : ℤ) (w : ℕ → ℤ)
    (hw : ∀ i : ℕ, 0 < i → i ≤ r+1 → w i * ((p:ℤ)^i-1) = W)
    (hv : V*((p:ℤ)^(r+2)+1)=W) :
    ∃ u : ℤ, u ≡ 1 [ZMOD 3] ∧
      (∑ j ∈ range (r+1), w (j+1)*(p:ℤ)^(r-j+1)) + V*u ≡ 0 [ZMOD 27] := by
  let t := 3^(k+1)
  have hp0 := hp.pos
  have hp1 := hp.one_lt
  have hpow : 0 < p^(r+1) := by positivity
  have hk : k+1=k-1+2 := by
    by_cases h1 : k=0
    · rw [h1] at h;omega
    omega
  have h9 : p^(r+1) ≤ 3^(k-1) := by rw [hk,pow_add 3] at h;omega
  obtain ⟨hlt,hi⟩ := inner_endpoint hp hp3 hp2 he
  obtain ⟨u,hu,hu'⟩ := cube_end (M:=p^(r+2)) (k:=k) (by omega) (by omega)
  rw [Nat.cast_pow p] at hu'
  refine ⟨u,hu,?_⟩
  have ht0 : 0 < t := by unfold t;positivity
  have hs : (∑ j ∈ range (r+1), G (t*p^(r-j+1)) (1*p^(j+1))*W) ≡
      (∑ j ∈ range (r+1), -((t:ℤ)*(w (j+1)*(p:ℤ)^(r-j+1)))) [ZMOD (t:ℤ)*27] := by
    apply Int.ModEq.sum
    intro j hj
    have hj' := mem_range.mp hj
    have h1 := Nat.pow_le_pow_right hp0 (show j+1 ≤ r+1 by omega)
    obtain ⟨z,hz,hz'⟩ := top_side (t:=t) (one_lt_pow₀ hp1 (by omega : j+1 ≠ 0))
      (by unfold t;omega) (by positivity : 0 < p^(r-j+1)) (k-1) (h1.trans h9) (by unfold t;rw [hk])
    rw [Nat.cast_pow p,Nat.cast_pow p] at hz'
    rw [one_mul,← hw (j+1) (by omega) (by omega),mul_comm (w _),← mul_assoc,hz']
    have hh := (hz.mul_left (w (j+1)*(p:ℤ)^(r-j+1))).mul_left' (c:=(t:ℤ))
    convert! hh.neg using 1 <;> ring
  rw [← sum_mul,sum_neg_distrib,← mul_sum] at hs
  change inner p r (3^(k+1)) 1 * W ≡ _ [ZMOD _] at hs
  rw [hi,← hv,mul_comm V,← mul_assoc,hu'] at hs
  have h1 := hs.symm.neg
  rw [neg_neg] at h1
  have h2 := h1.add_right ((t:ℤ)*(V*u))
  rw [← mul_add,show -(↑(3^(k+1):ℕ)*u*V)+(t:ℤ)*(V*u)=0 by dsimp [t];ring] at h2
  exact Int.ModEq.mul_left_cancel' (by positivity : (t:ℤ) ≠ 0) (by rw [mul_zero];exact h2)
#print axioms top_weight
