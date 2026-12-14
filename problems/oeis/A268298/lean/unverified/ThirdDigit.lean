import Vander
open Finset OMA.S_oeis_a268298
namespace A268298

lemma even_third_seed {p t : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : p^5 < t) (hd : p^5 ∣ t-1) :
    inner p 8 t 1 ≡ (p:ℤ)^5*(1+p+p^2) [ZMOD (p:ℤ)^8] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  have lo (a b : ℕ) (ha : 8 ≤ a) (hb : 0 < b) :
      G (t*p^a) (p^b) ≡ 0 [ZMOD (p:ℤ)^8] :=
    G_both hp (by decide) (dvd_mul_of_dvd_right (pow_dvd_pow _ ha) _)
      (dvd_pow_self _ hb.ne') (by positivity) (by positivity)
  have hi (a b : ℕ) (ha : 0 < a) (hb : 8 ≤ b) :
      G (t*p^a) (p^b) ≡ 0 [ZMOD (p:ℤ)^8] := by
    rw [G_swap]
    simpa only [neg_zero] using (G_both hp (by decide : 0 < 8) (pow_dvd_pow p hb)
      (dvd_mul_of_dvd_right (dvd_pow_self p ha.ne') t) (by positivity) (by positivity)).neg
  have h1 := (lo 9 1 (by decide) (by decide)).add (lo 8 2 (by decide) (by decide))
  have h2 := h1.add (even_third_lo (a:=7) (b:=3) hp ht hd (by decide) (by decide) (by decide))
  have h3 := h2.add (even_third_lo (a:=6) (b:=4) hp ht hd (by decide) (by decide) (by decide))
  have h4 := h3.add (even_third_hi (a:=5) (b:=5) hp ho ht hd (by decide) (by decide) (by decide))
  have h5 := h4.add (even_third_hi (a:=4) (b:=6) hp ho ht hd (by decide) (by decide) (by decide))
  have h6 := h5.add (even_third_hi (a:=3) (b:=7) hp ho ht hd (by decide) (by decide) (by decide))
  have h := (h6.add (hi 2 8 (by decide) (by decide))).add (hi 1 9 (by decide) (by decide))
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,one_mul] 
  rw [Nat.choose_self,Nat.choose_eq_zero_of_lt (pow_lt_pow_right₀ hp.one_lt (by decide : 4 < 6)),
    Nat.choose_eq_zero_of_lt (pow_lt_pow_right₀ hp.one_lt (by decide : 3 < 7))] at h
  convert! h using 1
  push_cast
  ring
#print axioms even_third_seed

lemma even_third {p t s : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : p^5 < t) (hd : p^5 ∣ t-1) (hs : 5 ≤ s) :
    inner p (2*s-2) t 1 ≡ (p:ℤ)^s*(1+p+p^2) [ZMOD (p:ℤ)^(s+3)] := by
  induction s, hs using Nat.le_induction with
  | base => exact even_third_seed hp ho ht hd
  | succ s hs ih =>
    rw [show 2*(s+1)-2=2*s-2+2 by omega]
    have hh := inner_lift hp (by omega : 0 < t) (by decide : 0 < 1) (2*s-2)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : s+1+3 ≤ 2*s-2+3))).trans
    have h := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^s),← pow_succ] at h
    exact h

lemma signed_step {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    F (x-1) (y+1) = F (x-1) y + F x (y+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  simp only [F,Nat.succ_sub_one,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
  ring

lemma second_block {p b t : ℕ} (hp : p.Prime) (ht : 0 < t) (hu : t ≤ 2*p^b) :
    ∃ e : ℕ, e ≤ 1 ∧ F (p^(b+2)-1) t ≡ 1-(p:ℤ)^2*e [ZMOD (p:ℤ)^3] := by
  have hp0 := hp.pos
  have hm : 0 < p^(b+2) := by positivity
  have h1 (j : ℕ) (hj : 0 < j) (h : j ≤ p^b) :
      F (p^(b+2)-1) j ≡ 1 [ZMOD (p:ℤ)^3] := by
    exact alt_many (m:=2) (b:=b) hp (by rw [Nat.sub_add_cancel hm]) (by omega)
  by_cases h : t ≤ p^b
  · exact ⟨0,by decide,by simpa using h1 t ht h⟩
  refine ⟨1,by decide,?_⟩
  have h0 : 0 < p^b := by positivity
  have hh := constant_block (m:=2) (b:=b) hp (by omega : 0 < p^b+1) (by omega : p^b+1 ≤ t)
    (by
      intro i hi hi'
      rintro ⟨j,rfl⟩
      rcases lt_or_ge j 2 with h|h
      · have := Nat.mul_le_mul_left (p^b) (show j ≤ 1 by omega);omega
      have := Nat.mul_le_mul_left (p^b) h;omega)
  have h2 := F_shift_id hm h0
  rw [Nat.cast_pow,Nat.cast_pow,pow_add (p:ℤ)] at h2
  have h3 : F (p^(b+2)) (p^b+1) = -(F (p^(b+2)-1) (p^b)*(p:ℤ)^2) := by
    apply mul_left_cancel₀ (by positivity : (p:ℤ)^b ≠ 0)
    linear_combination h2
  have h4 := h1 _ h0 le_rfl
  rw [signed_step hm h0,h3,← sub_eq_add_neg] at hh
  rw [Nat.cast_one,mul_one]
  exact hh.symm.trans (by simpa using h4.sub (h4.mul_right ((p:ℤ)^2)))
#print axioms second_block
