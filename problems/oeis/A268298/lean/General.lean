import Square
open Finset OMA.S_oeis_a268298
namespace A268298

def boundary (p r t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal, (G (t*z.2*p^r) z.1 - G (z.1*p^r) (t*z.2))

lemma split_boundary {p k L : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (hL : 0 < L) (r : ℕ) (h3 : ¬3 ∣ L*p^(r+2)) :
    a (3^k*(L*p^(r+2)))-1 = interior p r (3^(k+1)) L + boundary p (r+2) (3^(k+1)) L := by
  have hp0 := hp.pos
  rw [residual (by positivity) h3,sum_prime_factor hp hc _ (fun f g => G (3^(k+1)*g) f),
    interior,boundary,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  simp_rw [← mul_assoc (3^(k+1))]
  rw [split_inner,G_swap (3^(k+1)*z.2),sub_eq_add_neg,add_assoc]

lemma interior_iter {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (L h i : ℕ) :
    interior p (h+2*i) t L ≡ (p:ℤ)^i * interior p h t L [ZMOD (p:ℤ)^(h+2+i)] := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show h+2*(i+1)=h+2*i+2 by omega]
    have hh := interior_lift hp ht L (h+2*i)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : h+2+(i+1) ≤ h+2*i+3))).trans
    have hx := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^i),← pow_succ] at hx
    exact hx

theorem boundary_obstruction {p k L h i : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^(h+2*i+2)) (he : a (3^k*(L*p^(h+2*i+2))) = 1) :
    (p:ℤ)^(h+2+i) ∣ (p:ℤ)^i * interior p h (3^(k+1)) L +
      boundary p (h+2*i+2) (3^(k+1)) L := by
  have hh := (interior_iter hp (by positivity : 0 < 3^(k+1)) L h i).add_right
    (boundary p (h+2*i+2) (3^(k+1)) L)
  rw [← split_boundary hp hc hL _ h3,he,sub_self] at hh
  exact Int.modEq_zero_iff_dvd.mp hh.symm

lemma choose_front {p x y b m : ℕ} (hp : p.Prime) (hd : p^(b+m) ∣ x)
    (hx : 0 < x) (h1 : 1 < y) (hy : ¬p^b ∣ y-1) : (p:ℤ)^(m+1) ∣ F x y := by
  rw [F]
  apply dvd_mul_of_dvd_right
  suffices p^(m+1) ∣ x.choose (y-1) by exact_mod_cast this
  apply prime_split_aux hp b m _ _ hy
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [show y-1=y-2+1 by omega,mul_comm,← Nat.add_one_mul_choose_eq]
  exact dvd_mul_of_dvd_left hd _

lemma choose_back {p x y b m : ℕ} (hp : p.Prime) (hd : p^(b+m) ∣ x)
    (hx : 0 < x) (hy : ¬p^b ∣ y+1) : (p:ℤ)^(m+1) ∣ F y x := by
  rw [F]
  apply dvd_mul_of_dvd_right
  suffices p^(m+1) ∣ y.choose (x-1) by exact_mod_cast this
  apply prime_split_aux hp b m _ _ hy
  rw [Nat.add_one_mul_choose_eq, Nat.sub_add_cancel hx]
  exact dvd_mul_of_dvd_right hd _

def avoids (p b y : ℕ) : Prop := y = 1 ∨ (¬p^b ∣ y-1) ∧ ¬p^b ∣ y+1

lemma avoid_end {p x y b m : ℕ} (hp : p.Prime) (hd : p^(b+m) ∣ x)
    (hx : 2 < x) (hy : 0 < y) (h : avoids p b y) :
    G x y ≡ 0 [ZMOD (p:ℤ)^(m+1)] := by
  rcases h with rfl|⟨h1,h2⟩
  · rw [G_unit hx]
  have hy' : 1 < y := by
    by_contra! ht
    exact h1 (by rw [show y=1 by omega];simp)
  rw [G,B,if_neg hy'.ne',if_neg (by omega : x ≠ 1),sub_zero,add_zero,Int.modEq_zero_iff_dvd]
  exact dvd_sub (choose_front hp hd (by omega) hy' h1) (choose_back hp hd (by omega) h2)

lemma boundary_vanish {p t L b m r : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hr : b+m ≤ r) (hp' : 2 < p^r)
    (ha : ∀ f ∈ L.divisors, avoids p b f ∧ avoids p b (t*f)) :
    boundary p r t L ≡ 0 [ZMOD (p:ℤ)^(m+1)] := by
  rw [boundary,Int.modEq_zero_iff_dvd]
  apply dvd_sum
  intro z hz
  have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hz
  have hg := Nat.snd_mem_divisors_of_mem_antidiagonal hz
  have hf0 := Nat.pos_of_mem_divisors hf
  have hu0 := Nat.mul_pos ht (Nat.pos_of_mem_divisors hg)
  have aux {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : avoids p b y) :
      (p:ℤ)^(m+1) ∣ G (x*p^r) y :=
    Int.modEq_zero_iff_dvd.mp (avoid_end hp (dvd_mul_of_dvd_right (pow_dvd_pow p hr) _)
      (hp'.trans_le (Nat.le_mul_of_pos_left (p^r) hx)) hy h)
  exact dvd_sub (aux hu0 hf0 (ha _ hf).1) (aux hf0 hu0 (ha _ hg).2)

lemma interior_zero {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (L : ℕ) :
    interior p 0 t L ≡ (p:ℤ)*central t L [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.one_lt
  rw [interior,central,mul_sum]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  have h0 := Nat.mul_pos ht hg
  have hh := (F_scale (x := t*z.2) hp (by decide : 0 < 1) hf).sub
    (F_scale (x := z.1) hp (by decide : 0 < 1) h0)
  simpa [inner,G,B,hp.ne_one,mul_sub] using hh

lemma interior_even {p t s : ℕ} (hp : p.Prime) (ht : 0 < t) (L : ℕ) (hs : 0 < s) :
    interior p (2*s-2) t L ≡ (p:ℤ)^s*central t L [ZMOD (p:ℤ)^(s+1)] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hh := interior_iter hp ht L 0 i
  rw [zero_add,zero_add,show 2+i=i+1+1 by omega] at hh
  rw [show 2*(i+1)-2=2*i by omega]
  apply hh.trans
  have h := (interior_zero hp ht L).mul_left' (c := (p:ℤ)^i)
  rw [← pow_add,← mul_assoc,← pow_succ] at h
  exact h

theorem even_general {p k L s : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^(2*s)) (hs : 0 < s)
    (ha : ∀ f ∈ L.divisors, avoids p s f ∧ avoids p s (3^(k+1)*f))
    (he : a (3^k*(L*p^(2*s))) = 1) :
    (p:ℤ) ∣ central (3^(k+1)) L := by
  have hp2 : 2 < p^(2*s) := by
    have hh : 2^2 ≤ p^(2*s) := by have := hp.two_le;gcongr <;> omega
    omega
  have hh := (interior_even hp (by positivity : 0 < 3^(k+1)) L hs).add
    (boundary_vanish hp (by positivity) (by omega : s+s ≤ 2*s) hp2 ha)
  have hr : 2*s-2+2 = 2*s := by omega
  have h0 := split_boundary (k := k) hp hc hL (2*s-2) (by rwa [hr])
  rw [hr,he,sub_self] at h0
  rw [← h0, add_zero] at hh
  have hd := Int.modEq_zero_iff_dvd.mp hh.symm
  have hp0 := hp.pos
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity : (p:ℤ)^s ≠ 0)] at hd
  exact hd
#print axioms even_general
