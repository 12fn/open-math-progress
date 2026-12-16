import CentralUniversal
open Finset OMA.S_oeis_a268298
namespace A268298

lemma central_small_odd {p q y : ℕ} (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (h : 2*p < q) (hy : y ∣ p*q) (ho : Odd y) (hyp : y ≤ p) (n : ℕ) (hd : 2^n ∣ p*q) :
    2^n*y ≤ p := by
  induction n with
  | zero => simpa using hyp
  | succ n ih =>
    have hh := ih ((pow_dvd_pow 2 (by omega : n ≤ n+1)).trans hd)
    have hv := ((Nat.coprime_two_left.mpr ho).pow_left (n+1)).mul_dvd_of_dvd_of_dvd hd hy
    exact hadj _ hv (by rw [pow_succ',mul_assoc];omega)

lemma central_opponent_sign {p q x y t n : ℕ}
    (hadj : ∀ z : ℕ, z ∣ p*q → z < q → z ≤ p)
    (h : 2*p < q) (ht : t*p < 4*q) (hd : 2^n ∣ p*q)
    (hxy : x*y=p*q) (hx : p<x) (hy : p < 2^n*y) (ht0 : 0 < t) :
    0 ≤ G (t*y) x := by
  have hxq : q ≤ x := le_of_not_gt (fun hh => hx.not_ge (hadj x ⟨y,hxy.symm⟩ hh))
  have hyp : y ≤ p := (Nat.mul_le_mul_left_iff (by omega : 0 < q)).mp
    ((Nat.mul_le_mul_right y hxq).trans_eq (hxy.trans (mul_comm _ _)))
  have hey : Even y := by
    by_contra hno
    exact hy.not_ge (central_small_odd hadj h ⟨x,hxy.symm.trans (mul_comm _ _)⟩
      (Nat.not_even_iff_odd.mp hno) hyp n hd)
  have hy0 : 0 < y := by by_contra! h';rw [show y=0 by omega,mul_zero] at hy;omega
  have he : Odd x ∨ t*y<x-1 := by
    rcases Nat.even_or_odd x with ⟨a,ha⟩|ho
    · right
      have ha' : q ≤ a := le_of_not_gt fun hh => by
        have hv := hadj a ((show a ∣ x from ⟨2,by omega⟩).trans ⟨y,hxy.symm⟩) hh
        omega
      have h2 : 2*y ≤ p := (Nat.mul_le_mul_right_iff (by omega : 0 < q)).mp (by
        nlinarith [Nat.mul_le_mul_right y ha'])
      have h3 := Nat.mul_le_mul_left t h2
      obtain ⟨w,hw⟩ := hey.mul_left t
      rw [mul_left_comm] at h3;omega
    exact Or.inl ho
  obtain ⟨u,hu⟩ := hey.mul_left t
  have hut := Nat.mul_pos ht0 hy0
  rw [G_swap,neg_nonneg,hu,← two_mul]
  rw [hu,← two_mul] at he
  exact even_neg (by omega) (by omega) he
#print axioms central_opponent_sign

lemma central_stride {p q k n c u : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p)
    (hadj : ∀ z : ℕ, z ∣ p*q → z < q → z ≤ p)
    (hd : 2^n ∣ p*q) (hc : 2^n=2*c) (hu : p=c*u)
    (h : 2*p < q) (ht : 3^(k+1)*p < 4*q) (ht' : 2*c ≤ 3^(k+1))
    (hl : 5*(3^(k+1)*u) ≤ 2*(c*q)) (he : a (3^k*(p*q))=1) : False := by
  let t := 3^(k+1)
  have ht3 : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hp : 0 < c*u)
  have htu := Nat.le_mul_of_pos_right t hu0
  change 5*(t*u) ≤ 2*(c*q) at hl
  have heq : c*q*u=p*q := by rw [hu];ring
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he (by omega : 1 < c*q) hu0 heq
    (min_eq_left (by omega : t*u ≤ c*q)) (show t*(p*q)=t*u*(c*q) by rw [hu];ring)
    (by change 3 ≤ t*u;omega) (by change 3*(t*u) ≤ 2*(c*q);omega)
  change cutoff (t*u) (c*q) < min (t*y) x at hb
  have hv : t*u < 2*min (t*y) x := by unfold cutoff at hb;split_ifs at hb <;> omega
  have hpy : p < 2^n*y := by
    have hu' : u < 2*y := (Nat.mul_lt_mul_left (by omega : 0 < t)).mp (by rw [mul_left_comm];omega)
    have hc0 : 0 < c := Nat.pos_of_mul_pos_right (hu ▸ hp : 0 < c*u)
    rw [hc,hu, mul_comm 2 c,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hu' hc0
  have hpx : p < x := by
    change 2*c ≤ t at ht'
    nlinarith [Nat.mul_le_mul_right u ht',min_le_right (t*y) x]
  have h1 := central_opponent_sign hadj h ht hd hxy hpx hpy (by positivity)
  have h2 := central_opponent_sign hadj h ht hd heq (by nlinarith)
    (by rw [hc];nlinarith) (by positivity)
  exact (mul_nonneg h1 h2).not_gt hn
#print axioms central_stride

theorem central_four_tight {p q k : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p) (hk : 1 ≤ k)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (h4 : 4 ∣ p*q) (he : a (3^k*(p*q))=1) : 8*q < 5*(3^(k+1)*p) := by
  by_contra! h
  have ht : 9 ≤ 3^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  have hh := Nat.mul_le_mul_right p ht
  have ho := central_odd_right hp (by omega) hadj
  have hc : Nat.Coprime 4 q := (Nat.coprime_two_left.mpr ho).pow_left 2
  obtain ⟨u,hu⟩ := (show 2 ∣ 4 by decide).trans (hc.dvd_of_dvd_mul_right h4)
  exact central_stride (n:=2) h3 hp hadj h4 rfl hu (by omega) (by omega) (by omega)
    (by nlinarith [congrArg (fun x => 3^(k+1)*x) hu]) he
#print axioms central_four_tight

theorem central_eight_tight {p q k : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p) (hk : 1 ≤ k)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (h8 : 8 ∣ p*q) (he : a (3^k*(p*q))=1) : 4*q < 3^(k+1)*p := by
  by_contra! h
  have ht : 9 ≤ 3^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  have hh := Nat.mul_le_mul_right p ht
  have ho := central_odd_right hp (by omega) hadj
  have hc : Nat.Coprime 8 q := (Nat.coprime_two_left.mpr ho).pow_left 3
  obtain ⟨u,hu⟩ := (show 4 ∣ 8 by decide).trans (hc.dvd_of_dvd_mul_right h8)
  have hlt : 3^(k+1)*p < 4*q := lt_of_le_of_ne h (by
    intro h'
    have hd : 3 ∣ 4*q := h' ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : k+1 ≠ 0)) _
    exact h3 (dvd_mul_of_dvd_right ((Nat.prime_three.dvd_or_dvd hd).resolve_left (by decide)) _))
  exact central_stride (n:=3) h3 hp hadj h8 rfl hu (by omega) hlt (by omega)
    (by nlinarith [congrArg (fun x => 3^(k+1)*x) hu]) he
#print axioms central_eight_tight
