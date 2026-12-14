import TwoThree
open Finset OMA.S_oeis_a268298
namespace A268298

lemma even_opposing {p d k : ℕ} (hd : 2 ≤ d) (hu : 3^(k+1)*(2*d) < p)
    (h3 : ¬3 ∣ 2*d*p) (he : a (3^k*(2*d*p))=1) :
    ∃ x y : ℕ, x*y=2*d*p ∧ 2*d<x ∧ d<2*y ∧
      G (3^(k+1)*y) x * G (3^(k+1)*d) (2*p) < 0 := by
  let t := 3^(k+1)
  change t*(2*d)<p at hu
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht' : 3 ≤ t*d := ht.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < d))
  have h2 : 2*(t*d) < p := by nlinarith
  have h1 : 2*p*d=2*d*p := by ring
  have hP : t*(2*d*p)=t*d*(2*p) := by ring
  by_cases hk : k=0
  · have ht3 : t=3 := by unfold t;rw [hk];rfl
    rw [ht3] at hu
    have hh : 9*(2*d)^2 ≤ t*d*(2*p) := by rw [ht3];nlinarith [Nat.mul_le_mul_left d hu]
    have hc : ∑ i ∈ Ico 1 (2*d+1), mag (t*d*(2*p)) i < mag (t*d*(2*p)) (t*d) := by
      have h := mag_total (by omega) hh
      rw [sum_Ico_succ_top (by omega : 1 ≤ 2*d)]
      apply lt_trans (Nat.add_lt_add_right h _)
      rw [ht3,mag_prod (by omega : 0 < 2*d) (show 3*d*(2*p)=2*d*(3*p) by ring),
        mag_prod (by omega : 0 < 3*d) rfl]
      have := two_three_ratio hd (by omega : 6*d ≤ p)
      omega
    obtain ⟨x,y,_,_,hxy,hn,hb⟩ := opposing_exists8 (D:=t*d) h3 he (by omega) (by omega : 0 < d) h1
      (min_eq_left (by omega : t*d ≤ 2*p)) hP ht' (by omega) (by omega) hc
    change 2*d < min (t*y) x at hb
    rw [ht3] at hb
    exact ⟨x,y,hxy,by omega,by omega,hn⟩
  have ht9 : 9 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  obtain ⟨x,y,_,_,hxy,hn,hb⟩ := opposition (D:=t*d) h3 he (by omega) (by omega : 0 < d) h1
    (min_eq_left (by omega : t*d ≤ 2*p)) hP ht' (by omega)
  change cutoff (t*d) (2*p) < min (t*y) x at hb
  have hs : t*d < 2*min (t*y) x := by unfold cutoff at hb; split_ifs at hb <;> omega
  refine ⟨x,y,hxy,by nlinarith [Nat.mul_le_mul_right d ht9,min_le_right (t*y) x],?_,hn⟩
  apply (Nat.mul_lt_mul_left (by omega : 0 < t)).mp
  rw [mul_left_comm];omega
#print axioms even_opposing

lemma even_only_opponent {p d x y : ℕ} (hp : p.Prime) (hd : 0 < d)
    (h3 : ¬3 ∣ 2*d*p) (hxy : x*y=2*d*p) (hx : 2*d<x) (hy : d<2*y) :
    (x=p ∧ y=2*d) ∨ (x=2*p ∧ y=d) := by
  obtain ⟨hpx,hyl⟩ := (prime_cofactor_pair hp hxy).resolve_right
    (fun h => hx.not_ge (Nat.le_of_dvd (by omega) h.2))
  obtain ⟨v,rfl⟩ := hpx
  have hv : y*v=2*d := by apply Nat.mul_right_cancel hp.pos;rw [← hxy];ring
  have hv4 : v < 4 := by
    by_contra! hh
    have := Nat.mul_le_mul_left y hh
    omega
  have hv3 : v ≠ 3 := by
    intro h
    apply h3
    rw [← hv,h]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  interval_cases v
  · rw [mul_zero] at hv;omega
  · left;rw [mul_one] at hv ⊢;exact ⟨rfl,hv⟩
  · right;rw [mul_comm p];rw [Nat.mul_two] at hv;exact ⟨rfl,by omega⟩
  exact (hv3 rfl).elim

theorem even_four_general {p L k : ℕ} (hp : Odd p) (hL : 0 < L) (h4 : 4 ∣ L)
    (h3 : ¬3 ∣ L*p) (hu : 3^(k+1)*L < p)
    (hadj : ∀ x y : ℕ, x*y=L*p → L<x → L<4*y →
      (x=p ∧ y=L) ∨ (x=2*p ∧ 2*y=L)) :
    a (3^k*(L*p)) ≠ 1 := by
  intro he
  obtain ⟨a,rfl⟩ := h4
  rw [show 4*a=2*(2*a) by ring] at hu h3 he hadj
  have ht : 0 < 3^(k+1) := by positivity
  have h2 := Nat.le_mul_of_pos_left (2*(2*a)) ht
  obtain ⟨x,y,hxy,hx,hy,hn⟩ := even_opposing (by omega) hu h3 he
  have ha : 0 < a := by omega
  rcases hadj x y hxy hx (by omega) with ⟨hxx,hyy⟩|⟨hxx,hyy⟩
  · subst x y
    rw [G_swap (3^(k+1)*(2*(2*a))) _, G_swap (3^(k+1)*(2*a)) _,
      mul_left_comm (3^(k+1)) 2 (2*a),mul_left_comm (3^(k+1)) 2 a] at hn
    have hh := even_neg (by omega : 1 < p) (by positivity : 0 < 2*(3^(k+1)*a))
      (Or.inl hp)
    have hh' := even_neg (by omega : 1 < 2*p) (by positivity : 0 < 3^(k+1)*a)
      (Or.inr (by rw [mul_left_comm (3^(k+1)) 2 (2*a),mul_left_comm (3^(k+1)) 2 a] at hu;omega))
    exact (mul_nonneg (neg_nonneg.mpr hh) (neg_nonneg.mpr hh')).not_gt hn
  have hy' : y=2*a := by omega
  subst x y
  exact (mul_self_nonneg _).not_gt hn
#print axioms even_four_general

theorem large_even_four {p L k : ℕ} (hp : p.Prime) (hL : 0 < L) (h4 : 4 ∣ L)
    (h3 : ¬3 ∣ L*p) (hu : 3^(k+1)*L < p) :
    a (3^k*(L*p)) ≠ 1 := by
  have ht : 0 < 3^(k+1) := by positivity
  have hv := Nat.le_mul_of_pos_left L ht
  obtain ⟨d,rfl⟩ := h4
  rw [show 4*d=2*(2*d) by ring] at hu h3 hv ⊢
  apply even_four_general (hp.odd_of_ne_two (by omega)) (by omega) (by omega) h3 hu
  intro x y hxy hx hy
  rcases even_only_opponent hp (by omega) h3 hxy hx (by omega) with h|⟨h1,h2⟩
  · exact Or.inl h
  exact Or.inr ⟨h1,by omega⟩
#print axioms large_even_four
