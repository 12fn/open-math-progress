import Obstruct
open Finset OMA.S_oeis_a268298
namespace A268298

lemma exp_five_four : Real.exp (5/4) ≤ 4 := by
  by_contra! h
  have h1 := pow_lt_pow_left₀ h (by norm_num) (by decide : (4:ℕ) ≠ 0)
  have h2 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide : (5:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul,show (↑(4:ℕ) : ℝ)*(5/4)=↑(5:ℕ)*1 by norm_num, Real.exp_nat_mul] at h1
  linarith

lemma exp_ratio {x y k : ℕ} (hx : 0 < x) (h : 4*k*y ≤ 5*x) :
    (x+y)^k ≤ 4*x^k := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy : (4:ℝ)*k*y ≤ 5*x := by exact_mod_cast h
  have hh : (k:ℝ)*((y:ℝ)/x) ≤ 5/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hx']
    linarith
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  calc
    _ = ((y:ℝ)/x+1)^k*x^k := by rw [← mul_pow,add_mul,div_mul_cancel₀ _ hx'.ne',one_mul,add_comm]
    _ ≤ Real.exp ((y:ℝ)/x)^k*x^k := by
      gcongr
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right ((Real.exp_monotone hh).trans exp_five_four) (by positivity)

lemma binom_compare {m n k : ℕ} (hkn : k < n) (hn : n ≤ m)
    (h : 4*k*(m-n) ≤ 5*(n-k)) :
    m.choose k ≤ 4*n.choose k := by
  have hh := ratio_iter (f := m.choose) (g := n.choose) (x := n-k) (y := m-k)
    (Nat.zero_le k) (fun i hi hi' => Nat.choose_pos (by omega)) (by
      intro i hi hi'
      have he : (n-k)*(m-i) ≤ (m-k)*(n-i) := by
        rw [show m-i=m-k+(k-i) by omega, show n-i=n-k+(k-i) by omega]
        nlinarith [Nat.mul_le_mul_right (k-i) (by omega : n-k ≤ m-k)]
      apply (Nat.mul_le_mul_right_iff (by omega : 0 < i+1)).mp
      calc
        _ = (n-k)*(m.choose (i+1)*(i+1))*n.choose i := by ac_rfl
        _ = m.choose i*n.choose i*((n-k)*(m-i)) := by rw [Nat.choose_succ_right_eq];ac_rfl
        _ ≤ m.choose i*n.choose i*((m-k)*(n-i)) := Nat.mul_le_mul_left _ he
        _ = _ := by rw [mul_assoc _ (n.choose (i+1)) (i+1),Nat.choose_succ_right_eq];ac_rfl)
  simp at hh
  have ha := exp_ratio (by omega : 0 < n-k) h
  rw [show n-k+(m-n)=m-k by omega] at ha
  have hkn0 : 0 < n-k := by omega
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (n-k)^k)).mp
  exact hh.trans ((Nat.mul_le_mul_right (n.choose k) ha).trans_eq (by ac_rfl))

lemma mag_double {P j : ℕ} (hj : 0 < j) (h : 9*(j+1)^2 ≤ P) :
    2*mag P j ≤ mag P (j+1) := by
  let n := P/(j+1)
  let m := P/j
  have hn : 9*(j+1) ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < j+1)).mpr (by nlinarith)
  have hm : n ≤ m := Nat.div_le_div_left (by omega) hj
  have ha : j*m ≤ P := Nat.mul_div_le _ _
  have hb : P < (j+1)*(n+1) := Nat.lt_mul_div_succ P (by omega)
  have hd : j*(m-n) ≤ n+j := by
    rw [Nat.mul_sub,Nat.sub_le_iff_le_add]
    nlinarith
  have hx := binom_compare (m := m) (n := n) (k := j-1) (by omega) hm (by
    rw [mul_assoc]
    have hh := Nat.mul_le_mul_right (m-n) (show j-1 ≤ j by omega)
    omega)
  have he : n.choose j * j = n.choose (j-1)*(n-(j-1)) := by
    simpa only [Nat.sub_add_cancel hj] using Nat.choose_succ_right_eq n (j-1)
  rw [mag,mag,Nat.add_sub_cancel]
  change 2*m.choose (j-1) ≤ n.choose j
  apply (Nat.mul_le_mul_right_iff hj).mp
  rw [he]
  nlinarith [Nat.mul_le_mul_right j hx,
    Nat.mul_le_mul_left (n.choose (j-1)) (by omega : 8*j ≤ n-(j-1))]

lemma mag_total {P d : ℕ} (hd : 0 < d) (h : 9*d^2 ≤ P) :
    ∑ i ∈ Ico 1 d, mag P i < mag P d := by
  induction d, hd using Nat.le_induction with
  | base => simp [mag]
  | succ d hd ih =>
    have hh := ih (by nlinarith)
    have h' := mag_double hd h
    rw [sum_Ico_succ_top (show 1 ≤ d from hd)]
    omega

lemma signed_sparse {α : Type*} [DecidableEq α] {P : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) (hne : S.Nonempty)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hl : ∀ i ∈ S, 9*(z i)^2 ≤ P)
    (hmag : ∀ i ∈ S, |w i| = (mag P (z i) : ℤ)) :
    ∑ i ∈ S, w i ≠ 0 := by
  obtain ⟨j,hj,hm⟩ := S.exists_max_image z hne
  have hs : (S.erase j).image z ⊆ Ico 1 (z j) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hne',hi'⟩ := mem_erase.mp hi
    exact mem_Ico.mpr ⟨hpos i hi',lt_of_le_of_ne (hm i hi')
      (fun he => hne' (hinj hi' hj he))⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag P) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono (erase_subset _ _))] at h1
  have hh := h1.trans_lt (mag_total (hpos j hj) (hl j hj))
  intro he
  have h2 := abs_sum_le_sum_abs w (S.erase j)
  have h3 := sum_erase_add S w hj
  rw [he] at h3
  rw [eq_neg_of_add_eq_zero_left h3,abs_neg,hmag j hj] at h2
  have h4 : (∑ i ∈ S.erase j, |w i|) = ∑ i ∈ S.erase j, (mag P (z i) : ℤ) :=
    sum_congr rfl (fun i hi => hmag i (mem_of_mem_erase hi))
  rw [h4,← Nat.cast_sum] at h2
  exact (not_le_of_gt hh) (by exact_mod_cast h2)

lemma abs_B_min {P d e : ℕ} (hd : 0 < d) (he : 0 < e) (hp : P = d*e)
    (h : 9*(min d e)^2 ≤ P) : |B d e| = (mag P (min d e) : ℤ) := by
  have aux {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) (heq : P = x*y)
      (hl : 9*x^2 ≤ P) : |B y x| = (mag P x : ℤ) := by
    have hj : 9*x ≤ y := (Nat.mul_le_mul_left_iff hx).mp (by nlinarith)
    rw [mag_prod hx heq,B,F,F,Nat.choose_eq_zero_of_lt (by omega : x < y-1),
      Nat.cast_zero,mul_zero,sub_zero,abs_mul]
    simp
  rcases le_total d e with hde|hed
  · rw [min_eq_left hde] at h ⊢
    rw [show B d e = -B e d by unfold B;ring,abs_neg]
    exact aux hd hde hp h
  · rw [min_eq_right hed] at h ⊢
    exact aux he hed (hp.trans (mul_comm _ _)) h

lemma min_inj {t M : ℕ} (hn : 0 < t) (ht : 3 ∣ t) (h3 : ¬3 ∣ M) :
    Set.InjOn (fun z : ℕ × ℕ => min (t*z.2) z.1) ↑M.divisorsAntidiagonal := by
  intro z hz y hy he
  have hz' := Nat.mem_divisorsAntidiagonal.mp hz
  have hy' := Nat.mem_divisorsAntidiagonal.mp hy
  have hp := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hq := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  have heq := hz'.1.trans hy'.1.symm
  dsimp at he
  rcases min_choice (t*z.2) z.1 with h|h <;> rcases min_choice (t*y.2) y.1 with h'|h' <;>
    rw [h,h'] at he
  · have hh := Nat.eq_of_mul_eq_mul_left hn he
    rw [← hh] at heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq heq) hh
  · exact (h3 (hy'.1 ▸ dvd_mul_of_dvd_left (he ▸ dvd_mul_of_dvd_left ht z.2) y.2)).elim
  · exact (h3 (hz'.1 ▸ dvd_mul_of_dvd_left (he.symm ▸ dvd_mul_of_dvd_left ht y.2) z.2)).elim
  · rw [← he] at heq
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hp heq)

theorem sparse {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (h : ∀ f g : ℕ, f*g=M → 1 < f →
      9*(min (3^(k+1)*g) f)^2 ≤ 3^(k+1)*M) :
    a (3^k*M) ≠ 1 := by
  let t := 3^(k+1)
  let S := M.divisorsAntidiagonal.erase (1,M)
  have hM0 : 0 < M := by omega
  have ht : 2 < t := by
    have : 0 < 3^k := by positivity
    dsimp [t];rw [pow_succ];omega
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hne : S.Nonempty := by
    refine ⟨(M,1),mem_erase.mpr ⟨by simp [hM.ne'],?_⟩⟩
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,hM0.ne'⟩
  have hmem {z : ℕ × ℕ} (hz : z ∈ S) : z ∈ M.divisorsAntidiagonal := mem_of_mem_erase hz
  have hpos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < t*z.2 ∧ 0 < z.1 :=
    ⟨Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hmem hz))),
      Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hmem hz))⟩
  have hl (z : ℕ × ℕ) (hz : z ∈ S) : 9*(min (t*z.2) z.1)^2 ≤ t*M := by
    have he := (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1
    apply h z.1 z.2 he
    have hn := (mem_erase.mp hz).1
    have hp := (hpos hz).2
    by_contra! h'
    have hu : z.1 = 1 := by omega
    rw [hu,one_mul] at he
    exact hn (Prod.ext hu he)
  intro he
  have hh := paired (k := k) hM0 h3
  have h1 : (1,M) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hM0.ne'⟩
  have h2 : B (t*M) 1 = 1 := by
    have hu := G_unit (d := t*M) (by nlinarith)
    simpa [G,sub_eq_zero,show t*M ≠ 1 by nlinarith] using hu
  rw [he,← sum_erase_add _ _ h1, h2] at hh
  apply signed_sparse (P := t*M) S (fun z => min (t*z.2) z.1) (fun z => B (t*z.2) z.1)
    hne ((min_inj (by omega) ht3 h3).mono (erase_subset _ _))
    (fun z hz => lt_min (hpos hz).1 (hpos hz).2) hl
    (fun z hz => abs_B_min (hpos hz).1 (hpos hz).2 (by
      rw [← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1];ring) (hl z hz))
  exact add_right_cancel (hh.symm.trans (zero_add _).symm)

theorem high_cofactor {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (h : 9*M ≤ 3^(k+1)) :
    a (3^k*M) ≠ 1 := by
  apply sparse hM h3
  intro f g he hf
  have hg : 0 < g := by nlinarith
  have hi : min (3^(k+1)*g) f ≤ M := (min_le_right _ _).trans (he ▸ Nat.le_mul_of_pos_right _ hg)
  nlinarith [Nat.pow_le_pow_left hi 2,Nat.mul_le_mul_right M h]

theorem large_prime {k L p : ℕ} (hp : p.Prime) (hL : 0 < L) (h3 : ¬3 ∣ L*p)
    (h : 9*(3^(k+1)*L) ≤ p) : a (3^k*(L*p)) ≠ 1 := by
  have hp0 := hp.one_lt
  apply sparse (by nlinarith) h3
  intro f g he hf
  have hg : 0 < g := by nlinarith
  have ht : 0 < 3^(k+1) := by positivity
  have hi : min (3^(k+1)*g) f ≤ 3^(k+1)*L := by
    rcases hp.dvd_or_dvd (he.symm ▸ dvd_mul_left p L : p ∣ f*g) with hd|hd
    · have hh := Nat.le_of_dvd (by omega : 0 < f) hd
      apply (min_le_left _ _).trans
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left_iff hp.pos).mp (by nlinarith))
    · have hh := Nat.le_of_dvd hg hd
      exact (min_le_right _ _).trans (le_trans
        ((Nat.mul_le_mul_left_iff hp.pos).mp (by nlinarith : p*f ≤ p*L))
        (Nat.le_mul_of_pos_left _ ht))
  nlinarith [Nat.pow_le_pow_left hi 2,Nat.mul_le_mul_right (3^(k+1)*L) h]
#print axioms large_prime
