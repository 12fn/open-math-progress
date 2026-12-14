import RootCoef
namespace A270706
open Finset Real
noncomputable section

def dy (k : ℕ) : ℝ := 2^(k/10)
def envelope (q : ℕ) : ℝ := 48 / (q.minFac * dy (q.factorization q.minFac))

lemma minfac_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p^(k+1)).minFac = p := by
  have he := Nat.minFac_prime (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)).ne'
  exact (Nat.dvd_prime hp).mp (he.dvd_of_dvd_pow (Nat.minFac_dvd _)) |>.resolve_left he.ne_one

lemma envelope_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    envelope (p^(k+1)) = 48 / (p * dy (k+1)) := by
  rw [envelope,minfac_pp hp,Nat.factorization_pow_self hp]

lemma prob_decay {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 0 < k) (n : ℕ) :
    prob n p k ≤ 16/((p:ℝ)*dy k) := by
  have hp0 := hp.pos
  have hp' : (0:ℝ)<p := by positivity
  by_cases he : k/10 = 0
  · apply (prob_mono hp.pos n hk).trans
    simp only [prob,pow_one,dy,he,pow_zero,mul_one]
    apply div_le_div_of_nonneg_right _ hp'.le
    have hb : (rootsAt n p).card ≤ 16 := by
      by_cases hl : 5 ≤ p
      · exact (roots_bound hp hl).trans (by decide)
      exact (card_filter_le ..).trans (by rw [card_range];omega)
    exact_mod_cast hb
  let q := p^k
  let L := p^(k/10)
  have hc : (4*1).Coprime q := by
    have hh : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr ho
    simpa [q] using ((hh.symm.pow_left 2).pow_right k)
  have hL : 0 < L := pow_pos hp0 _
  have hl : L^10 ≤ q := by
    unfold q L
    rw [←pow_mul]
    exact Nat.pow_le_pow_right hp0 (Nat.div_mul_le_self k 10)
  have hh := fibre_bound (X := q) (A := 1) hc hL hl (8*n+1)
  have hs : rootsAt n q ⊆ (range q).filter
      (fun x => G (1+1*x) ≡ 8*n+1 [MOD q]) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨h1,?_⟩
    rw [Nat.modEq_iff_dvd]
    simpa [shift,G,add_comm 1] using h2
  have hq := pow_pos hp0 k
  have hle : L ≤ q := (Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) L).trans hl
  have hbound : (rootsAt n q).card*L ≤ 8*q := by
    have hi := Nat.mul_le_mul_right L ((card_le_card hs).trans hh)
    nlinarith [Nat.div_mul_le_self q L]
  have hlo : p*2^(k/10) ≤ 2*L := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero he
    unfold L
    rw [hi,pow_succ,pow_succ]
    have ht := Nat.pow_le_pow_left hp.two_le i
    nlinarith
  have htot : (rootsAt n q).card*(p*2^(k/10)) ≤ 16*q := by
    nlinarith [Nat.mul_le_mul_left (rootsAt n q).card hlo]
  unfold prob dy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold q at htot
  exact_mod_cast htot


lemma mean_decay {q : ℕ} (hq : PP q) (n : ℕ) : |coeffMean n q| ≤ envelope q := by
  obtain ⟨p,k,hp,rfl⟩ := hq
  have hp0 := hp.pos
  rw [mean_step hp,envelope_pp hp,abs_mul,abs_pow]
  have hh : |(chi p:ℝ)| ≤ 1 := by unfold chi; split_ifs <;> norm_num
  by_cases ho : p = 2
  · subst p
    have h0 : (chi 2:ℝ) = 0 := by norm_num [chi]
    rw [h0,abs_zero,zero_pow (Nat.succ_ne_zero _),zero_mul]
    unfold dy; positivity
  have h := prob_decay hp ho (Nat.succ_pos k) n
  have h2 : prob n p k / p ≤ 32/((p:ℝ)*dy (k+1)) := by
    by_cases hk : k = 0
    · rw [hk,prob_zero,show dy (0+1) = 1 by norm_num [dy]]
      rw [mul_one]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h3 : dy (k+1) ≤ 2*dy k := by
      rw [dy,dy,mul_comm,←pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (1:ℝ) ≤ p := by exact_mod_cast hp0
    have hd : 0 < dy k := by unfold dy;positivity
    have hd' : 0 < dy (k+1) := by unfold dy;positivity
    have h5 := prob_decay hp ho (Nat.pos_of_ne_zero hk) n
    apply le_trans (div_le_self (prob_nonneg n p k) h4)
    apply h5.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) hh)) ?_
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (prob_nonneg ..),abs_of_nonneg (div_nonneg (prob_nonneg ..) (by positivity))]
  convert add_le_add h h2 using 1
  ring

lemma mean_law (M n : ℕ) : Law M envelope (coeffMean n) :=
  ⟨coeffMean_mult n,fun _ hq => mean_decay (mem_heights.mp hq).2 n,
    fun _ hq => mean_local (mem_heights.mp hq).2 n⟩

def account (k : ℕ) : ℝ :=
  (((k/10:ℕ)+1:ℝ)*(200-10*(k%10:ℕ)) + 200)/dy k

lemma account_step (k : ℕ) : (k:ℝ)/dy k ≤ account k-account (k+1) := by
  have hk : (k:ℝ) = 10*(k/10:ℕ) + (k%10:ℕ) := by exact_mod_cast (Nat.div_add_mod k 10).symm
  have hr : ((k%10:ℕ):ℝ) < 10 := by exact_mod_cast Nat.mod_lt k (by decide : 0 < 10)
  unfold account dy
  by_cases he : k%10 = 9
  · rw [show (k+1)/10 = k/10+1 by omega,show (k+1)%10 = 0 by omega,pow_succ]
    push_cast
    field_simp
    rw [he] at hk ⊢
    push_cast at hk ⊢
    linarith
  · rw [show (k+1)/10 = k/10 by omega,show (k+1)%10 = k%10 + 1 by omega]
    push_cast
    field_simp
    linarith

lemma dy_sum (K : ℕ) : ∑ k ∈ range K, (k:ℝ)/dy k ≤ 400 := by
  apply (sum_le_sum fun k (_ : k ∈ range K) => account_step k).trans
  rw [sum_range_sub']
  have he : account 0 = 400 := by norm_num [account,dy]
  have ht : 0 ≤ account K := by
    have hr : ((K%10:ℕ):ℝ) < 10 := by exact_mod_cast Nat.mod_lt K (by decide : 0 < 10)
    unfold account dy
    have h0 : 0 ≤ 200-10*((K%10:ℕ):ℝ) := by linarith
    positivity
  linarith


end
end A270706
#print axioms A270706.mean_law
