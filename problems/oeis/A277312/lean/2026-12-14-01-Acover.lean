import Aratio
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

def row (X V m g : ℕ) : Finset ℕ :=
  let b := g*m - carmichael m
  ((range (X/(m*g)+1)).filter fun t =>
    (modulus (2*g*b*carmichael m) V).Coprime (linearPair g b 1 m t)).image fun t => b*t+m

def divs (X m : ℕ) := (carmichael m).divisors.filter fun g => m*g ≤ X

def anyCover (X V : ℕ) (A : Finset ℕ) := A.biUnion fun m =>
  (divs X m).biUnion (row X V m)

def cover (X V R : ℕ) := anyCover X V (cofactors X V R)

lemma coprime_big {p E V : ℕ} (hp : p.Prime) (h : V < p) : (modulus E V).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,(modulus_sqfree E V).ne_zero⟩
  rw [good_factors] at hm
  exact h.not_ge (good_mem hm).2.1

lemma row_data {p k X V : ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q)
    : ∃ m ∈ Icc 3 (X / V^1000), Squarefree m ∧
      ∃ q, q.Prime ∧ k=m*q ∧ q = k.primeFactors.sup id ∧ ∃ g ∈ divs X m, g = Nat.gcd (carmichael m) (q-1) ∧ V < q ∧
        ∃ t ∈ range (X/(m*g)+1), g*t+1=q ∧ (g*m-carmichael m)*t+m=p := by
  obtain ⟨q₀,h₀,hv₀⟩ := hqex
  obtain ⟨q,hqk,heq⟩ := Finset.exists_mem_eq_sup k.primeFactors ⟨q₀,h₀⟩ id
  have hqV : V^1000 < q := hv₀.trans_le ((le_sup (f:=id) h₀).trans_eq heq)
  have hq := Nat.prime_of_mem_primeFactors hqk
  have hvq : V < q := lt_of_le_of_lt (Nat.le_self_pow (by decide) V) hqV
  obtain ⟨m,hm⟩ := Nat.dvd_of_mem_primeFactors hqk
  rw [mul_comm] at hm
  subst k
  have hoo := lam_even (show 2 < m*q by omega)
  have hop := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have ho := Nat.odd_mul.mp (show Odd (m*q) from Nat.odd_iff.mpr (by omega))
  have hm : 2 < m := by
    have hne : m ≠ 1 := by rintro rfl; simp [hq] at hn
    have := Nat.odd_iff.mp ho.1
    omega
  let L := carmichael m
  let g := Nat.gcd L (q-1)
  have hL : 0 < L := lam_pos (by omega)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hL
  obtain ⟨t,ht⟩ : g ∣ q-1 := Nat.gcd_dvd_right ..
  have ht' : g*t+1 = q := by omega
  have hmg : m*g ≤ X := (Nat.mul_le_mul_left m
    ((Nat.le_of_dvd (by omega) (show g ∣ q-1 from Nat.gcd_dvd_right ..)).trans
      (Nat.sub_le ..))).trans hX
  have hgd : g ∈ divs X m := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., hL.ne'⟩,hmg⟩
  have hl : carmichael (m*q) = L*t := by
    rw [carmichael_mul (Nat.coprime_of_squarefree_mul hs),lam_prime hq (by omega)]
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * Nat.lcm (carmichael m) (q-1) = L * (q-1) := Nat.gcd_mul_lcm ..
      _ = g * (L*t) := by rw [ht]; ring
  let b := g*m - L
  have hb : b + L = g*m := Nat.sub_add_cancel
    (le_trans (lam_lt (show 1 < m by omega)).le (Nat.le_mul_of_pos_left _ hg))
  have hpt : b*t+m = p := by
    have hh : m*q = b*t+m + L*t := by
      rw [← ht']
      rw [mul_add,mul_one, ← mul_assoc, mul_comm m g, ← hb]; ring
    rw [hl,hh, Nat.add_sub_cancel] at he
    exact he
  refine ⟨m,mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le (by positivity : 0 < V^1000)).mpr
    ((Nat.mul_le_mul_left m hqV.le).trans hX)⟩,hs.of_mul_left,q,hq,rfl,heq.symm,g,hgd,rfl,
    hvq,t,?_,ht',hpt⟩
  · rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity)]
    rw [mul_comm, mul_assoc, show g*t = q-1 by omega]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans hX

lemma row_mem_prime {p k X V : ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q)
    : ∃ m ∈ Icc 3 (X / V^1000), Squarefree m ∧
      ∃ q, q.Prime ∧ k=m*q ∧ ∃ g ∈ divs X m, g = Nat.gcd (carmichael m) (q-1) ∧ p ∈ row X V m g := by
  obtain ⟨m,hm,hms,q,hq,hk,_,g,hg,hgd,hvq,t,ht,ht',hpt⟩ :=
    row_data hV hp hpV hpk hX hs he hn hqex
  let b := g*m - carmichael m
  refine ⟨m,hm,hms,q,hq,hk,g,hg,hgd,mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,?_⟩,hpt⟩⟩
  · change (modulus _ _).Coprime ((g*t+1)*((g*m-carmichael m)*t+m))
    rw [ht',hpt]
    exact (coprime_big hq hvq).mul_right (coprime_big hp hpV)

lemma anyCover_mem_prime {p k X V : ℕ} {A : Finset ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q)
    (ha : ∀ m : ℕ, 2 < m → Squarefree m → m ∣ k → m * V ^ 1000 ≤ X → ∀ q, q.Prime → k = m*q → m ∈ A) :
    p ∈ anyCover X V A := by
  obtain ⟨m,hm,hms,q,hq,heq,g,hg,_,hrow⟩ := row_mem_prime hV hp hpV hpk hX hs he hn hqex
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have hd : m ∣ k := heq.symm ▸ dvd_mul_right ..
  exact mem_biUnion.mpr ⟨m,ha m hl hms hd ((Nat.le_div_iff_mul_le
    (by positivity : 0 < V^1000)).mp hu) q hq heq,mem_biUnion.mpr ⟨g,hg,hrow⟩⟩

lemma anyCover_mem {p k X V : ℕ} {A : Finset ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k)
    (he : k - carmichael k = p) (hn : ¬ k.Prime)
    (hqex : ∃ q ∈ k.primeFactors, V^1000 < q)
    (ha : ∀ m : ℕ, 2 < m → Squarefree m → m ∣ k → m * V ^ 1000 ≤ X → m ∈ A) :
    p ∈ anyCover X V A := by
  exact anyCover_mem_prime hV hp hpV hpk hX hs he hn hqex
    (fun m hm hs hd h _ _ _ => ha m hm hs hd h)

lemma cover_mem {p k X V R : ℕ} (hV : 2 ≤ V) (hp : p.Prime) (hpV : V < p)
    (hpk : p < k) (hX : k ≤ X) (hs : Squarefree k) (hR : k.primeFactors.card ≤ R)
    (he : k - carmichael k = p) (hk : (V^1000)^R < k) (hn : ¬ k.Prime) :
    p ∈ cover X V R := by
  have hV' : 0 < V := by omega
  obtain ⟨q,hqk,hqV⟩ : ∃ q ∈ k.primeFactors, V^1000 < q := by
    by_contra! h
    have hb := prod_le_pow_card k.primeFactors id (V^1000) h
    simp only [id_eq, Nat.prod_primeFactors_of_squarefree hs] at hb
    exact hk.not_ge (hb.trans (Nat.pow_le_pow_right (by positivity) hR))
  apply anyCover_mem hV hp hpV hpk hX hs he hn ⟨q,hqk,hqV⟩
  intro m hm hms hd hmul
  exact mem_cofactors hm hms ((card_le_card (Nat.primeFactors_mono hd hs.ne_zero)).trans hR) hV' hmul

lemma row_count {X V m g : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m)
    (hd : g ∈ divs X m) :
    ((row X V m g).card:ℝ) ≤
      (4 * X * W X ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹ * (g:ℝ)⁻¹ + (V:ℝ)^640 := by
  obtain ⟨hgd,hmg⟩ := mem_filter.mp hd
  have hg := Nat.pos_of_mem_divisors hgd
  have hL := lam_pos (show 0 < m by omega)
  have hl := lam_lt (show 1 < m by omega)
  let b := g*m - carmichael m
  have hgm : g*m = b + carmichael m := (Nat.sub_add_cancel
    (hl.le.trans (Nat.le_mul_of_pos_left m hg))).symm
  have hb : 0 < b := by have := Nat.le_mul_of_pos_left m hg; omega
  have hE : 2*g*b*carmichael m ≤ X^5 := by
    have hg' := (Nat.le_mul_of_pos_left g (show 0 < m by omega)).trans hmg
    have hm' := (Nat.le_mul_of_pos_right m hg).trans hmg
    have hb' : b ≤ X := (Nat.sub_le _ _).trans ((mul_comm g m).le.trans hmg)
    calc
      _ ≤ X*X*X*X := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hX hg') hb') (hl.le.trans hm')
      _ = X^4 := by ring
      _ ≤ X^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hr := ratio_bound (show 1 ≤ X by omega)
    (show 0 < 2*g*b*carmichael m by positivity) hE
  have hN : ((X/(m*g)+1:ℕ):ℝ) * (m*g:ℝ) ≤ 2 * (X:ℝ) := by
    have ht : (X/(m*g)+1)*(m*g) ≤ 2*X := by
      rw [add_mul, one_mul]; have := Nat.div_mul_le_self X (m*g); omega
    exact_mod_cast ht
  unfold row
  refine le_trans (Nat.cast_le.mpr card_image_le)
    ((sieve_bound hV hg hb hL hgm).trans (add_le_add_left ?_ _))
  have h0 := ratio_pos (2*g*b*carmichael m)
  have hv0 := Real.log_pos (by exact_mod_cast hV : (1:ℝ) < V)
  have hm0 : 0 < m := by omega
  calc
    _ ≤ 2 * ((X/(m*g)+1:ℕ):ℝ) * W X ^ 2 / (Real.log V)^2 := by gcongr
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_right hN (sq_nonneg (W X))
      field_simp
      nlinarith only [ht]

lemma divs_count {X m : ℕ} (hX : 2 ≤ X) (hm : 2 < m) (h : m ≤ X) :
    ∑ g ∈ divs X m, (g:ℝ)⁻¹ ≤ W X := by
  have hl := lam_pos (show 0 < m by omega)
  refine le_trans ?_ ((divsum hl).trans (ratio_bound (by omega) hl ?_))
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  · exact (lam_lt (show 1 < m by omega)).le.trans (h.trans (Nat.le_self_pow (by decide) X))

def rowUnion (F : ℕ → ℕ → ℕ → ℕ → Finset ℕ) (X V : ℕ) (A : Finset ℕ) :=
  A.biUnion fun m => (divs X m).biUnion (F X V m)

lemma fibers_count_for {F : ℕ → ℕ → ℕ → ℕ → Finset ℕ}
    (hF : ∀ {X V m g : ℕ}, 2 < m → g ∈ divs X m → (F X V m g).card ≤ (row X V m g).card)
    {X V m : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m) (h : m ≤ X)
    (hτ : (divs X m).card ≤ V^350) :
    (((divs X m).biUnion (F X V m)).card : ℝ) ≤
    (4 * X * W X ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ hd => (Nat.cast_le.mpr (hF hm hd)).trans (row_count hX hV hm hd))).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · refine (mul_le_mul_of_nonneg_left (divs_count hX hm h) (by positivity :
      0 ≤ (4 * (X:ℝ) * W X ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹)).trans ?_
    exact le_of_eq (by ring)
  · have hc : ((divs X m).card:ℝ) ≤ (V:ℝ)^350 := by exact_mod_cast hτ
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (V:ℝ)^640)).trans
      (le_of_eq (by rw [← pow_add]))

lemma fibers_count {X V m : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m) (h : m ≤ X)
    (hτ : (divs X m).card ≤ V^350) :
    (((divs X m).biUnion (row X V m)).card : ℝ) ≤
    (4 * X * W X ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
  exact fibers_count_for (F:=row) (fun _ _ => le_rfl) hX hV hm h hτ

lemma rowUnion_count {F : ℕ → ℕ → ℕ → ℕ → Finset ℕ}
    (hF : ∀ {X V m g : ℕ}, 2 < m → g ∈ divs X m → (F X V m g).card ≤ (row X V m g).card)
    {X V : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V)
    (hτ : ∀ m ≤ X, (divs X m).card ≤ V^350) {A : Finset ℕ} (ha : A ⊆ Icc 3 (X / V^1000)) :
    ((rowUnion F X V A).card : ℝ) ≤
    4 * X * W X ^ 3 * (∑ m ∈ A, (m:ℝ)⁻¹) / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  have hV0 : 0 < V := by omega
  unfold rowUnion
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  have hstep (m : ℕ) (hm : m ∈ A) :
      (((divs X m).biUnion (F X V m)).card : ℝ) ≤
        (4 * X * W X ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ha hm)
    have h := hu.trans (Nat.div_le_self ..)
    exact fibers_count_for hF hX hV hl h (hτ m h)
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · exact le_of_eq (by ring)
  · have hc : (A).card ≤ X / V^1000 :=
      (card_le_card ha).trans (by rw [Nat.card_Icc]; generalize X / V^1000 = u; omega)
    have hh : ((A).card:ℝ) * (V:ℝ)^1000 ≤ X := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hc
    rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
    exact hh


lemma anyCover_count {X V : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V)
    (hτ : ∀ m ≤ X, (divs X m).card ≤ V^350) {A : Finset ℕ} (ha : A ⊆ Icc 3 (X / V^1000)) :
    ((anyCover X V A).card : ℝ) ≤
    4 * X * W X ^ 3 * (∑ m ∈ A, (m:ℝ)⁻¹) / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  exact rowUnion_count (F:=row) (fun _ _ => le_rfl) hX hV hτ ha

lemma cover_count {X V R : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V)
    (hτ : ∀ m ≤ X, (divs X m).card ≤ V^350) :
    ((cover X V R).card : ℝ) ≤
    4 * X * W X ^ 3 * coMass X V R / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  exact anyCover_count hX hV hτ (filter_subset _ _)
