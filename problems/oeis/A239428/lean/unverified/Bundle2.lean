import Tent

namespace A239428.Triple
open A239428.Sift
open Nat hiding log
open Finset
open Real (log)

noncomputable def unitFactor (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹
noncomputable def base (K : ℕ) := ∏ p ∈ K.primesLE, unitFactor p

theorem unit_pos {p : ℕ} (hp : p.Prime) : 0 < unitFactor p :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

theorem base_pos (K : ℕ) : 0 < base K := prod_pos fun _ h => unit_pos (mem_primesLE.mp h).2

theorem base_sq (K : ℕ) : base K ^ 2 = factor K := by
  rw [base,← prod_pow]; rfl

theorem base_lower {K : ℕ} (hk : 8 ≤ K) :
    base 8 ≤ 4 * (1+10*log K) * base K := by
  have hh := factor_lower hk
  rw [← base_sq,← base_sq] at hh
  have h₁ := base_pos K
  have h₂ := Real.log_natCast_nonneg K
  have h₃ : 0 ≤ 4 * (1+10*log K) * base K := by positivity
  nlinarith only [hh,h₃]

noncomputable def v3 (p : ℕ) : ℝ := 3/((p:ℝ)-3)

theorem v3_bounds {p : ℕ} (hp : 9 ≤ p) :
    0 < v3 p ∧ v3 p ≤ 1 := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  unfold v3
  exact ⟨div_pos (by norm_num) (by linarith),
    (div_le_one (by linarith : (0:ℝ) < p-3)).mpr (by linarith)⟩

theorem euler3 {p : ℕ} (hp : 9 ≤ p) : 1 ≤ (1+v3 p) * unitFactor p ^ 3 := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (0:ℝ) < p-3 := by linarith
  unfold v3 unitFactor
  field_simp
  nlinarith

theorem removed_from_weight {D : Finset ℕ} (hp : ∀ p ∈ D, p.Prime)
    (hr : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2) :
    1/2 ≤ ∏ p ∈ D, unitFactor p := by
  have he := euler_drop hp
  have hu : (∏ p ∈ D, euler p^2) ≤ ∏ p ∈ D, unitFactor p := by
    apply prod_le_prod (fun _ _ => sq_nonneg _)
    intro p h
    have hl := (unit_pos (hp p h)).le
    have hh : unitFactor p ≤ 1 := sub_le_self _ (by positivity)
    change (unitFactor p ^ 2)^2 ≤ _
    exact (pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ hl hh) (by decide : 2 ≠ 0)).trans
      (pow_le_of_le_one hl hh (by decide : 2 ≠ 0))
  exact le_trans (by linarith only [hr] : (1:ℝ)/2 ≤ 1-∑ p ∈ D, 4/(p:ℝ)) (he.trans hu)

theorem removed {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K)
    (hc : 8*(primes K Y \ P).card ≤ K) :
    1/2 ≤ ∏ p ∈ primes K Y \ P, unitFactor p := by
  let D := primes K Y \ P
  have hb : (8:ℝ) * D.card ≤ K := by exact_mod_cast hc
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hr : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2 := by
    calc
      _ ≤ ∑ _ ∈ D, 4/(K:ℝ) := by
        apply sum_le_sum
        intro p hp
        exact div_le_div_of_nonneg_left (by norm_num) hK
          (by exact_mod_cast (prime_info.mp (mem_sdiff.mp hp).1).2.1.le)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hK]
        linarith
  have hp : ∀ p ∈ D, p.Prime := fun _ h => (prime_info.mp (mem_sdiff.mp h).1).1
  exact removed_from_weight hp hr
end A239428.Triple

namespace A239428.Triple
open A239428.Sift
open Nat hiding log
open Finset
open Real (log)

theorem base_log (Y : ℕ) (hy : 1 ≤ Y) :
    base Y * log Y ≤ 1 := by
  have he := product_bound Y hy
  rw [show (∏ p ∈ Y.primesLE, euler p) = base Y^2 from (base_sq Y).symm] at he
  have hd : (base Y * log Y)^2 ≤ 1 := by rw [mul_pow,mul_comm]; exact he
  nlinarith only [hd]

theorem euler_retained {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hc : 8*(primes K Y \ P).card ≤ K) :
    (base K * log Y)^3 ≤ 8 * ∏ p ∈ P, (1+v3 p) := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v3 p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v3_bounds (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v3 p)) * (∏ p ∈ P, unitFactor p)^3 := by
    rw [← prod_pow,← prod_mul_distrib]
    exact one_le_prod fun p h => euler3 (hp p h)
  have h₂ := removed hk hc
  have h₃ := base_log Y (by omega)
  have ht : base Y = (∏ p ∈ primes K Y \ P, unitFactor p) *
      (∏ p ∈ P, unitFactor p) * base K := by
    rw [prod_sdiff hs]
    exact (prod_sdiff (primesLE_mono hy) (f := unitFactor)).symm
  have hu := base_pos K
  have hv : 0 ≤ ∏ p ∈ P, unitFactor p :=
    prod_nonneg fun _ h => (unit_pos (prime_info.mp (hs h)).1).le
  have hl := Real.log_natCast_nonneg Y
  have he : (base K * log Y) * (∏ p ∈ P, unitFactor p) ≤ 2 := by
    rw [ht] at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (∏ p ∈ P, unitFactor p) * base K * log Y by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) he 3
  rw [mul_pow (base K * _)] at hh
  linarith only [mul_le_mul_of_nonneg_left hh h₀,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (base K * log Y)^3 by positivity)]

theorem retained3 {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K) :
    (base K * log Y)^3 ≤ 16 * total v3 P (Y^2) := by
  let F := ∏ p ∈ P, (1+v3 p)
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (v3_bounds (hp p h)).1.le
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 20 * log Y * F ≤
      (∑ D ∈ P.powerset, mass v3 D * log (modulus D)) +
        20 * log Y * total v3 P (Y^2) := by
    have hh : F = ∑ D ∈ P.powerset, mass v3 D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass v3 D := prod_nonneg fun p h =>
      (v3_bounds (hp p (mem_powerset.mp hd h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑((Y^2)^10 : ℕ):ℝ) by positivity)
        (show (↑((Y^2)^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum v3 P (fun p h => ⟨(v3_bounds (hp p h)).1,by have := hp p h;omega⟩)] at hv
  have hc : (∑ p ∈ P, (v3 p / (1+v3 p)) * log p) ≤ 10*log Y := by
    calc
      _ = ∑ p ∈ P, 3*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : (9:ℝ) ≤ p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-3 := by linarith
        unfold v3
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hs.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith
  refine (euler_retained hk hy hs hb).trans ?_
  apply le_of_mul_le_mul_left _ hl
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem sieve3 {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K)
    (hx : Y^80 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 3 ≤ p) :
    A.card * ((base K * log Y)^3) ≤ 32*X := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have ht : Tests v3 P (test v3 A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hs h)).1) (fun _ h => v3_bounds (hp _ h))
    intro p h
    apply cost_aux (v3_bounds (hp p h)).1 (by have := ha p h;omega)
    have hl : (9:ℝ) ≤ p := by exact_mod_cast hp p h
    have hu : ((support A p).card:ℝ)+3 ≤ p := by exact_mod_cast ha p h
    rw [v3, div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-3)]
    nlinarith
  have hd := sieve_bound ht (Y := Y^2) (Nat.one_le_pow 2 Y (by omega))
    (by rwa [← pow_mul]) hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  linarith only [hd,mul_le_mul_of_nonneg_left (retained3 hk hy hs hb)
    (Nat.cast_nonneg (α := ℝ) A.card)]

theorem sieve_three {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K)
    (hx : Y^80 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 3 ≤ p) :
    A.card * (base 8 * log Y)^3 ≤ 2048 * X * (1+10*log K)^3 := by
  have ht := sieve3 hk hy hs hb hx hA ha
  have hl := Real.log_natCast_nonneg K
  have h := pow_le_pow_left₀ (mul_nonneg (base_pos 8).le (Real.log_natCast_nonneg Y))
    (mul_le_mul_of_nonneg_right (base_lower hk) (Real.log_natCast_nonneg Y)) 3
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) A.card),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (1+10*log K)^3 by positivity)]
end A239428.Triple

namespace A239428.Triple
open A239428.Sift A239428.Residues
open Nat hiding log
open Finset
open Real (log)

theorem support_three {A : Finset ℕ} {p a b c : ℕ}
    (ha : a < p) (hb : b < p) (hc : c < p) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x ∈ A, x%p ≠ a ∧ x%p ≠ b ∧ x%p ≠ c) :
    (support A p).card + 3 ≤ p := by
  have he : a ∉ support A p ∧ b ∉ support A p ∧ c ∉ support A p := by
    simp only [support,mem_image,not_exists,not_and]
    exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2.1,fun x hx => (h x hx).2.2⟩
  have hh : insert a (insert b (insert c (support A p))) ⊆ range p := by
    intro i hi
    simp only [mem_insert,support,mem_image] at hi
    rcases hi with rfl|rfl|rfl|⟨x,_,rfl⟩
    · exact mem_range.mpr ha
    · exact mem_range.mpr hb
    · exact mem_range.mpr hc
    · exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have ht := card_le_card hh
  rw [card_insert_of_notMem (by simp [hab,hac,he.1]),
    card_insert_of_notMem (by simp [hbc,he.2.1]),card_insert_of_notMem he.2.2,card_range] at ht
  exact ht

def moduli (K Y t j : ℕ) := pairPrimes K Y t ∩ pairPrimes K Y (t+j)

theorem moduli_sub (K Y t j : ℕ) : moduli K Y t j ⊆ primes K Y :=
  inter_subset_left.trans (filter_subset ..)

theorem few_removed {K Y t j : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t) :
    (primes K Y \ moduli K Y t j).card ≤
      Nat.log 2 (discriminant t) + Nat.log 2 (discriminant (t+j)) := by
  have h : primes K Y \ moduli K Y t j ⊆
      (discriminant t).primeFactors ∪ (discriminant (t+j)).primeFactors := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    by_cases hv : p ∈ pairPrimes K Y t
    · exact mem_union_right _ (omitted_subset hk (by omega : 2 ≤ t+j)
        (mem_sdiff.mpr ⟨hp,fun h => hn (mem_inter.mpr ⟨hv,h⟩)⟩))
    · exact mem_union_left _ (omitted_subset hk ht (mem_sdiff.mpr ⟨hp,hv⟩))
  exact (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add (primes_card_log (discr_pos ht))
      (primes_card_log (discr_pos (by omega : 2 ≤ t+j)))))

def candidates (Y t j : ℕ) (a b c : Bool) :=
  (Sift.pairs Y t a c).filter (gateAt j b)

theorem roots {K Y t j p : ℕ} (hk : 8 ≤ K) (hj : 0 < j)
    (hK : 2*j+1 ≤ K) (hp : p ∈ moduli K Y t j) (a b c : Bool) :
    (support (candidates Y t j a b c) p).card + 3 ≤ p := by
  obtain ⟨hpp,hl,hu⟩ := prime_info.mp (moduli_sub _ _ _ _ hp)
  obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
  have ht := (mem_filter.mp hp₁).2
  have ht' := (mem_filter.mp hp₂).2
  have h₀ := Nat.mod_lt t hpp.pos
  have h₁ := rootAt_lt (by omega : 2 < p) a
  have h₂ := rootAt_lt (by omega : 2 < p) b
  have h₃ := rootAt_lt (by omega : 2 < p) c
  let v := back p (rootAt p b) j
  let w := back p (t%p) (rootAt p c)
  have hv : v < p := Nat.mod_lt _ hpp.pos
  have hw : w < p := Nat.mod_lt _ hpp.pos
  have hv' : j+v ≡ rootAt p b [MOD p] :=
    (back_add h₂ (by omega : j < p)).trans (Nat.mod_eq_of_lt h₂).symm
  have hw' : rootAt p c + w ≡ t [MOD p] := back_add h₀ h₃
  apply support_three h₁ hv hw
  · intro he
    rw [← he] at hv'
    have h : j + rootAt p a < p := by unfold rootAt;split <;> omega
    have hx := hv'.eq_of_lt_of_lt h h₂
    unfold rootAt at hx
    split_ifs at hx <;> omega
  · intro he
    apply ht a c
    rw [he,add_comm]
    exact hw'.symm
  · intro he
    apply ht' b c
    have h := hw'.symm.add (Nat.ModEq.refl j)
    rw [← he,show rootAt p c + v + j = j + v + rootAt p c by omega] at h
    exact h.trans (hv'.add (Nat.ModEq.refl _))
  intro x hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx,hxl,hyl,ha,hc⟩ := mem_filter.mp hx
  have he := mem_range.mp hx
  refine ⟨rootAt_avoid hpp (by omega) (by omega) ha,?_,?_⟩
  · intro h
    apply rootAt_avoid (b := b) hpp (by omega) (by omega : p < x+j)
      (show gateAt 0 b (x+j) from hb)
    rw [add_comm,Nat.add_mod, Nat.mod_eq_of_lt (by omega : j < p),h]
    exact back_add h₂ (by omega)
  · intro h
    have hh : rootAt p c + x%p ≡ t-x + x%p [MOD p] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_mod (t-x),Nat.sub_add_cancel (by omega),h]
      exact hw'
    have hg := Nat.ModEq.add_right_cancel' _ hh
    exact rootAt_avoid hpp (by omega) (by omega) hc
      ((show (t-x)%p = rootAt p c % p from hg.symm).trans (Nat.mod_eq_of_lt h₃))
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

theorem disc_mono {u v : ℕ} (huv : u ≤ v) : discriminant u ≤ discriminant v := by
  unfold discriminant
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

structure Settings (K Y X h : ℕ) : Prop where
  hk : 8 ≤ K
  hy : K ≤ Y
  hx : Y^80 ≤ X
  hl : 16 * Nat.log 2 (discriminant (2*X)) ≤ K
  hh : 4*h+1 ≤ K

noncomputable def error (K Y X : ℕ) : ℝ :=
  2048 * X * (1+10*log K)^3 / (base 8 * log Y)^3

theorem error_nonneg (K Y X : ℕ) : 0 ≤ error K Y X := by
  have := Real.log_natCast_nonneg K
  have := Real.log_natCast_nonneg Y
  have := base_pos 8
  unfold error
  positivity

theorem candidate_bound {K Y X h t j : ℕ} (s : Settings K Y X h)
    (ht : 2 ≤ t) (ht' : t < X) (hj : 1 ≤ j) (hj' : j ≤ 2*h)
    (hz : t+j ≤ 2*X) (a b c : Bool) :
    ((candidates Y t j a b c).card:ℝ) ≤ error K Y X := by
  have hb : 8*(primes K Y \ moduli K Y t j).card ≤ K := by
    have h₀ := few_removed (Y := Y) (j := j) s.hk ht
    have h₁ := Nat.log_mono_right (b := 2) (disc_mono hz)
    have h₂ := Nat.log_mono_right (b := 2) (disc_mono (by omega : t ≤ 2*X))
    have := s.hl
    omega
  have hA : candidates Y t j a b c ⊆ range X :=
    (filter_subset ..).trans ((filter_subset ..).trans (range_mono ht'))
  have hl := Real.log_pos (by exact_mod_cast (show 1 < Y from
      lt_of_lt_of_le (by have := s.hk;omega) s.hy) : (1:ℝ) < Y)
  have := base_pos 8
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (base 8 * log Y)^3)).mpr
  exact sieve_three s.hk s.hy (moduli_sub K Y t j) hb s.hx hA
    (fun _ h => roots s.hk hj (by have := s.hh;omega) h a b c)

abbrev Index := ℕ × ℕ × ℕ × Bool × Bool × Bool
def indices (d : ℕ) : Finset Index :=
  range d ×ˢ range d ×ˢ range d ×ˢ (univ : Finset (Bool × Bool × Bool))
def piece (Y m : ℕ) (i : Index) :=
  let (a,b,c,p,q,r) := i
  (candidates Y (m-a+(c+1)) (a+(b+1)) p q r).image (·+a)
def exceptions (Y m d : ℕ) := (indices d).biUnion (piece Y m)

theorem index_card (d : ℕ) : (indices d).card = 8*d^3 := by
  simp [indices]
  ring

theorem count_exceptions {K Y X h m d : ℕ} (s : Settings K Y X h)
    (hd : d ≤ h) (hm : d ≤ m) (hx : m+d < X) :
    ((exceptions Y m d).card:ℝ) ≤ 8*(d:ℝ)^3 * error K Y X := by
  have hh : ∀ i ∈ indices d, ((piece Y m i).card:ℝ) ≤ error K Y X := by
    rintro ⟨a,b,c,p,q,r⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := candidate_bound (t := m-a+(c+1)) (j := a+(b+1))
      s (by omega) (by omega) (by omega) (by omega) (by omega) p q r
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  calc
    _ ≤ ((∑ i ∈ indices d, (piece Y m i).card : ℕ):ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices d) _ _ hh
      rw [nsmul_eq_mul,index_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
      exact ht
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

theorem transition {b t : ℕ} (h : b ≤ t)
    (h' : ¬ ((intervalCount b).Prime ↔ (intervalCount t).Prime)) :
    ∃ u, b < u ∧ u ≤ t ∧ ∃ a : Bool, gateAt 0 a u := by
  induction t, h using Nat.le_induction with
  | base => exact False.elim (h' Iff.rfl)
  | succ t ht ih =>
    by_cases he : (intervalCount t).Prime ↔ (intervalCount (t+1)).Prime
    · obtain ⟨u,hb,hu,hg⟩ := ih (fun h => h' (h.trans he))
      exact ⟨u,hb,by omega,hg⟩
    have hh : event (t+1) := by
      rw [reversal]
      simp only [rise,fall,Nat.add_sub_cancel]
      tauto
    rcases event_choice hh with hh | hh
    · exact ⟨_,by omega,le_rfl,false,hh⟩
    · exact ⟨_,by omega,le_rfl,true,hh⟩

theorem exception_of_mixed {m d x Y : ℕ} (hx : x ∈ opposite m d)
    (hl : Y+d < x) (hu : Y < m-x) (he : m-x ∉ ordered (m+d)) :
    x ∈ exceptions Y m d := by
  obtain ⟨_,⟨ha,hb⟩,hc,hd⟩ := mem_filter.mp hx
  rw [show m+d-x-d = m-x by omega] at hc
  have h₀ : ¬ (intervalCount (x+d)).Prime := by
    intro hp
    apply he
    exact mem_ordered.mpr ⟨hc,by rwa [show m+d-(m-x)=x+d by omega]⟩
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := transition (by omega : x-d ≤ x) (by tauto)
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := transition (by omega : x ≤ x+d) (by tauto)
  obtain ⟨w,hw₁,hw₂,r,hr⟩ := transition (by omega : m-x ≤ m+d-x) (by tauto)
  let a := x-u
  let b := v-x-1
  let c := w-(m-x)-1
  have h₁ : a < d := by unfold a;omega
  have h₂ : b < d := by unfold b;omega
  have h₃ : c < d := by unfold c;omega
  have ht : m-a+(c+1)-u = w := by unfold a c;omega
  have hj : u+(a+(b+1))=v := by unfold a b;omega
  have ht' : gateAt (a+(b+1)) q u := by
    change gateAt 0 q (u+(a+(b+1)))
    rwa [hj]
  refine mem_biUnion.mpr ⟨(a,b,c,p,q,r),by simp [indices,h₁,h₂,h₃],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,ht'⟩
  · omega
  · omega
  · omega
  · rwa [ht]

theorem mixed_card (Y m d : ℕ) :
    (opposite m d).card ≤ (ordered (m+d)).card + (Y+d+1) + (Y+1) + (exceptions Y m d).card := by
  let A := (ordered (m+d)).image (fun y => m-y)
  let L := range (Y+d+1)
  let R := (range (Y+1)).image (fun y => m-y)
  have hs : opposite m d ⊆ A ∪ L ∪ R ∪ exceptions Y m d := by
    intro x hx
    by_cases h : x ≤ Y+d
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_range.mpr (by omega))))
    have h₀ : x ≤ m := by
      have hh := pos_of_good (mem_filter.mp hx).2.2.1
      omega
    by_cases h' : m-x ≤ Y
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨m-x,mem_range.mpr (by omega),by omega⟩))
    by_cases he : m-x ∈ ordered (m+d)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨m-x,he,by omega⟩)))
    exact mem_union_right _ (exception_of_mixed hx (by omega) (by omega) he)
  have h₁ : A.card ≤ (ordered (m+d)).card := card_image_le
  have h₂ : L.card = Y+d+1 := card_range _
  have h₃ : R.card ≤ Y+1 := card_image_le.trans_eq (card_range _)
  have h₄ := card_le_card hs
  have h₅ := card_union_le A L
  have h₆ := card_union_le (A ∪ L) R
  have h₇ := card_union_le (A ∪ L ∪ R) (exceptions Y m d)
  omega

theorem growth {K Y X h m d : ℕ} (s : Settings K Y X h)
    (hd : d ≤ h) (hm : d ≤ m) (hx : m+d < X) :
    2*((ordered m).card:ℝ) ≤ (ordered (m-d)).card + 3*((ordered (m+d)).card:ℝ) +
      4*Y + 2*d + 4 + 16*(d:ℝ)^3 * error K Y X := by
  have ht := Lag.lag_diff hm
  have hs := mixed_card Y m d
  have hg : 2*(ordered m).card ≤ (ordered (m-d)).card + 3*(ordered (m+d)).card +
      4*Y + 2*d + 4 + 2*(exceptions Y m d).card := by omega
  have hl := Nat.cast_le (α := ℝ) |>.mpr hg
  push_cast at hl
  linarith only [hl,count_exceptions s hd hm hx]
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

def skin (Y m h : ℕ) :=
  range (Y+h+1) ∪ (range (Y+1)).image (fun y => m-y) ∪ exceptions Y m h

noncomputable def budget (K Y X h : ℕ) : ℝ :=
  2*Y+h+2+8*(h:ℝ)^3 * error K Y X

theorem skin_bound {K Y X h m : ℕ} (s : Settings K Y X h)
    (hm : h ≤ m) (hx : m+h < X) :
    ((skin Y m h).card:ℝ) ≤ budget K Y X h := by
  let L := range (Y+h+1)
  let R := (range (Y+1)).image (fun y => m-y)
  have hl : L.card = Y+h+1 := card_range _
  have hr : R.card ≤ Y+1 := card_image_le.trans_eq (card_range _)
  have hg : (skin Y m h).card ≤ 2*Y+h+2+(exceptions Y m h).card := by
    have h₁ := card_union_le L R
    have h₂ := card_union_le (L ∪ R) (exceptions Y m h)
    change (L ∪ R ∪ exceptions Y m h).card ≤ _
    omega
  have ha := Nat.cast_le (α := ℝ) |>.mpr hg
  push_cast at ha
  unfold budget
  linarith only [ha,count_exceptions s le_rfl hm hx]

def carried (n d : ℕ) := (ordered n).image (fun y => n-d-y)

theorem short_run {n d e h x Y : ℕ} (hx : x ∈ ordered (n-d)) (hd : d ≤ h) (he : e ≤ h)
    (hn : d+e ≤ n) (h₁ : x ∉ ordered n)
    (h₂ : ¬ ((intervalCount (x-e)).Prime ∧ (intervalCount (n-d-x)).Prime)) :
    x ∈ carried n d ∪ skin Y (n-d) h := by
  have hdx := pos_of_good (mem_ordered.mp hx).2
  by_cases hmem : n-d-x ∈ ordered n
  · exact mem_union_left _ (mem_image.mpr ⟨_,hmem,by omega⟩)
  apply mem_union_right
  by_cases hl : x ≤ Y+h
  · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
  by_cases hu : n-d-x ≤ Y
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨n-d-x,mem_range.mpr (by omega),by omega⟩))
  apply mem_union_right
  obtain ⟨hb,hc⟩ := mem_ordered.mp hx
  have ha : ¬ (intervalCount (x-e)).Prime := fun ht => h₂ ⟨ht,hc⟩
  have hd' : ¬ (intervalCount (n-d+d-x)).Prime := by
    rw [Nat.sub_add_cancel (by omega)]
    exact fun ht => h₁ (mem_ordered.mpr ⟨hb,ht⟩)
  have h₀ : ¬ (intervalCount (x+d)).Prime := by
    intro hp
    apply hmem
    exact mem_ordered.mpr ⟨hc,by rwa [show n-(n-d-x)=x+d by omega]⟩
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := transition (by omega : x-e ≤ x) (by tauto)
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := transition (by omega : x ≤ x+d) (by tauto)
  obtain ⟨w,hw₁,hw₂,r,hr⟩ := transition (by omega : n-d-x ≤ n-d+d-x) (by tauto)
  let a := x-u
  let b := v-x-1
  let c := w-(n-d-x)-1
  have h₃ : a < h := by unfold a;omega
  have h₄ : b < h := by unfold b;omega
  have h₅ : c < h := by unfold c;omega
  have ht : n-d-a+(c+1)-u = w := by unfold a c;omega
  have hj : u+(a+(b+1))=v := by unfold a b;omega
  have ht' : gateAt (a+(b+1)) q u := by
    change gateAt 0 q (u+(a+(b+1)))
    rwa [hj]
  refine mem_biUnion.mpr ⟨(a,b,c,p,q,r),by simp [indices,h₃,h₄,h₅],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,ht'⟩
  · omega
  · omega
  · omega
  · rwa [ht]
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

def reflectAt (n : ℕ) (A : Finset ℕ) := A.image (fun x => n-x)
def oppositeEnd (n d e : ℕ) := (ordered (n-d-e)).image (·+e)
def spill (n d Y h : ℕ) := carried n d ∪ skin Y (n-d) h

theorem spill_card (n d Y h : ℕ) :
    (spill n d Y h).card ≤ (ordered n).card + (skin Y (n-d) h).card :=
  (card_union_le ..).trans (Nat.add_le_add_right card_image_le _)

theorem one_side {n d e h x Y : ℕ} (hx : x ∈ ordered (n-d)) (hd : d ≤ h) (he : e ≤ h)
    (hn : d+e ≤ n) (h₁ : x ∉ ordered n) (h₂ : x ∉ oppositeEnd n d e) :
    x ∈ spill n d Y h := by
  apply short_run hx hd he hn h₁
  rintro ⟨ht,hy⟩
  have := pos_of_good ht
  apply h₂
  refine mem_image.mpr ⟨x-e,mem_ordered.mpr ⟨ht,?_⟩,by omega⟩
  rwa [show n-d-e-(x-e) = n-d-x by omega]

theorem reflected_card {n e : ℕ} :
    (reflectAt n (ordered (n-e))).card = (ordered (n-e)).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have h₁ := pos_of_good (mem_ordered.mp hx).2
  have h₂ := pos_of_good (mem_ordered.mp hy).2
  change n-x = n-y at he
  omega

theorem meet (n d e : ℕ) :
    ordered (n-d) ∩ reflectAt n (ordered (n-e)) ⊆ ordered n := by
  intro x hx
  obtain ⟨hx,hyimp⟩ := mem_inter.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hyimp
  have := pos_of_good (mem_ordered.mp hy).2
  exact mem_ordered.mpr ⟨(mem_ordered.mp hx).1,
    by rw [show n-(n-y)=y by omega];exact (mem_ordered.mp hy).1⟩

theorem cover {n d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) (hn : d+e ≤ n) :
    ordered (n-d) ∪ reflectAt n (ordered (n-e)) ⊆
      ordered n ∪ oppositeEnd n d e ∪ spill n d Y h ∪ reflectAt n (spill n e Y h) := by
  intro x hx
  by_cases ha : x ∈ ordered n
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ ha))
  by_cases hb : x ∈ oppositeEnd n d e
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hb))
  rcases mem_union.mp hx with ha'|hb'
  · exact mem_union_left _ (mem_union_right _ (one_side ha' hd he hn ha hb))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
  apply mem_union_right
  refine mem_image.mpr ⟨y,one_side hy he hd (by omega) (fun h => ha (swap h)) ?_,rfl⟩
  intro hh
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
  have := pos_of_good (mem_ordered.mp hz).2
  apply hb
  refine mem_image.mpr ⟨n-e-d-z,?_,by omega⟩
  rw [show n-d-e=n-e-d by omega]
  exact swap hz

theorem adjacent_nat {n d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) (hn : d+e ≤ n) :
    (ordered (n-d)).card + (ordered (n-e)).card ≤
      (ordered (n-d-e)).card + 4*(ordered n).card +
        (skin Y (n-d) h).card + (skin Y (n-e) h).card := by
  let A := ordered n
  let B := oppositeEnd n d e
  let L := spill n d Y h
  let R := reflectAt n (spill n e Y h)
  have h₁ : B.card ≤ (ordered (n-d-e)).card := card_image_le
  have h₂ : L.card ≤ (ordered n).card + (skin Y (n-d) h).card := spill_card ..
  have h₃ : R.card ≤ (ordered n).card + (skin Y (n-e) h).card :=
    card_image_le.trans (spill_card ..)
  have hu := card_le_card (cover Y hd he hn)
  have hi := card_le_card (meet n d e)
  have hh := card_union_add_card_inter (ordered (n-d)) (reflectAt n (ordered (n-e)))
  rw [reflected_card] at hh
  have h₄ := card_union_le A B
  have h₅ := card_union_le (A ∪ B) L
  have h₆ := card_union_le (A ∪ B ∪ L) R
  change _ ≤ (A ∪ B ∪ L ∪ R).card at hu
  unfold A at *
  omega

noncomputable def count (n : ℕ) : ℝ := (ordered n).card

theorem adjacent {K Y X h n d e : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) (hd : d ≤ h) (he : e ≤ h) :
    count (n-d) + count (n-e) ≤ count (n-(d+e)) + 4*count n + 2*budget K Y X h := by
  have hv := Nat.cast_le (α := ℝ) |>.mpr (adjacent_nat (n := n) Y hd he (by omega))
  push_cast at hv
  unfold count
  rw [show n-(d+e)=n-d-e by omega]
  linarith only [hv,skin_bound s (by omega : h ≤ n-d) (by omega),
    skin_bound s (by omega : h ≤ n-e) (by omega)]
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Finset
open Real (log)

noncomputable def window (n h : ℕ) := ∑ i ∈ range h, count (n-i)

theorem window_even_odd (n h : ℕ) :
    window n (2*h) = ∑ i ∈ range h, (count (n-(i+i))+count (n-(i+(i+1)))) := by
  induction h with
  | zero => simp [window]
  | succ h ih =>
    unfold window at *
    rw [show 2*(h+1)=2*h+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,
      show 2*h = h+h by omega,show h+(h+1)=h+h+1 by omega,add_assoc]

theorem near_sum (n h : ℕ) :
    (∑ i ∈ range h, (count (n-i)+count (n-i)+(count (n-i)+count (n-(i+1))))) =
      4 * window n h - count n + count (n-h) := by
  have he := sum_range_succ' (fun i => count (n-i)) h
  rw [sum_range_succ,Nat.sub_zero] at he
  unfold window
  simp only [sum_add_distrib]
  linarith

theorem window_growth {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) :
    4 * window n h + count (n-h) ≤ window n (2*h) + (8*h+1) * count n +
      4*h*budget K Y X h := by
  have he (i : ℕ) (hi : i ∈ range h) :
      count (n-i)+count (n-i)+(count (n-i)+count (n-(i+1))) ≤
        count (n-(i+i))+count (n-(i+(i+1))) + (8*count n+4*budget K Y X h) := by
    have hh := mem_range.mp hi
    linarith only [adjacent s hn hx hh.le hh.le,adjacent s hn hx hh.le (Nat.succ_le_of_lt hh)]
  have hh := sum_le_sum he
  rw [near_sum,sum_add_distrib,← window_even_odd,sum_const,card_range,nsmul_eq_mul] at hh
  linarith only [hh]

theorem missing_window {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) (ha : a n ≤ 1) :
    4 * window n h ≤ window n (2*h) + 16*h + 2 + 4*h*budget K Y X h := by
  have hc : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small ha
  have ht : 0 ≤ count (n-h) := Nat.cast_nonneg _
  linarith only [window_growth s hn hx,ht,
    mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 8*h+1)]

theorem window_suffices {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X)
    (hl : 16*h + 2 + 4*h*budget K Y X h < window n h)
    (hu : window n (2*h) ≤ 3 * window n h) : 1 < a n := by
  by_contra! ha
  linarith only [missing_window s hn hx ha,hl,hu]

theorem of_windows (B : ℕ) (hb : ∀ n : ℕ, 53 ≤ n → n ≤ B → 1 < a n)
    (h : ∀ n > B, ∃ K Y X d : ℕ, Settings K Y X d ∧
    2*d ≤ n ∧ n+d < X ∧ 16*d + 2 + 4*d*budget K Y X d < window n d ∧
    window n (2*d) ≤ 3 * window n d) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n B with h₁|h₁
  · exact hb n hn h₁
  obtain ⟨K,Y,X,d,s,h₂,h₃,h₄,h₅⟩ := h n h₁
  exact window_suffices s h₂ h₃ h₄ h₅
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

def order (n : ℕ) := Nat.log 2 n
def large (k : ℕ) := 256*k
def depth (k : ℕ) := 2^(k/80)

theorem order_tends : Tendsto order atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) hn

theorem large_tends : Tendsto large atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop a] with n hn
  unfold large
  omega

theorem deep_enough {k : ℕ} (hk : 1600 ≤ k) : large k ≤ depth k := by
  have hh : ∀ t : ℕ, 20 ≤ t → 20480*(t+1) ≤ 2^t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t _ ih => rw [pow_succ];omega
  unfold large depth
  have := hh (k/80) (by omega)
  omega

theorem depth_log {k : ℕ} (hk : 1600 ≤ k) :
    (k:ℝ) ≤ 320 * log (depth k) := by
  rw [depth,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  have hx : (k:ℝ) ≤ 160 * ((k/80:ℕ):ℝ) :=
    by exact_mod_cast (show k ≤ 160*(k/80) by omega)
  linarith only [hx,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (k/80))]

theorem depth_pow {n : ℕ} (hn : 0 < n) : depth (order n)^80 ≤ n := by
  unfold depth order
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log 2 n / 80 * 80 ≤ Nat.log 2 n by omega)).trans
    (Nat.pow_log_le_self 2 hn.ne')

theorem disc_log (n : ℕ) : Nat.log 2 (discriminant (2*(4*n))) ≤ 3*(order n+5) := by
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hh : 2*(2*(4*n)) ≤ 2^(order n+5) := by
    rw [show order n+5=(Nat.log 2 n).succ+4 by unfold order;omega,pow_add]
    norm_num
    omega
  have hb : discriminant (2*(4*n)) ≤ 2^(3*(order n+5)) := by
    rw [mul_comm 3, pow_mul,pow_succ,pow_two]
    unfold discriminant
    exact Nat.mul_le_mul (Nat.mul_le_mul hh (by omega)) (by omega)
  exact (Nat.log_mono_right (b := 2) hb).trans_eq (Nat.log_pow (by decide) _)

theorem radius_le {k h : ℕ} (hh : h^4 ≤ k) : h ≤ k :=
  (Nat.le_self_pow (by decide : 4 ≠ 0) h).trans hh

theorem canonical {n h : ℕ} (hk : 1600 ≤ order n) (hh : h^4 ≤ order n) :
    Settings (large (order n)) (depth (order n)) (4*n) h ∧ 2*h ≤ n ∧ n+h < 4*n := by
  have hl := radius_le hh
  have ho : order n ≤ n := Nat.log_le_self _ _
  have hp := depth_pow (by omega : 0 < n)
  have hd := deep_enough hk
  have hm := (Nat.le_self_pow (by decide : 80 ≠ 0) (depth (order n))).trans hp
  have he := disc_log n
  refine ⟨⟨?_,hd,by omega,?_,?_⟩,?_,?_⟩ <;> unfold large at * <;> omega
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

theorem log_coeff {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, B * (1+10*log (large k))^12 ≤ k := by
  have he : (0:ℝ) < 1 / (256 * B * 11^12) := by positivity
  have ht := large_tends.eventually (Sharp.pow_log_small 12 he)
  have hh := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp large_tends))
  filter_upwards [ht,hh.eventually (eventually_ge_atTop 1)] with k hk h₁
  change 1 ≤ log (large k) at h₁
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 1+10*log (large k))
    (show 1+10*log (large k) ≤ 11*log (large k) by linarith) 12
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ)<256*B*11^12)] at hk
  rw [show (large k:ℝ) = 256*(k:ℝ) by simp [large]] at hk h₂ ⊢
  linarith only [hk,mul_le_mul_of_nonneg_left h₂ hb.le]

theorem coeff_small {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, h^4 ≤ k →
      B * (h:ℝ)^3 * (1+10*log (large k))^3 ≤ k := by
  filter_upwards [log_coeff (pow_pos hb 4)] with k hk
  intro h hh
  have hh' : (h:ℝ)^4 ≤ k := by exact_mod_cast hh
  have h₁ := pow_le_pow_left₀ (by positivity) hh' 3
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have ht := mul_le_mul hk h₁ (by positivity)
    (by positivity : (0:ℝ) ≤ k)
  linarith only [ht]

theorem plain_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ order n →
      A * (order n:ℝ)^2 * (24+2*(depth (order n):ℝ)+h) ≤ n := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp order_tends).eventually
      (eventually_ge_atTop (4*A))] with n hk hA
  intro h hh
  have hd := deep_enough hk
  unfold large at hd
  have hl := radius_le hh
  have ho : order n ≤ n := Nat.log_le_self _ _
  have hp := depth_pow (by omega : 0 < n)
  have h₀ : 1 ≤ depth (order n) := by omega
  have hx := (Nat.pow_le_pow_right h₀ (by decide : 4 ≤ 80)).trans hp
  have hy : (depth (order n):ℝ)^4 ≤ n := by exact_mod_cast hx
  have h₁ : (order n:ℝ) ≤ depth (order n) := by
    exact_mod_cast (by omega : order n ≤ depth (order n))
  have h₂ : 24+2*(depth (order n):ℝ)+h ≤ 4*(depth (order n):ℝ) := by
    exact_mod_cast (by omega : 24+2*depth (order n)+h ≤ 4*depth (order n))
  change 4*A ≤ (order n:ℝ) at hA
  calc
    _ ≤ A * (depth (order n):ℝ)^2 * (4 * depth (order n)) := by gcongr
    _ ≤ _ := by
      linarith only [hy,mul_le_mul_of_nonneg_right (hA.trans h₁)
        (show 0 ≤ (depth (order n):ℝ)^3 by positivity)]
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

theorem sieve_error {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ order n →
      A * (order n:ℝ)^2 * (8*(h:ℝ)^3 *
        error (large (order n)) (depth (order n)) (4*n)) ≤ n := by
  have hb := base_pos 8
  let B := A*8*2048*4*320^3 / (base 8)^3
  have hB : 0 < B := by unfold B;positivity
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (coeff_small hB)] with n hk he
  intro h hh
  let k := order n
  have hg : B*h^3*(1+10*log (large k))^3 ≤ (k:ℝ) := he h hh
  unfold B at hg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < base 8^3)] at hg
  have hd := depth_log (k := k) hk
  have hk' : 0 < k := by unfold k; omega
  have hl : 0 < log (depth k) :=
    by linarith only [hd,show (0:ℝ) < k by positivity]
  have ht := pow_le_pow_left₀ (by positivity) hd 3
  change A * (k:ℝ)^2 * (8*(h:ℝ)^3 * error (large k) (depth k) (4*n)) ≤ n
  rw [error,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hg (show 0 ≤ (k:ℝ)^2 * n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (base 8)^3 * n by positivity)
  linarith only [h₁,h₂]

noncomputable def remainder (n h : ℕ) : ℝ :=
  budget (large (order n)) (depth (order n)) (4*n) h

theorem remainder_pos (n h : ℕ) : 0 < remainder n h := by
  unfold remainder budget
  have := error_nonneg (large (order n)) (depth (order n)) (4*n)
  positivity

theorem remainder_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ order n →
      A * (order n:ℝ)^2 * (22 + remainder n h) ≤ n := by
  filter_upwards [plain_small (by positivity : 0 < 2*A),
    sieve_error (by positivity : 0 < 2*A)] with n hp he
  intro h hh
  unfold remainder budget
  linarith only [hp h hh,he h hh]

theorem almost_superadditive {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ d e : ℕ, (d+e)^4 ≤ order n →
      A * (order n:ℝ)^2 * (count (n-d)+count (n-e)-count (n-(d+e))) ≤ n := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    remainder_small (by positivity : 0 < 2*A)] with n hk hr
  intro hc d e he
  obtain ⟨s,h₁,h₂⟩ := canonical hk he
  have ht := adjacent (d := d) (e := e) s h₁ h₂ (by omega) (by omega)
  have hc' : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  have hv : count (n-d)+count (n-e)-count (n-(d+e)) ≤ 2*(22+remainder n (d+e)) := by
    unfold remainder
    linarith
  linarith only [hr _ he,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A*(order n:ℝ)^2 by positivity)]
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

theorem between_exceptions {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ h : ℕ, h^4 ≤ order n → a (n-h) ≤ 1 →
      ∀ i ≤ h, A*(order n:ℝ)^2 * count (n-i) ≤ n := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    remainder_small (by positivity : 0 < 2*A)] with n hk hr
  intro hc h hh hc' i hi
  obtain ⟨s,h₁,h₂⟩ := canonical hk hh
  have ht := adjacent (d := i) (e := h-i) s h₁ h₂ hi (by omega)
  rw [Nat.add_sub_of_le hi] at ht
  have ca : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  have cb : count (n-h) ≤ 2 := by unfold count;exact_mod_cast ordered_small hc'
  have cg : 0 ≤ count (n-(h-i)) := Nat.cast_nonneg _
  have hv : count (n-i) ≤ 2*(22+remainder n h) := by
    unfold remainder
    linarith
  linarith only [hr h hh,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A*(order n:ℝ)^2 by positivity)]

theorem obstruction_short {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ h : ℕ, 1 ≤ h → h^4 ≤ order n →
      A * (order n:ℝ)^2 * (4*window n h-window n (2*h)) ≤ (n:ℝ)*h := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    remainder_small (by positivity : 0 < 4*A)] with n hk hr
  intro hc h hl hh
  obtain ⟨s,h₁,h₂⟩ := canonical hk hh
  have ht := missing_window s h₁ h₂ hc
  have ht' : (1:ℝ) ≤ h := by exact_mod_cast hl
  have hv : 4*window n h-window n (2*h) ≤ 4*(22+remainder n h)*h := by
    unfold remainder
    linarith only [ht,ht']
  linarith only [mul_le_mul_of_nonneg_right (hr h hh) (Nat.cast_nonneg (α := ℝ) h),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ A*(order n:ℝ)^2 by positivity)]

theorem eventual_of_windows {A : ℝ} (ha : 0 < A)
    (hw : ∀ᶠ n : ℕ in atTop, ∃ h : ℕ, 1 ≤ h ∧ h^4 ≤ order n ∧
      (n:ℝ)*h ≤ A * (order n:ℝ)^2 * window n h ∧ window n (2*h) ≤ 3*window n h) :
    ∀ᶠ n : ℕ in atTop, 1 < a n := by
  filter_upwards [hw,obstruction_short (by positivity : 0 < 2*A),
    eventually_gt_atTop 0] with n hw ho hn
  obtain ⟨h,hl,hu,h₁,h₂⟩ := hw
  by_contra! hc
  have hp : 0 < (n:ℝ)*h := by positivity
  linarith only [hp,h₁,ho hc h hl hu,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ A*(order n:ℝ)^2 by positivity)]
end A239428.Triple

namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Nat hiding log
open Finset
open Real (log)

def allowed (K Y t j k : ℕ) :=
  Triple.moduli K Y t j ∩ Triple.moduli K Y (t+k) j

theorem allowed_sub (K Y t j k : ℕ) : allowed K Y t j k ⊆ primes K Y :=
  inter_subset_left.trans (Triple.moduli_sub ..)

theorem omitted_card {K Y t j k X : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t)
    (hx : t+k+j ≤ 2*X) (hd : 32 * Nat.log 2 (discriminant (2*X)) ≤ K) :
    8*(primes K Y \ allowed K Y t j k).card ≤ K := by
  have hs : primes K Y \ allowed K Y t j k ⊆
      (primes K Y \ Triple.moduli K Y t j) ∪ (primes K Y \ Triple.moduli K Y (t+k) j) := by
    intro p hp
    simp only [allowed,mem_sdiff,mem_union,mem_inter] at *
    tauto
  have h₀ := (card_le_card hs).trans (card_union_le ..)
  have h₁ := Triple.few_removed (j := j) (Y := Y) hk ht
  have h₂ := Triple.few_removed (j := j) (Y := Y) hk (by omega : 2 ≤ t+k)
  have h₃ := Nat.log_mono_right (b := 2) (Triple.disc_mono hx)
  have h₄ := Nat.log_mono_right (b := 2) (Triple.disc_mono (by omega : t ≤ 2*X))
  have h₅ := Nat.log_mono_right (b := 2) (Triple.disc_mono (by omega : t+j ≤ 2*X))
  have h₆ := Nat.log_mono_right (b := 2) (Triple.disc_mono (by omega : t+k ≤ 2*X))
  omega

theorem reciprocal_bound {K : ℕ} {D : Finset ℕ} (hk : 8 ≤ K) (hc : 8*D.card ≤ K)
    (hs : ∀ p ∈ D, K ≤ p) : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2 := by
  have hb : (8:ℝ) * D.card ≤ K := by exact_mod_cast hc
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  calc
    _ ≤ ∑ _ ∈ D, 4/(K:ℝ) := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_left (by norm_num) hK (by exact_mod_cast hs p hp)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hK]
      linarith

theorem support_four {A : Finset ℕ} {p a b c d : ℕ}
    (ha : a < p) (hb : b < p) (hc : c < p) (hd : d < p)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ x ∈ A, x%p ≠ a ∧ x%p ≠ b ∧ x%p ≠ c ∧ x%p ≠ d) :
    (support A p).card + 4 ≤ p := by
  have ht := Triple.support_three (A := insert d A) ha hb hc hab hac hbc (by
    intro x hx
    rcases mem_insert.mp hx with rfl | h'
    · rw [Nat.mod_eq_of_lt hd]
      exact ⟨had.symm,hbd.symm,hcd.symm⟩
    · exact ⟨(h x h').1,(h x h').2.1,(h x h').2.2.1⟩)
  have he : d ∉ support A p := by
    intro hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact (h x hx).2.2.2 rfl
  unfold support at he
  rw [support,image_insert,Nat.mod_eq_of_lt hd,card_insert_of_notMem he] at ht
  exact ht

theorem separated {j p : ℕ} (hj : 0 < j) (hl : 2*j+1 < p)
    (a b : Bool) : ¬ (j + rootAt p a ≡ rootAt p b [MOD p]) := by
  intro he
  have h : j + rootAt p a < p := by unfold rootAt;split <;> omega
  have hx := he.eq_of_lt_of_lt h (rootAt_lt (by omega) b)
  unfold rootAt at hx
  split_ifs at hx <;> omega

theorem cross_neq {K Y t j p v : ℕ} (hp : p ∈ Triple.moduli K Y t j)
    {a b : Bool} (hv : j+v ≡ rootAt p b [MOD p])
    (c : Bool) :
    rootAt p a ≠ back p (t%p) (rootAt p c) ∧
      v ≠ back p (t%p) (rootAt p c) := by
  obtain ⟨hpp,hl,hu⟩ := prime_info.mp (Triple.moduli_sub _ _ _ _ hp)
  obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
  have ht := (mem_filter.mp hp₁).2
  have ht' := (mem_filter.mp hp₂).2
  have h₀ := Nat.mod_lt t hpp.pos
  have h₃ : rootAt p c < p := by unfold rootAt;have := hpp.two_le;split <;> omega
  let w := back p (t%p) (rootAt p c)
  have hw : rootAt p c + w ≡ t [MOD p] := back_add h₀ h₃
  constructor
  · intro he
    apply ht a c
    rw [he,add_comm]
    exact hw.symm
  · intro he
    apply ht' b c
    have h := hw.symm.add (Nat.ModEq.refl j)
    change v=w at he
    rw [← he,show rootAt p c + v + j = j + v + rootAt p c by omega] at h
    exact h.trans (hv.add (Nat.ModEq.refl _))
end A239428.Four

namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Nat hiding log
open Finset
open Real (log)

def candidates (Y t j k : ℕ) (a b c d : Bool) :=
  (Triple.candidates Y t j a b c).filter fun x => gateAt k d (t-x)

theorem back_avoid {p x t : ℕ} {c : Bool} (hpp : p.Prime) (hl : 2 < p)
    (hu : p < t-x) (hc : gateAt 0 c (t-x)) :
    x%p ≠ back p (t%p) (rootAt p c) := by
  intro he
  have hh : rootAt p c + x%p ≡ t-x + x%p [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.add_mod_mod (t-x),Nat.sub_add_cancel (by omega),he]
    exact back_add (Nat.mod_lt t hpp.pos) (rootAt_lt hl c)
  have hg := Nat.ModEq.add_right_cancel' _ hh
  exact rootAt_avoid hpp hl hu hc
    ((show (t-x)%p = rootAt p c % p from hg.symm).trans (Nat.mod_eq_of_lt (rootAt_lt hl c)))

theorem roots {K Y t j k p : ℕ} (_hk : 8 ≤ K) (hj : 0 < j) (hk' : 0 < k)
    (hK : 2*j+1 ≤ K) (hK' : 2*k+1 ≤ K) (hp : p ∈ allowed K Y t j k)
    (a b c d : Bool) :
    (support (candidates Y t j k a b c d) p).card + 4 ≤ p := by
  obtain ⟨hpp,hl,hu⟩ := prime_info.mp (allowed_sub _ _ _ _ _ hp)
  obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
  have h₁ := rootAt_lt (by omega : 2 < p) a
  have h₂ := rootAt_lt (by omega : 2 < p) b
  have h₃ := rootAt_lt (by omega : 2 < p) c
  have h₄ := rootAt_lt (by omega : 2 < p) d
  let v := back p (rootAt p b) j
  let w := back p (t%p) (rootAt p c)
  let z := back p ((t+k)%p) (rootAt p d)
  have hv : v < p := Nat.mod_lt _ hpp.pos
  have hw : w < p := Nat.mod_lt _ hpp.pos
  have hz : z < p := Nat.mod_lt _ hpp.pos
  have hv' : j+v ≡ rootAt p b [MOD p] :=
    (back_add h₂ (by omega : j < p)).trans (Nat.mod_eq_of_lt h₂).symm
  have hw' : rootAt p c + w ≡ t [MOD p] := back_add (Nat.mod_lt _ hpp.pos) h₃
  have hz' : rootAt p d + z ≡ t+k [MOD p] := back_add (Nat.mod_lt _ hpp.pos) h₄
  obtain ⟨hc₁,hc₂⟩ := cross_neq (a := a) hp₁ hv' c
  obtain ⟨hd₁,hd₂⟩ := cross_neq (a := a) hp₂ hv' d
  refine support_four h₁ hv hw hz ?_ hc₁ hd₁ hc₂ hd₂ ?_ ?_
  · intro he
    rw [← he] at hv'
    exact separated hj (by omega) a b hv'
  · intro he
    have h := (hw'.add (Nat.ModEq.refl k)).trans hz'.symm
    rw [← he, show rootAt p c + w + k = k + rootAt p c + w by omega] at h
    exact separated hk' (by omega) c d (Nat.ModEq.add_right_cancel' _ h)
  intro x hx
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx,hxl,hyl,ha,hc⟩ := mem_filter.mp hx
  have he := mem_range.mp hx
  refine ⟨rootAt_avoid hpp (by omega) (by omega) ha,?_,
    back_avoid hpp (by omega) (by omega) hc,?_⟩
  · intro h
    apply rootAt_avoid (b := b) hpp (by omega) (by omega : p < x+j)
      (show gateAt 0 b (x+j) from hb)
    rw [add_comm,Nat.add_mod,Nat.mod_eq_of_lt (by omega : j < p),h]
    exact back_add h₂ (by omega)
  · apply back_avoid (t := t+k) (c := d) hpp (by omega) (by omega)
    rw [show t+k-x=t-x+k by omega]
    exact hd

structure Settings (K Y X h : ℕ) : Prop extends Triple.Settings K Y X h where
  bound : 32 * Nat.log 2 (discriminant (2*X)) ≤ K

noncomputable def error (K Y X : ℕ) : ℝ :=
  2048 * X * (1+10*log K)^4 / (Triple.base 8 * log Y)^4

theorem candidate_bound {K Y X h t j k : ℕ} (s : Settings K Y X h)
    (ht : 2 ≤ t) (ht' : t < X) (hj : 1 ≤ j) (hj' : j ≤ 2*h)
    (hk : 1 ≤ k) (hk' : k ≤ 2*h) (hz : t+k+j ≤ 2*X) (a b c d : Bool) :
    ((candidates Y t j k a b c d).card:ℝ) ≤ error K Y X := by
  have hs := allowed_sub K Y t j k
  have he := omitted_card (Y := Y) s.hk ht hz s.bound
  have hr := reciprocal_bound s.hk he (fun _ h => (prime_info.mp (mem_sdiff.mp h).1).2.1.le)
  have hA : candidates Y t j k a b c d ⊆ range X :=
    (filter_subset ..).trans ((filter_subset ..).trans ((filter_subset ..).trans (range_mono ht')))
  have ht := sieve4 s.hk s.hy hs hr s.hx hA
    (fun _ h => roots s.hk hj hk (by have := s.hh;omega) (by have := s.hh;omega) h a b c d)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < Y from
      lt_of_lt_of_le (by have := s.hk;omega) s.hy) : (1:ℝ) < Y)
  have := Triple.base_pos 8
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (Triple.base 8 * log Y)^4)).mpr
  have h₁ := Real.log_natCast_nonneg K
  have hu := pow_le_pow_left₀ (mul_nonneg this.le hl.le)
    (mul_le_mul_of_nonneg_right (Triple.base_lower s.hk) hl.le) 4
  rw [← Triple.base_sq] at ht
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (candidates Y t j k a b c d).card),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (1+10*log K)^4 by positivity)]
end A239428.Four

namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift
open Nat hiding log
open Finset
open Real (log)

abbrev Index := ℕ × ℕ × ℕ × ℕ × Bool × Bool × Bool × Bool
def indices (h : ℕ) : Finset Index :=
  range h ×ˢ range h ×ˢ range h ×ˢ range h ×ˢ (univ : Finset (Bool × Bool × Bool × Bool))
def piece (Y m : ℕ) (i : Index) :=
  let (a,b,c,f,p,q,r,s) := i
  (candidates Y (m-a-c) (a+(b+1)) (c+(f+1)) p q r s).image (·+a)
def exceptions (Y m h : ℕ) := (indices h).biUnion (piece Y m)

theorem index_card (h : ℕ) : (indices h).card = 16*h^4 := by
  simp [indices]
  ring

theorem count_exceptions {K Y X h m : ℕ} (s : Settings K Y X h)
    (hm : 2*h+2 ≤ m) (hx : m < X) :
    ((exceptions Y m h).card:ℝ) ≤ 16*(h:ℝ)^4 * error K Y X := by
  have hh : ∀ i ∈ indices h, ((piece Y m i).card:ℝ) ≤ error K Y X := by
    rintro ⟨a,b,c,f,p,q,r,u⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := candidate_bound (t := m-a-c) (j := a+(b+1)) (k := c+(f+1))
      s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) p q r u
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  calc
    _ ≤ ((∑ i ∈ indices h, (piece Y m i).card : ℕ):ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices h) _ _ hh
      rw [nsmul_eq_mul,index_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
      exact ht

theorem flank {x d e h : ℕ} (hd : d ≤ h) (he : e ≤ h)
    (hx : (intervalCount x).Prime)
    (ha : ¬(intervalCount (x-d)).Prime) (hb : ¬(intervalCount (x+e)).Prime) :
    ∃ a < h, ∃ b < h, ∃ p q : Bool, gateAt 0 p (x-a) ∧ gateAt (a+(b+1)) q (x-a) := by
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := Triple.transition (by omega : x-d ≤ x) (by tauto)
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := Triple.transition (by omega : x ≤ x+e) (by tauto)
  refine ⟨x-u,by omega,v-x-1,by omega,p,q,?_,?_⟩
  · rwa [show x-(x-u)=u by omega]
  · change gateAt 0 q (x-(x-u)+(x-u+(v-x-1+1)))
    rwa [show x-(x-u)+(x-u+(v-x-1+1))=v by omega]

theorem four_events {m d e h x Y : ℕ} (hx : x ∈ ordered m)
    (hd : d ≤ h) (he : e ≤ h) (hl : Y+h < x) (hu : Y+h < m-x)
    (h₁ : x ∉ ordered (m-d)) (h₂ : x ∉ ordered (m+e))
    (h₃ : m-x ∉ ordered (m-d)) (h₄ : m-x ∉ ordered (m+e)) :
    x ∈ exceptions Y m h := by
  obtain ⟨hx',hy'⟩ := mem_ordered.mp hx
  have ht : ¬ (intervalCount (x-d)).Prime := by
    intro hh
    exact h₃ (mem_ordered.mpr ⟨hy',by rwa [show m-d-(m-x)=x-d by omega]⟩)
  have ht' : ¬ (intervalCount (x+e)).Prime := by
    intro hh
    exact h₄ (mem_ordered.mpr ⟨hy',by rwa [show m+e-(m-x)=x+e by omega]⟩)
  have hv : ¬ (intervalCount (m-x-d)).Prime := by
    intro hh
    exact h₁ (mem_ordered.mpr ⟨hx',by rwa [show m-d-x=m-x-d by omega]⟩)
  have hv' : ¬ (intervalCount (m-x+e)).Prime := by
    intro hh
    exact h₂ (mem_ordered.mpr ⟨hx',by rwa [show m+e-x=m-x+e by omega]⟩)
  obtain ⟨a,ha,b,hb,p,q,hp,hq⟩ := flank hd he hx' ht ht'
  obtain ⟨c,hc,f,hf,r,s,hr,hs⟩ := flank hd he hy' hv hv'
  refine mem_biUnion.mpr ⟨(a,b,c,f,p,q,r,s),by simp [indices,ha,hb,hc,hf],?_⟩
  apply mem_image.mpr
  refine ⟨x-a,?_,by omega⟩
  have hh : m-a-c-(x-a)=m-x-c := by omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,hq⟩,?_⟩
  · omega
  · omega
  · omega
  · rwa [hh]
  · rwa [hh]
end A239428.Four

namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift
open Nat hiding log
open Finset Filter
open Real (log)

theorem bridge_nat {m d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) :
    (ordered m).card ≤ 2*((ordered (m-d)).card + (ordered (m+e)).card + (Y+h+1)) +
      (exceptions Y m h).card := by
  let B := ordered (m-d) ∪ ordered (m+e) ∪ range (Y+h+1)
  let R := Triple.reflectAt m B
  have hs : ordered m ⊆ B ∪ R ∪ exceptions Y m h := by
    intro x hx
    have hx' := pos_of_good (mem_ordered.mp hx).2
    by_cases h₁ : x ∈ B
    · exact mem_union_left _ (mem_union_left _ h₁)
    by_cases h₂ : m-x ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨m-x,h₂,by omega⟩))
    simp only [B,mem_union,mem_range,not_or] at h₁ h₂
    exact mem_union_right _ (four_events hx hd he (by omega) (by omega)
      h₁.1.1 h₁.1.2 h₂.1.1 h₂.1.2)
  have hb : B.card ≤ (ordered (m-d)).card + (ordered (m+e)).card + (Y+h+1) :=
    (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_range _).le)
  have hr : R.card ≤ B.card := card_image_le
  have ht := card_le_card hs
  have hc := card_union_le B R
  have hu := card_union_le (B ∪ R) (exceptions Y m h)
  omega

noncomputable def budget (K Y X h : ℕ) : ℝ :=
  2*(Y+h+1) + 16*(h:ℝ)^4 * error K Y X

theorem bridge {K Y X m d e h : ℕ} (s : Settings K Y X h) (hm : 2*h+2 ≤ m)
    (hx : m < X) (hd : d ≤ h) (he : e ≤ h) :
    Triple.count m ≤ 2*(Triple.count (m-d) + Triple.count (m+e)) + budget K Y X h := by
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (bridge_nat (m := m) Y hd he)
  push_cast at h₁
  unfold Triple.count budget
  linarith only [h₁,count_exceptions s hm hx]

theorem canonical {n h : ℕ} (hk : 1600 ≤ Triple.order n) (hh : h ≤ Triple.order n) :
    Settings (Triple.large (Triple.order n)) (Triple.depth (Triple.order n)) (4*n) h ∧
      4*h+2 ≤ n := by
  have ho : Triple.order n ≤ n := Nat.log_le_self _ _
  have hp := Triple.depth_pow (by omega : 0 < n)
  have hd := Triple.deep_enough hk
  have hm := (Nat.le_self_pow (by decide : 80 ≠ 0) (Triple.depth (Triple.order n))).trans hp
  have he := Triple.disc_log n
  refine ⟨⟨⟨?_,hd,by omega,?_,?_⟩,?_⟩,?_⟩ <;> unfold Triple.large at * <;> omega

theorem coeff_small {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ h : ℕ, h^3 ≤ k →
      B * (h:ℝ)^4 * (1+10*log (Triple.large k))^4 ≤ (k:ℝ)^2 := by
  filter_upwards [Triple.log_coeff (pow_pos hb 3), Filter.eventually_ge_atTop 1] with k hk h₀
  intro h hh
  have hh' : (h:ℝ)^3 ≤ k := by exact_mod_cast hh
  have h₁ := pow_le_pow_left₀ (by positivity) hh' 4
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  have ht := mul_le_mul hk h₁ (by positivity) (by positivity : (0:ℝ) ≤ k)
  have hu : 1 ≤ (k:ℝ) := by exact_mod_cast h₀
  have hc := pow_le_pow_right₀ hu (by decide : 5 ≤ 6)
  linarith only [ht,hc]
end A239428.Four

namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift
open Triple (large order depth order_tends depth_log base base_pos count)
open Filter Finset
open Real (log)

theorem sieve_error {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^3 ≤ order n →
      A * (order n:ℝ)^2 * (16*(h:ℝ)^4 *
        error (large (order n)) (depth (order n)) (4*n)) ≤ n := by
  have hb := base_pos 8
  let B := A*16*2048*4*320^4 / (base 8)^4
  have hB : 0 < B := by unfold B;positivity
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (coeff_small hB)] with n hk he
  intro h hh
  let k := order n
  have hg : B*h^4*(1+10*log (large k))^4 ≤ (k:ℝ)^2 := he h hh
  unfold B at hg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < base 8^4)] at hg
  have hd := depth_log (k := k) hk
  have hk' : 0 < k := by unfold k; omega
  have hl : 0 < log (depth k) :=
    by linarith only [hd,show (0:ℝ) < k by positivity]
  have ht := pow_le_pow_left₀ (by positivity) hd 4
  change A * (k:ℝ)^2 * (16*(h:ℝ)^4 * error (large k) (depth k) (4*n)) ≤ n
  rw [error,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hg (show 0 ≤ (k:ℝ)^2 * n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (base 8)^4 * n by positivity)
  linarith only [h₁,h₂]

theorem budget_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^3 ≤ order n →
      A * (order n:ℝ)^2 * (8 + budget (large (order n)) (depth (order n)) (4*n) h) ≤ n := by
  filter_upwards [Triple.plain_small (by positivity : 0 < 4*A),
    sieve_error (by positivity : 0 < 2*A),order_tends.eventually (eventually_ge_atTop 1600)]
    with n hp he hk
  intro h hh
  have hd := Triple.deep_enough hk
  unfold large at hd
  have h₀ := (Nat.le_self_pow (by decide : 3 ≠ 0) h).trans hh
  have ht : (h:ℝ) ≤ depth (order n) := by exact_mod_cast (show h ≤ depth (order n) by omega)
  have hv : 8+2*((depth (order n):ℝ)+h+1) ≤ 2*(24+2*(depth (order n):ℝ)+(0:ℝ)) :=
    by linarith
  have hx := hp 0 (by simp)
  rw [Nat.cast_zero] at hx
  unfold budget
  linarith only [hx,he h hh,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A*(order n:ℝ)^2 by positivity)]

theorem sandwich {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ d e h : ℕ, d ≤ h → e ≤ h → h^3 ≤ order n →
      A*(order n:ℝ)^2 * (8 + count n - 2*(count (n-d)+count (n+e))) ≤ n := by
  filter_upwards [budget_small ha,order_tends.eventually (eventually_ge_atTop 1600)]
    with n hb hk
  intro d e h hd he hh
  obtain ⟨s,hs⟩ := canonical hk ((Nat.le_self_pow (by decide : 3 ≠ 0) h).trans hh)
  have ht := bridge s (by omega : 2*h+2 ≤ n) (by omega) hd he
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [ht])
    (by positivity : 0 ≤ A*(order n:ℝ)^2)) (hb h hh)

theorem between_exceptions {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ h : ℕ, h^3 ≤ order n → a (n-h) ≤ 1 →
      ∀ i ≤ h, A*(order n:ℝ)^2 * count (n-i) ≤ n := by
  filter_upwards [budget_small ha,order_tends.eventually (eventually_ge_atTop 1600)]
    with n hb hk
  intro ha h hh hc i hi
  obtain ⟨s,hs⟩ := canonical hk ((Nat.le_self_pow (by decide : 3 ≠ 0) h).trans hh)
  have ht := bridge (d := h-i) (e := i) s (by omega : 2*h+2 ≤ n-i) (by omega) (by omega) hi
  rw [Nat.sub_add_cancel (by omega),show n-i-(h-i)=n-h by omega] at ht
  have h₁ : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small ha
  have h₂ : count (n-h) ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [ht,h₁,h₂])
    (by positivity : 0 ≤ A*(order n:ℝ)^2)) (hb h hh)
end A239428.Four

namespace A239428.Four
open OMA.S_oeis_a239428
open Triple (order count order_tends)
open Filter Finset

def High (A : ℝ) (n : ℕ) : Prop := (n:ℝ) < A*(order n:ℝ)^2*count n

theorem plateau {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, High A n → ∀ h : ℕ, h^3 ≤ order n →
      (∀ d ≤ h, (n:ℝ) < 8*A*(order n:ℝ)^2*count (n-d)) ∨
      (∀ e ≤ h, (n:ℝ) < 8*A*(order n:ℝ)^2*count (n+e)) := by
  filter_upwards [sandwich (show 0 < 2*A by positivity)] with n hn
  intro hh h hl
  unfold High at hh
  by_contra! hc
  obtain ⟨⟨d,hd,hd'⟩,e,he,he'⟩ := hc
  linarith only [hn d e h hd he hl,hh,hd',he',
    show 0 ≤ A*(order n:ℝ)^2 by positivity]

theorem no_flanked {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, High A n → ∀ d e h : ℕ, d ≤ h → e ≤ h → h^3 ≤ order n →
      a (n-d) ≤ 1 → 1 < a (n+e) := by
  filter_upwards [sandwich ha] with n hn
  intro hh d e h hd he hl hc
  by_contra! hu
  have h₁ : count (n-d) ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  have h₂ : count (n+e) ≤ 2 := by unfold count;exact_mod_cast ordered_small hu
  apply (not_le.mpr hh)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith)
    (by positivity : 0 ≤ A*(order n:ℝ)^2)) (hn d e h hd he hl)

open scoped Classical
noncomputable def drops (A : ℝ) (N : ℕ) :=
  (Ioc N (2*N)).filter fun n => High A n ∧ a (n+1) ≤ 1

theorem separated_drops {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ drops A N, ∀ y ∈ drops A N, x < y →
      order N < (y-x)^3 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (no_flanked ha)
  filter_upwards [eventually_ge_atTop B] with N hN
  intro x hx y hy hlt
  obtain ⟨_,_,hx₁⟩ := mem_filter.mp hx
  obtain ⟨hy,hh,hy₁⟩ := mem_filter.mp hy
  obtain ⟨hy₁',_⟩ := mem_Ioc.mp hy
  by_contra! hc
  have hs := hc.trans (Nat.log_mono_right (b := 2) hy₁'.le)
  have h := hB y (by omega) hh (y-(x+1)) 1 (y-x) (by omega) (by omega) hs
  rw [show y-(y-(x+1))=x+1 by omega] at h
  exact hy₁.not_gt (h hx₁)

theorem count_drops {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^3 ≤ order N →
      (drops A N).card * h ≤ N+h := by
  filter_upwards [separated_drops ha] with N hn
  intro h hh
  have hs : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(drops A N ×ˢ range h) ↑(Ioc N (2*N+h)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    have ht := mem_Ioc.mp (mem_filter.mp hx).1
    have hl := mem_range.mp hi
    change x+i ∈ Ioc N (2*N+h)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.1+z.2) ↑(drops A N ×ˢ range h) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    have hl := mem_range.mp hi
    have hu := mem_range.mp hj
    change x+i=y+j at he
    rcases lt_trichotomy x y with ht|ht|ht
    · exact False.elim ((hn x hx y hy ht).not_ge
        ((Nat.pow_le_pow_left (show y-x ≤ h by omega) 3).trans hh))
    · exact Prod.ext ht (show i=j by omega)
    · exact False.elim ((hn y hy x hx ht).not_ge
        ((Nat.pow_le_pow_left (show x-y ≤ h by omega) 3).trans hh))
  have ht := card_le_card_of_injOn _ hs hi
  rw [card_product,card_range,Nat.card_Ioc] at ht
  omega
end A239428.Four

namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset
open Real (log)

def population (N : ℕ) := good N (3*N)
def targets (N : ℕ) :=
  (Ioc (2*N) (6*N)).filter fun n => N ≤ 4096*(order N)^4*a n

theorem enough :
    ∀ᶠ N : ℕ in atTop, N ≤ 8*(order N)^2*(enters N).card := by
  filter_upwards [enter_many,eventually_gt_atTop 1,Triple.order_tends.eventually
    (eventually_ge_atTop 1)] with N hm hn hk
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hh := Real.log_le_log (by positivity : (0:ℝ)<N)
    (show (N:ℝ) ≤ ↑(2^(order N+1) : ℕ) by exact_mod_cast he.le)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add_one] at hh
  have hl : (1:ℝ) ≤ order N := by exact_mod_cast hk
  have hu : log N ≤ 2*(order N:ℝ) := by
    linarith only [hh,hl,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ (order N:ℝ)+1 by positivity)]
  have ht := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hu 2
  have hs : (N:ℝ) ≤ 8*(order N:ℝ)^2*(enters N).card := by
    linarith only [hm,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (enters N).card)]
  exact_mod_cast hs

theorem enters_sub (N : ℕ) : enters N ⊆ population N := by
  intro x hx
  obtain ⟨hx,hg⟩ := mem_filter.mp (mem_filter.mp hx).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,by have := mem_Ioc.mp hx;omega⟩,hg⟩

def fiber (A : Finset ℕ) (n : ℕ) :=
  (A ×ˢ A).filter fun z => z.1 + z.2 = n

theorem sum_pairs {A : Finset ℕ} {N : ℕ} (hs : A ⊆ population N) :
    A.card^2 = ∑ n ∈ Ioc (2*N) (6*N), (fiber A n).card := by
  have ht : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(A ×ˢ A) ↑(Ioc (2*N) (6*N)) := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    have h₁ := mem_Ioc.mp (mem_filter.mp (hs hx)).1
    have h₂ := mem_Ioc.mp (mem_filter.mp (hs hy)).1
    change x+y ∈ Ioc (2*N) (6*N)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  rw [sq,← card_product,card_eq_sum_card_fiberwise ht]
  rfl

theorem upper {A : Finset ℕ} {N : ℕ} (hs : A ⊆ population N) (n : ℕ) :
    (fiber A n).card ≤ 2*a n := by
  apply le_trans _ (fiber_le N (3*N) n)
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hs hx,hs hy⟩,he⟩

theorem many_pairs {A : Finset ℕ} {N : ℕ} (hn : 0 < N) (hs : A ⊆ population N)
    (hc : N ≤ 16*(order N)^2*A.card) :
    A.card^2 ≤ 2*∑ n ∈ targets N, (fiber A n).card := by
  let B := 4096*(order N)^4
  have hb : 0 < B := by
    have ht : 0 < order N := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hc
      simp at hc
      omega
    unfold B
    positivity
  let I := Ioc (2*N) (6*N)
  have hu : B*A.card^2 ≤ B*(∑ n ∈ targets N, (fiber A n).card)+4*N*(2*N) := by
    rw [sum_pairs hs,mul_sum,targets,sum_filter,mul_sum]
    have hl : (I.card:ℕ)=4*N := by rw [Nat.card_Ioc];omega
    have hx : 4*N*(2*N) = ∑ _ ∈ I, 2*N := by rw [sum_const,smul_eq_mul,hl]
    rw [hx,← sum_add_distrib]
    apply sum_le_sum
    intro n _
    split
    · omega
    · rename_i h
      have hm := Nat.mul_le_mul_left B (upper hs n)
      rw [mul_zero,zero_add]
      change ¬ N ≤ B*a n at h
      linarith
  apply Nat.le_of_mul_le_mul_left _ hb
  unfold B at *
  have hh := Nat.pow_le_pow_left hc 2
  linarith only [hu,hh]
end A239428.Frequency

namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset

theorem population_le {N : ℕ} (hn : 0 < N) (hc : N ≤ 8*(order N)^2*(enters N).card) :
    (population N).card ≤ 2*(targets N).card := by
  have hp := card_le_card (enters_sub N)
  have hm := hc.trans (Nat.mul_le_mul_left (8*(order N)^2) hp)
  have hc' : N ≤ 16*(order N)^2*(population N).card := by
    linarith only [hm,hn]
  have hv := many_pairs hn (Subset.rfl : population N ⊆ population N) hc'
  have hs := sum_le_card_nsmul (targets N) (fun n => (fiber (population N) n).card)
    (population N).card (fun n _ => fiber_size N (3*N) n)
  rw [smul_eq_mul] at hs
  have hg : 0 < (population N).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hm
    omega
  apply Nat.le_of_mul_le_mul_right _ hg
  linarith only [hv,hs]

open scoped Classical
noncomputable section
def short (N H : ℕ) :=
  (enters N).filter fun x => ∃ j ∈ Icc 1 H, ∃ b : Bool, gateAt j b x

def long (N H : ℕ) := enters N \ short N H

theorem stays {x H N : ℕ} (hn : 0 < N) (hx : x ∈ long N H) :
    ∀ j ≤ H, intervalCount (x+j) = intervalCount x := by
  obtain ⟨hx',hh⟩ := mem_sdiff.mp hx
  obtain ⟨hl,hu,_,_⟩ := enter_info hn hx'
  simp only [short,mem_filter,hx',true_and] at hh
  push Not at hh
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ha : ¬ (x+(j+1)).Prime := hh _ (mem_Icc.mpr ⟨by omega,hj⟩) false
    have hb : ¬ (2*(x+(j+1))-1).Prime := hh _ (mem_Icc.mpr ⟨by omega,hj⟩) true
    have ht := step_eq (x+j) (by omega)
    rw [show 2*(x+j)+1=2*(x+(j+1))-1 by omega,add_assoc,if_neg ha,if_neg hb] at ht
    exact ht.trans (ih (by omega))

theorem apart {x y H N : ℕ} (hn : 0 < N) (hx : x ∈ long N H)
    (hy : y ∈ long N H) (hlt : x < y) : x+H < y := by
  by_contra! h
  have he := (mem_filter.mp (mem_sdiff.mp hy).1).2
  have h₁ := stays hn hx (y-x) (by omega)
  have h₂ := stays hn hx (y-1-x) (by omega)
  rw [Nat.add_sub_of_le hlt.le] at h₁
  rw [Nat.add_sub_of_le (by omega : x ≤ y-1)] at h₂
  omega

theorem long_count {N H : ℕ} (hn : 0 < N) (hh : H ≤ N) :
    (long N H).card * H ≤ (population N).card := by
  have hs : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(long N H ×ˢ range H) ↑(population N) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hl,hu,hp,_⟩ := enter_info hn (mem_sdiff.mp hx).1
    have he := mem_range.mp hi
    change x+i ∈ population N
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by rwa [stays hn hx i he.le]⟩
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.1+z.2) ↑(long N H ×ˢ range H) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    have hl := mem_range.mp hi
    have hu := mem_range.mp hj
    change x+i=y+j at he
    rcases lt_trichotomy x y with ht|ht|ht
    · have := apart hn hx hy ht
      omega
    · exact Prod.ext ht (show i=j by omega)
    · have := apart hn hy hx ht
      omega
  have ht := card_le_card_of_injOn _ hs hi
  rwa [card_product,card_range] at ht

theorem short_count {N H : ℕ} (hn : 0 < N) (hh : H ≤ N)
    (ht : 2*(population N).card < H*(enters N).card) :
    (enters N).card ≤ 2*(short N H).card := by
  have he : (long N H).card + (short N H).card = (enters N).card :=
    card_sdiff_add_card_eq_card (by intro x hx; simp only [short,mem_filter] at hx;exact hx.1)
  have hl := long_count hn hh
  by_contra! h
  have hc : H*(enters N).card ≤ H*(2*(long N H).card) :=
    Nat.mul_le_mul_left _ (by omega)
  linarith only [hc,ht,hl]
end
end A239428.Frequency

namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset
open scoped Classical

theorem settings {N H : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N) :
    Four.Settings (large (order N)) (depth (order N)) (8*N) H := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hp := Triple.depth_pow (by omega : 0 < N)
  have hd := Triple.deep_enough hk
  have he := Triple.disc_log (2*N)
  rw [show 4*(2*N)=8*N by omega,show order (2*N) = order N+1 by
    rw [mul_comm 2 N];exact Nat.log_mul_base (by decide) (by omega)] at he
  refine ⟨⟨?_,hd,by omega,?_,?_⟩,?_⟩ <;> unfold large at * <;> omega

abbrev Index := ℕ × ℕ × Bool × Bool

def indices (H : ℕ) : Finset Index :=
  Icc 1 H ×ˢ Icc 1 H ×ˢ (univ : Finset (Bool × Bool))

def testset (Y t : ℕ) (i : Index) :=
  Four.candidates Y t i.1 i.2.1 true i.2.2.1 true i.2.2.2

theorem short_info {N H x : ℕ} (hn : 1 ≤ N) (hx : x ∈ short N H) :
    N < x ∧ x ≤ 2*N ∧ (2*x-1).Prime ∧ ∃ j ∈ Icc 1 H, ∃ b, gateAt j b x := by
  simp only [short,mem_filter] at hx
  obtain ⟨hx,hj⟩ := hx
  obtain ⟨hl,hu,_,hp⟩ := enter_info hn hx
  exact ⟨hl,hu,hp,hj⟩

theorem inject_short {N H t Y : ℕ} (hn : 1 ≤ N) (hy : Y ≤ N) :
    (fiber (short N H) t).card ≤ ∑ i ∈ indices H, (testset Y t i).card := by
  refine le_trans ?_ (card_biUnion_le (s := indices H) (t := testset Y t))
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ h
    obtain ⟨hh,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy'⟩ := mem_product.mp hh
    obtain ⟨hx₁,hx₂,hx₃,j,hj,b,hb⟩ := short_info hn hx
    obtain ⟨hy₁,hy₂,hy₃,k,hk,d,hd⟩ := short_info hn hy'
    change x+y=t at he
    refine mem_biUnion.mpr ⟨(j,k,b,d),by simp [indices,hj,hk],?_⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ?_,?_,?_,hx₃,?_⟩,hb⟩,?_⟩
    · dsimp;omega
    · dsimp;omega
    · dsimp;omega
    · change (2*(t-x)-1).Prime
      rwa [show t-x=y by omega]
    · change gateAt k d (t-x)
      rwa [show t-x=y by omega]
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    have h₁ : x+y=t := (mem_filter.mp hx).2
    have h₂ : u+v=t := (mem_filter.mp hu).2
    change x=u at he
    exact Prod.ext he (by dsimp;omega)

theorem bounded_short {N H t : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N)
    (ht : t ∈ targets N) :
    ((fiber (short N H) t).card:ℝ) ≤ 4*(H:ℝ)^2 *
      Four.error (large (order N)) (depth (order N)) (8*N) := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hp := Triple.depth_pow (by omega : 0 < N)
  have hd := (Nat.le_self_pow (by decide : 80 ≠ 0) (depth (order N))).trans hp
  obtain ⟨ht₁,ht₂⟩ := mem_Ioc.mp (mem_filter.mp ht).1
  have hs (i) (hi : i ∈ indices H) :
      ((testset (depth (order N)) t i).card:ℝ) ≤
        Four.error (large (order N)) (depth (order N)) (8*N) := by
    obtain ⟨j,k,b,d⟩ := i
    simp only [indices,mem_product,mem_Icc] at hi
    exact Four.candidate_bound (settings hk hh) (t := t) (j := j) (k := k)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      true b true d
  have hb := sum_le_card_nsmul (indices H) _ _ hs
  have hic : (indices H).card = 4*H^2 := by simp [indices,Nat.card_Icc];ring
  rw [nsmul_eq_mul,hic,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← Nat.cast_sum] at hb
  exact (Nat.cast_le.mpr (inject_short (by omega) hd)).trans hb
end A239428.Frequency

namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large base base_pos)
open Filter Finset
open Real (log)
open scoped Classical

noncomputable def weight (k : ℕ) : ℝ := 1 + 10 * log (large k)
theorem weight_ge (k : ℕ) : 1 ≤ weight k :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))

noncomputable def coef : ℝ := (16^2*8*2048*8*320^4) / (base 8)^4
theorem coef_pos : 0 < coef := by have := base_pos 8;unfold coef;positivity

theorem cost_short {N H : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N)
    (hc : N ≤ 16*(order N)^2*(short N H).card) :
    ((short N H).card:ℝ)^2 ≤ 8*(targets N).card*(H:ℝ)^2 *
      Four.error (large (order N)) (depth (order N)) (8*N) := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hs : short N H ⊆ population N := by
    intro x hx
    simp only [short,mem_filter] at hx
    exact enters_sub N hx.1
  have h₀ := Nat.cast_le (α := ℝ) |>.mpr (many_pairs (by omega) hs hc)
  push_cast at h₀
  have ht := sum_le_card_nsmul (targets N) _ _ (fun t ht => bounded_short hk hh ht)
  rw [nsmul_eq_mul] at ht
  linarith only [h₀,ht]

theorem squeeze {N H : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N)
    (hc : N ≤ 16*(order N)^2*(short N H).card) :
    (N:ℝ) ≤ coef * (targets N).card * (H:ℝ)^2 * weight (order N)^4 := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hp : 0 < N := by omega
  have hb := base_pos 8
  have hl := Triple.depth_log hk
  have ht : 0 < log (depth (order N)) := by
    have he : (0:ℝ) < order N := by exact_mod_cast (by omega : 0 < order N)
    linarith
  have h₀ : (N:ℝ) ≤ 16*(order N:ℝ)^2*(short N H).card := by exact_mod_cast hc
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  have h₂ := cost_short hk hh hc
  rw [Four.error,← mul_div_assoc,le_div_iff₀ (by positivity)] at h₂
  push_cast at h₂
  have h₃ := pow_le_pow_left₀ (by positivity) hl 4
  unfold coef weight
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _
    (show (0:ℝ) < N * log (depth (order N))^4 by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ (base 8)^4 * log (depth (order N))^4 by positivity),
    mul_le_mul_of_nonneg_right h₃
      (show 0 ≤ (base 8)^4 * log (depth (order N))^4 * ((short N H).card:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (320:ℝ)^4 * log (depth (order N))^4 by positivity)]
end A239428.Frequency

namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset
open Real (log)

theorem optimize {N E G F k : ℕ} (hn : 0 < N) (hk : 1 ≤ k) (he : N ≤ 8*k^2*E)
    (hg : E ≤ G) (hf : G ≤ 2*F)
    (hs : ∀ H : ℕ, H ≤ k → 2*G < H*E →
      (N:ℝ) ≤ coef*F*(H:ℝ)^2 * weight k^4) :
    (N:ℝ)^3 ≤ (32^3+48^2*coef) * (F:ℝ)^3 * (k:ℝ)^4 * weight k^4 := by
  have hp : 0 < E := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
    omega
  have hw := weight_ge k
  have hc := coef_pos
  let H := 2*G/E+1
  rcases le_or_gt H k with hh|hh
  · have ha : 2*G < H*E := by
      unfold H
      rw [mul_comm _ E]
      exact Nat.lt_mul_div_succ _ hp
    have hl : H*E ≤ 3*G := by
      unfold H
      rw [add_mul,mul_comm (2*G/E),one_mul]
      have ht := Nat.mul_div_le (2*G) E
      omega
    have hx : H*N ≤ 48*F*k^2 := by
      linarith only [Nat.mul_le_mul_left H he,Nat.mul_le_mul_right (k^2) hl,
        Nat.mul_le_mul_right (k^2) hf]
    have hu : (H:ℝ)*N ≤ 48*F*(k:ℝ)^2 := by exact_mod_cast hx
    have ht := pow_le_pow_left₀ (by positivity) hu 2
    linarith only [mul_le_mul_of_nonneg_right (hs H hh ha) (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ coef*F*weight k^4 by positivity),
      show 0 ≤ (F:ℝ)^3*(k:ℝ)^4*weight k^4 by positivity]
  · have hs : k*E ≤ 2*G := (Nat.le_div_iff_mul_le hp).mp (by unfold H at hh;omega)
    have ht : N ≤ 32*F*k := by
      linarith only [he,Nat.mul_le_mul_right k hs,Nat.mul_le_mul_right k hf]
    have hu : (N:ℝ) ≤ 32*F*(k:ℝ) := by exact_mod_cast ht
    have hm : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hw' := one_le_pow₀ hw (n := 4)
    have hx := pow_le_pow_right₀ hm (by decide : 3 ≤ 4)
    linarith only [pow_le_pow_left₀ (by positivity) hu 3,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ (F:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_left hw' (show 0 ≤ (F:ℝ)^3*(k:ℝ)^4 by positivity),
      show 0 ≤ coef*(F:ℝ)^3*(k:ℝ)^4*weight k^4 by positivity]

theorem frequency :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^3 ≤
      (32^3+48^2*coef) * ((targets N).card:ℝ)^3 * (order N:ℝ)^4 * weight (order N)^4 := by
  filter_upwards [enough,Triple.order_tends.eventually (eventually_ge_atTop 1600),
    eventually_gt_atTop 0] with N he hk hn
  apply optimize hn (by omega) he (card_le_card (enters_sub N)) (population_le hn he)
  intro H hh ha
  have hs := short_count hn (hh.trans (Nat.log_le_self _ _)) ha
  apply squeeze hk hh
  linarith only [he,Nat.mul_le_mul_left ((order N)^2) hs]
end A239428.Frequency

namespace A239428.Ramp
open OMA.S_oeis_a239428
open Finset
open scoped Classical

def endsAt (x : ℕ) := (intervalCount x).Prime ∧ ¬(intervalCount (x+1)).Prime
def deep (h x : ℕ) := ∀ i ≤ h, (intervalCount (x-i)).Prime
noncomputable def ends (m : ℕ) :=
  (ordered m).filter fun x => endsAt x ∧ endsAt (m-x)
noncomputable def thin (m h : ℕ) :=
  (ends m).filter fun x => ¬ deep h x ∨ ¬ deep h (m-x)
noncomputable def thick (m h : ℕ) :=
  (ends m).filter fun x => deep h x ∧ deep h (m-x)

theorem ends_cover (m : ℕ) : (ordered m).card ≤ (ends m).card + 2*(ordered (m+1)).card := by
  let R := Triple.reflectAt m (ordered (m+1))
  have hs : ordered m ⊆ ends m ∪ ordered (m+1) ∪ R := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
    have ht := pos_of_good h₂
    by_cases he : (intervalCount (x+1)).Prime
    · apply mem_union_right
      exact mem_image.mpr ⟨m-x,mem_ordered.mpr ⟨h₂,by rwa [show m+1-(m-x)=x+1 by omega]⟩,
        by omega⟩
    apply mem_union_left
    by_cases hh : (intervalCount (m-x+1)).Prime
    · exact mem_union_right _ (mem_ordered.mpr ⟨h₁,by rwa [show m+1-x=m-x+1 by omega]⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,⟨h₁,he⟩,h₂,hh⟩)
  have h₁ := card_le_card hs
  have h₂ := card_union_le (ends m) (ordered (m+1))
  have h₃ := card_union_le (ends m ∪ ordered (m+1)) R
  have hr : R.card ≤ (ordered (m+1)).card := card_image_le
  omega

theorem deep_gt {x h : ℕ} (hx : deep h x) : h < x := by
  have := pos_of_good (hx h le_rfl)
  omega

theorem spacing {x y h : ℕ} (hx : endsAt x) (hy : deep h y) (hl : x < y) :
    x+h < y := by
  by_contra! he
  have hh := hy (y-(x+1)) (by omega)
  rw [show y-(y-(x+1))=x+1 by omega] at hh
  exact hx.2 hh

theorem many_prior {m h d : ℕ} (hd : d ≤ h) :
    (thick m h).card * (d+1) ≤ (ordered (m-d)).card := by
  let f := fun z : ℕ × ℕ => z.1-z.2
  have hs : Set.MapsTo f ↑(thick m h ×ˢ range (d+1)) ↑(ordered (m-d)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    have hl := mem_range.mp hi
    have hu := deep_gt h₁
    have hv := deep_gt h₂
    change x-i ∈ ordered (m-d)
    apply mem_ordered.mpr
    exact ⟨h₁ i (by omega),by rw [show m-d-(x-i)=m-x-(d-i) by omega];exact h₂ _ (by omega)⟩
  have hinj : Set.InjOn f ↑(thick m h ×ˢ range (d+1)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    obtain ⟨hx,h₁,_⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂,_⟩ := mem_filter.mp hy
    have hl := mem_range.mp hi
    have hu := mem_range.mp hj
    have hv := deep_gt h₁
    change x-i = y-j at he
    rcases lt_trichotomy x y with hlt|hlt|hlt
    · have := spacing (mem_filter.mp hx).2.1 h₂ hlt
      omega
    · exact Prod.ext hlt (show i=j by omega)
    · have := spacing (mem_filter.mp hy).2.1 h₁ hlt
      omega
  have ht := card_le_card_of_injOn f hs hinj
  rwa [card_product,card_range] at ht

theorem ramp (m : ℕ) {h d : ℕ} (hd : d ≤ h) :
    (d+1)*(ordered m).card ≤ (ordered (m-d)).card +
      (d+1)*(2*(ordered (m+1)).card + (thin m h).card) := by
  have hs : ends m ⊆ thick m h ∪ thin m h := by
    intro x hx
    simp only [mem_union,thick,thin,mem_filter]
    tauto
  have hh := (card_le_card hs).trans (card_union_le ..)
  have ht := ends_cover m
  have hc : (ordered m).card ≤ (thick m h).card + (2*(ordered (m+1)).card + (thin m h).card) :=
    by omega
  linarith only [Nat.mul_le_mul_left (d+1) hc,many_prior (m := m) hd]
end A239428.Ramp

namespace A239428.Ramp
open OMA.S_oeis_a239428 A239428.Sift
open Finset
open scoped Classical

theorem criterion (h : ∀ m ≥ 1000001, ∃ d : ℕ,
    (ordered (m-d)).card + (d+1)*(4 + (thin m d).card) < (d+1)*(ordered m).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  obtain ⟨d,hd⟩ := h (n-1) (by omega)
  by_contra! ha
  have hr := ramp (n-1) (le_refl d)
  rw [Nat.sub_add_cancel (by omega)] at hr
  exact hd.not_ge (hr.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (by have := ordered_small ha;omega)) _))

abbrev Index := ℕ × Bool × Bool × Bool
def indices (h : ℕ) : Finset Index :=
  range h ×ˢ (univ : Finset (Bool × Bool × Bool))
def piece (Y m : ℕ) (i : Index) :=
  let (a,p,q,r) := i
  (Triple.candidates Y (m-a+1) (a+1) p q r).image (·+a)
def candidates (Y m h : ℕ) := (indices h).biUnion (piece Y m)

theorem candidates_bound {K Y X h m : ℕ} (s : Triple.Settings K Y X h)
    (hm : h ≤ m) (hx : m+1 < X) :
    ((candidates Y m h).card:ℝ) ≤ 8*(h:ℝ) * Triple.error K Y X := by
  have hh : ∀ i ∈ indices h, ((piece Y m i).card:ℝ) ≤ Triple.error K Y X := by
    rintro ⟨a,p,q,r⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := Triple.candidate_bound (t := m-a+1) (j := a+1)
      s (by omega) (by omega) (by omega) (by omega) (by omega) p q r
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  have hc : (indices h).card = 8*h := by simp [indices];ring
  calc
    _ ≤ ((∑ i ∈ indices h, (piece Y m i).card : ℕ):ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices h) _ _ hh
      rw [nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_ofNat] at ht
      exact ht

theorem end_gate {x : ℕ} (hx : endsAt x) : ∃ p, gateAt 0 p (x+1) := by
  have he : Edge.fall (x+1) := by simpa [Edge.fall,endsAt] using hx
  rcases event_choice ((Edge.reversal _).mpr (Or.inr he)) with hp | hp
  · exact ⟨false,hp⟩
  · exact ⟨true,hp⟩

theorem candidate_of_thin {x Y m h : ℕ} (hx : x ∈ ends m) (ht : ¬deep h x)
    (hl : Y+h < x) (hu : Y < m-x) : x ∈ candidates Y m h := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
  unfold deep at ht
  push Not at ht
  obtain ⟨i,hi,hf⟩ := ht
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := Triple.transition (by omega : x-i ≤ x)
    (fun he => hf (he.mpr h₁.1))
  obtain ⟨q,hq⟩ := end_gate h₁
  obtain ⟨r,hr⟩ := end_gate h₂
  let a := x-u
  have ha : a < h := by unfold a;omega
  have ht : m-a+1-u=m-x+1 := by unfold a;omega
  have hj : u+(a+1)=x+1 := by unfold a;omega
  refine mem_biUnion.mpr ⟨(a,p,q,r),by simp [indices,ha],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,?_⟩
  · omega
  · omega
  · omega
  · rwa [ht]
  · change gateAt 0 q (u+(a+1))
    rwa [hj]

theorem thin_count (m h Y : ℕ) :
    (thin m h).card ≤ 2*(Y+h+1) + 2*(candidates Y m h).card := by
  let B := range (Y+h+1) ∪ candidates Y m h
  let R := Triple.reflectAt m B
  have hs : thin m h ⊆ B ∪ R := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have hg := (mem_filter.mp hx).2
    have he := pos_of_good hg.2.1
    by_cases hl : x ≤ Y+h
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    by_cases hu : m-x ≤ Y+h
    · exact mem_union_right _ (mem_image.mpr
        ⟨m-x,mem_union_left _ (mem_range.mpr (by omega)),by omega⟩)
    rcases ht with h|h
    · exact mem_union_left _ (mem_union_right _ (candidate_of_thin hx h (by omega) (by omega)))
    have hy : m-x ∈ ends m := mem_filter.mpr ⟨swap (mem_filter.mp hx).1,hg.2,
      by rw [show m-(m-x)=x by omega]; exact hg.1⟩
    exact mem_union_right _ (mem_image.mpr ⟨m-x,mem_union_right _
      (candidate_of_thin hy h (by omega) (by omega)),by omega⟩)
  have hl : B.card ≤ Y+h+1+(candidates Y m h).card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_range _).le _)
  have hr : R.card ≤ B.card := card_image_le
  have ht := (card_le_card hs).trans (card_union_le ..)
  omega
end A239428.Ramp

namespace A239428.Ramp
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large order_tends depth_log base base_pos error count)
open Filter Finset
open Real (log)

theorem radius {k h : ℕ} (hh : h^4 ≤ k^3) : h ≤ k := by
  rcases Nat.eq_zero_or_pos k with he|he
  · subst k
    simpa using hh
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by omega)
  exact hh.trans (Nat.pow_le_pow_right he (by decide))

theorem coeff_small {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, h^4 ≤ k^3 →
      B * (h:ℝ) * (1+10*log (large k))^3 ≤ k := by
  filter_upwards [Triple.log_coeff (pow_pos hb 4)] with k hk
  intro h hh
  have hh' : (h:ℝ)^4 ≤ (k:ℝ)^3 := by exact_mod_cast hh
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have ht := mul_le_mul hk hh' (by positivity) (by positivity : (0:ℝ) ≤ k)
  linarith only [ht]

theorem sieve_error {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order n)^3 →
      A * (order n:ℝ)^2 * (8*(h:ℝ) *
        error (large (order n)) (depth (order n)) (4*n)) ≤ n := by
  have hb := base_pos 8
  let B := A*8*2048*4*320^3 / (base 8)^3
  have hB : 0 < B := by unfold B;positivity
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (coeff_small hB)] with n hk he
  intro h hh
  let k := order n
  have hg : B*h*(1+10*log (large k))^3 ≤ (k:ℝ) := he h hh
  unfold B at hg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < base 8^3)] at hg
  have hd := depth_log (k := k) hk
  have hk' : 0 < k := by unfold k; omega
  have hl : 0 < log (depth k) :=
    by linarith only [hd,show (0:ℝ) < k by positivity]
  have ht := pow_le_pow_left₀ (by positivity) hd 3
  change A * (k:ℝ)^2 * (8*(h:ℝ) * error (large k) (depth k) (4*n)) ≤ n
  rw [error,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hg (show 0 ≤ (k:ℝ)^2 * n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (base 8)^3 * n by positivity)
  linarith only [h₁,h₂]

theorem thin_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order m)^3 →
      A * (order m:ℝ)^2 * (4 + (thin m h).card) ≤ m := by
  filter_upwards [Triple.plain_small (by positivity : 0 < 4*A),
    sieve_error (by positivity : 0 < 4*A),order_tends.eventually (eventually_ge_atTop 1600)]
    with m hp he hk
  intro h hh
  have hd := Triple.deep_enough hk
  unfold large at hd
  have h₀ := radius hh
  have ht : (h:ℝ) ≤ depth (order m) := by exact_mod_cast (show h ≤ depth (order m) by omega)
  have hx := hp 0 (by simp)
  rw [Nat.cast_zero] at hx
  obtain ⟨s,hs⟩ := Four.canonical hk h₀
  have hu := candidates_bound s.toSettings (by omega : h ≤ m) (by omega)
  have hg := Nat.cast_le (α := ℝ) |>.mpr (thin_count m h (depth (order m)))
  push_cast at hg
  have hb : 4+((thin m h).card:ℝ) ≤
      2*(24+2*(depth (order m):ℝ)) + 2*(8*(h:ℝ) *
        error (large (order m)) (depth (order m)) (4*m)) := by
    linarith only [hg,hu,ht]
  linarith only [hx,he h hh,mul_le_mul_of_nonneg_left hb
    (show 0 ≤ A*(order m:ℝ)^2 by positivity)]

theorem before_drop {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, Four.High A m → a (m+1) ≤ 1 →
      ∀ d : ℕ, d^4 ≤ (order m)^3 →
      ((d:ℝ)+1)*count m < 2*count (m-d) := by
  filter_upwards [thin_small (by positivity : 0 < 2*A)] with m hm
  intro hh he d hd
  have hl : 0 < A*(order m:ℝ)^2 :=
    pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hh) (by unfold count; positivity)
  unfold Four.High at hh
  have hs : 2*(4+((thin m d).card:ℝ)) < count m := by
    apply lt_of_mul_lt_mul_left _ hl.le
    linarith only [hm d hd,hh]
  have hr := ramp m (le_refl d)
  have hc := ordered_small he
  have ht : (d+1)*(ordered m).card ≤ (ordered (m-d)).card +
      (d+1)*(4+(thin m d).card) :=
    hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have hv := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hv
  unfold count at *
  linarith only [hv,mul_lt_mul_of_pos_left hs (by positivity : 0 < (d:ℝ)+1)]
end A239428.Ramp

namespace A239428.Wide
open OMA.S_oeis_a239428
open A239428.Ramp (deep deep_gt)
open Finset
open scoped Classical

def endsAt (d x : ℕ) := (intervalCount x).Prime ∧ ¬(intervalCount (x+d)).Prime

noncomputable def ends (m d : ℕ) :=
  (ordered m).filter fun x => endsAt d x ∧ endsAt d (m-x)
noncomputable def thin (m d h : ℕ) :=
  (ends m d).filter fun x => ¬ deep h x ∨ ¬ deep h (m-x)
noncomputable def thick (m d h : ℕ) :=
  (ends m d).filter fun x => deep h x ∧ deep h (m-x)

theorem ends_cover (m d : ℕ) : (ordered m).card ≤ (ends m d).card + 2*(ordered (m+d)).card := by
  let R := Triple.reflectAt m (ordered (m+d))
  have hs : ordered m ⊆ ends m d ∪ ordered (m+d) ∪ R := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
    have ht := pos_of_good h₂
    by_cases he : (intervalCount (x+d)).Prime
    · apply mem_union_right
      exact mem_image.mpr ⟨m-x,mem_ordered.mpr ⟨h₂,by rwa [show m+d-(m-x)=x+d by omega]⟩,
        by omega⟩
    apply mem_union_left
    by_cases hh : (intervalCount (m-x+d)).Prime
    · exact mem_union_right _ (mem_ordered.mpr ⟨h₁,by rwa [show m+d-x=m-x+d by omega]⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,⟨h₁,he⟩,h₂,hh⟩)
  have h₁ := card_le_card hs
  have h₂ := card_union_le (ends m d) (ordered (m+d))
  have h₃ := card_union_le (ends m d ∪ ordered (m+d)) R
  have hr : R.card ≤ (ordered (m+d)).card := card_image_le
  omega

theorem no_collision {x y d r h i j : ℕ} (hd : 0 < d) (hr : r*d ≤ h)
    (hx : endsAt d x) (hx' : deep h x) (hy : deep h y)
    (hi : i ≤ r) (hj : j ≤ r) (he : x-i*d = y-j*d) (hlt : x < y) : False := by
  have h₁ := (Nat.mul_le_mul_right d hi).trans hr
  have h₂ := (Nat.mul_le_mul_right d hj).trans hr
  have hxg := deep_gt hx'
  have hyg := deep_gt hy
  have hg : i < j := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have hh := Nat.mul_le_mul_right d (show i+1 ≤ j by omega)
  rw [add_mul,one_mul] at hh
  have ht := hy (y-(x+d)) (by omega)
  rw [show y-(y-(x+d))=x+d by omega] at ht
  exact hx.2 ht

theorem many_prior {m d h r : ℕ} (hd : 0 < d) (hr : r*d ≤ h) :
    (thick m d h).card * (r+1) ≤ (ordered (m-r*d)).card := by
  let f := fun z : ℕ × ℕ => z.1-z.2*d
  have hs : Set.MapsTo f ↑(thick m d h ×ˢ range (r+1)) ↑(ordered (m-r*d)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    have hl := mem_range.mp hi
    have hu := deep_gt h₁
    have hv := deep_gt h₂
    have hm := Nat.mul_le_mul_right d (show i ≤ r by omega)
    change x-i*d ∈ ordered (m-r*d)
    apply mem_ordered.mpr
    refine ⟨h₁ (i*d) (by omega),?_⟩
    rw [show m-r*d-(x-i*d)=m-x-(r*d-i*d) by omega]
    exact h₂ _ (by omega)
  have hinj : Set.InjOn f ↑(thick m d h ×ˢ range (r+1)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    obtain ⟨hx,h₁,_⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂,_⟩ := mem_filter.mp hy
    have hl : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    have hu : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    have hv := deep_gt h₁
    change x-i*d = y-j*d at he
    rcases lt_trichotomy x y with hlt|hlt|hlt
    · exact False.elim (no_collision hd hr (mem_filter.mp hx).2.1 h₁ h₂ hl hu he hlt)
    · have hi' := Nat.mul_le_mul_right d hl
      have hj' := Nat.mul_le_mul_right d hu
      exact Prod.ext hlt (Nat.eq_of_mul_eq_mul_right hd (show i*d=j*d by omega))
    · exact False.elim (no_collision hd hr (mem_filter.mp hy).2.1 h₂ h₁ hu hl he.symm hlt)
  have ht := card_le_card_of_injOn f hs hinj
  rwa [card_product,card_range] at ht

theorem ramp (m : ℕ) {h d r : ℕ} (hd : 0 < d) (hr : r*d ≤ h) :
    (r+1)*(ordered m).card ≤ (ordered (m-r*d)).card +
      (r+1)*(2*(ordered (m+d)).card + (thin m d h).card) := by
  have hs : ends m d ⊆ thick m d h ∪ thin m d h := by
    intro x hx
    simp only [mem_union,thick,thin,mem_filter]
    tauto
  have hh := (card_le_card hs).trans (card_union_le ..)
  have ht := ends_cover m d
  have hc : (ordered m).card ≤
      (thick m d h).card + (2*(ordered (m+d)).card + (thin m d h).card) := by omega
  linarith only [Nat.mul_le_mul_left (r+1) hc,many_prior (m := m) hd hr]
end A239428.Wide

namespace A239428.Wide
open OMA.S_oeis_a239428
open A239428.Ramp (deep)
open Finset
open scoped Classical

def indices (d h : ℕ) : Finset Triple.Index :=
  range h ×ˢ range d ×ˢ range d ×ˢ (univ : Finset (Bool × Bool × Bool))
def candidates (Y m d h : ℕ) := (indices d h).biUnion (Triple.piece Y m)

theorem candidates_bound {K Y X h m d : ℕ} (s : Triple.Settings K Y X h)
    (hm : h ≤ m) (hd : d ≤ h) (hx : m+h < X) :
    ((candidates Y m d h).card:ℝ) ≤ 8*(h:ℝ)*d^2 * Triple.error K Y X := by
  have hh : ∀ i ∈ indices d h, ((Triple.piece Y m i).card:ℝ) ≤ Triple.error K Y X := by
    rintro ⟨a,b,c,p,q,r⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := Triple.candidate_bound (t := m-a+(c+1)) (j := a+(b+1))
      s (by omega) (by omega) (by omega) (by omega) (by omega) p q r
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  have hc : (indices d h).card = 8*h*d^2 := by simp [indices];ring
  calc
    _ ≤ ((∑ i ∈ indices d h, (Triple.piece Y m i).card : ℕ):ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices d h) _ _ hh
      rw [nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
      exact ht

theorem candidate_of_thin {x Y m d h : ℕ} (hx : x ∈ ends m d) (ht : ¬deep h x)
    (hl : Y+h < x) (hu : Y < m-x) : x ∈ candidates Y m d h := by
  obtain ⟨_,⟨h₁,h₂⟩,h₃,h₄⟩ := mem_filter.mp hx
  unfold deep at ht
  push Not at ht
  obtain ⟨i,hi,hf⟩ := ht
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := Triple.transition (by omega : x-i ≤ x)
    (fun he => hf (he.mpr h₁))
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := Triple.transition (by omega : x ≤ x+d) (by tauto)
  obtain ⟨w,hw₁,hw₂,r,hr⟩ := Triple.transition (by omega : m-x ≤ m-x+d) (by tauto)
  let a := x-u
  let b := v-x-1
  let c := w-(m-x)-1
  have ha : a < h := by unfold a;omega
  have hb : b < d := by unfold b;omega
  have hc : c < d := by unfold c;omega
  have ht : m-a+(c+1)-u=w := by unfold a c;omega
  have hj : u+(a+(b+1))=v := by unfold a b;omega
  refine mem_biUnion.mpr ⟨(a,b,c,p,q,r),by simp [indices,ha,hb,hc],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,?_⟩
  · omega
  · omega
  · omega
  · rwa [ht]
  · change Sift.gateAt 0 q (u+(a+(b+1)))
    rwa [hj]

theorem thin_count (m d h Y : ℕ) :
    (thin m d h).card ≤ 2*(Y+h+1) + 2*(candidates Y m d h).card := by
  let B := range (Y+h+1) ∪ candidates Y m d h
  let R := Triple.reflectAt m B
  have hs : thin m d h ⊆ B ∪ R := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have hg := (mem_filter.mp hx).2
    have he := pos_of_good hg.2.1
    by_cases hl : x ≤ Y+h
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    by_cases hu : m-x ≤ Y+h
    · exact mem_union_right _ (mem_image.mpr
        ⟨m-x,mem_union_left _ (mem_range.mpr (by omega)),by omega⟩)
    rcases ht with h|h
    · exact mem_union_left _ (mem_union_right _ (candidate_of_thin hx h (by omega) (by omega)))
    have hy : m-x ∈ ends m d := mem_filter.mpr ⟨swap (mem_filter.mp hx).1,hg.2,
      by rw [show m-(m-x)=x by omega]; exact hg.1⟩
    exact mem_union_right _ (mem_image.mpr ⟨m-x,mem_union_right _
      (candidate_of_thin hy h (by omega) (by omega)),by omega⟩)
  have hl : B.card ≤ Y+h+1+(candidates Y m d h).card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_range _).le _)
  have hr : R.card ≤ B.card := card_image_le
  have ht := (card_le_card hs).trans (card_union_le ..)
  omega
end A239428.Wide

namespace A239428.Wide
open OMA.S_oeis_a239428
open Triple (order depth large order_tends error count)
open Filter Finset

theorem thin_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, ∀ d h : ℕ, 1 ≤ d → d ≤ h → (h*d^2)^4 ≤ (order m)^3 →
      A * (order m:ℝ)^2 * (4 + (thin m d h).card) ≤ m := by
  filter_upwards [Triple.plain_small (by positivity : 0 < 4*A),
    Ramp.sieve_error (by positivity : 0 < 4*A),
    order_tends.eventually (eventually_ge_atTop 1600)] with m hp he hk
  intro d h hd hl hh
  have hd' := Triple.deep_enough hk
  unfold large at hd'
  have hg := Ramp.radius hh
  have h₀ : h ≤ order m :=
    le_trans (Nat.le_mul_of_pos_right h (by positivity : 0 < d^2)) hg
  have ht : (h:ℝ) ≤ depth (order m) := by exact_mod_cast (show h ≤ depth (order m) by omega)
  have hx := hp 0 (by simp)
  rw [Nat.cast_zero] at hx
  obtain ⟨s,hs⟩ := Four.canonical hk h₀
  have hu := candidates_bound s.toSettings (by omega : h ≤ m) hl (by omega)
  have hi := Nat.cast_le (α := ℝ) |>.mpr (thin_count m d h (depth (order m)))
  push_cast at hi
  have hb : 4+((thin m d h).card:ℝ) ≤
      2*(24+2*(depth (order m):ℝ)) + 2*(8*(h:ℝ)*d^2 *
        error (large (order m)) (depth (order m)) (4*m)) := by
    linarith only [hi,hu,ht]
  have he' := he _ hh
  push_cast at he'
  linarith only [hx,he',mul_le_mul_of_nonneg_left hb
    (show 0 ≤ A*(order m:ℝ)^2 by positivity)]

theorem before_drop {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, Four.High A m → ∀ d r : ℕ, 1 ≤ d → 1 ≤ r →
      (r*d^3)^4 ≤ (order m)^3 → a (m+d) ≤ 1 →
      ((r:ℝ)+1)*count m < 2*count (m-r*d) := by
  filter_upwards [thin_small (by positivity : 0 < 2*A)] with m hm
  intro hh d r hd hr hw he
  have hl : 0 < A*(order m:ℝ)^2 :=
    pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hh) (by unfold count; positivity)
  unfold Four.High at hh
  have hs : 2*(4+((thin m d (r*d)).card:ℝ)) < count m := by
    apply lt_of_mul_lt_mul_left _ hl.le
    have hv := hm d (r*d) hd (Nat.le_mul_of_pos_left _ hr)
      (by rwa [show r*d*d^2=r*d^3 by ring])
    linarith only [hv,hh]
  have hv := ramp m hd (le_refl (r*d))
  have hc := ordered_small he
  have ht : (r+1)*(ordered m).card ≤ (ordered (m-r*d)).card +
      (r+1)*(4+(thin m d (r*d)).card) :=
    hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have hg := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hg
  unfold count at *
  linarith only [hg,mul_lt_mul_of_pos_left hs (by positivity : 0 < (r:ℝ)+1)]
end A239428.Wide

namespace A239428.Wide
open OMA.S_oeis_a239428
open Triple (order order_tends count)
open Filter Finset

theorem choose_r {L k d : ℕ} (hl : 0 < L) (hk : 1 ≤ k) (hb : L^8 ≤ k)
    (hd : d^16 ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ L*k < (r+1)^2 ∧ (r*d^3)^4 ≤ k^3 := by
  let r := Nat.sqrt (L*k)
  have hr : 1 ≤ r := Nat.le_sqrt.mpr (by rw [one_mul]; exact Nat.mul_pos hl hk)
  refine ⟨r,hr,Nat.lt_succ_sqrt' (L*k),?_⟩
  have hx : L^2*d^12 ≤ k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ = L^8*(d^16)^3 := by ring
      _ ≤ k*k^3 := Nat.mul_le_mul hb (Nat.pow_le_pow_left hd 3)
      _ = k^4 := by ring
  have h := Nat.sqrt_le' (L*k)
  change r^2 ≤ L*k at h
  calc
    _ = (r^2)^2*d^12 := by ring
    _ ≤ (L*k)^2*d^12 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = k^2*(L^2*d^12) := by ring
    _ ≤ k^2*k := Nat.mul_le_mul_left _ hx
    _ = k^3 := by ring

theorem half_order {m t : ℕ} (hk : 1600 ≤ order m) (ht : m ≤ 2*t) :
    order m ≤ 2*order t := by
  have := Nat.log_le_self 2 m
  change order m ≤ m at this
  have hh := Nat.log_mono_right (b := 2) ht
  rw [mul_comm 2 t,Nat.log_mul_base (by decide) (by omega)] at hh
  change order m ≤ order t + 1 at hh
  omega

def Peak (B : ℝ) (t : ℕ) := B * (t:ℝ)^2 < count t ^ 2 * (order t:ℝ)^3

theorem peak_of_growth {A B : ℝ} {L m r t : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hL : 32*A^2*B < L) (hm : Four.High A m) (hk : 1600 ≤ order m)
    (hl : L*order m < (r+1)^2) (ht : m ≤ 2*t) (ht' : t ≤ m)
    (hg : ((r:ℝ)+1)*count m < 2*count t) : Peak B t := by
  have h₀ : (0:ℝ) < order m := by exact_mod_cast (by omega : 0 < order m)
  have ho : order m ≤ m := Nat.log_le_self _ _
  have h₁ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h₂ : (order m:ℝ) ≤ 2*order t := by exact_mod_cast half_order hk ht
  have h₃ : (L:ℝ)*order m < ((r:ℝ)+1)^2 := by exact_mod_cast hl
  have h₄ : (t:ℝ) ≤ m := by exact_mod_cast ht'
  have hv : 32*A^2*B*order m < ((r:ℝ)+1)^2 :=
    lt_trans (mul_lt_mul_of_pos_right hL h₀) h₃
  have h₅ : 32*A^2*B*order m*(t:ℝ)^2 <
      ((r:ℝ)+1)^2*(A*(order m:ℝ)^2*count m)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₄ 2) (by positivity))
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right hv (by positivity : 0 < (m:ℝ)^2))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le (le_of_lt hm) 2) (by positivity)))
  have hc : 0 ≤ count m := Nat.cast_nonneg _
  have hx := pow_le_pow_left₀ (by positivity) hg.le 2
  have hy := pow_le_pow_left₀ h₀.le h₂ 3
  unfold Peak
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 32*A^2*(order m:ℝ) by positivity)
  linarith only [h₅,mul_le_mul_of_nonneg_right hx
    (show 0 ≤ A^2*(order m:ℝ)^4 by positivity),mul_le_mul_of_nonneg_right hy
    (show 0 ≤ A^2*(order m:ℝ)*(count t)^2 by positivity)]
end A239428.Wide

namespace A239428.Wide
open OMA.S_oeis_a239428
open Triple (order order_tends count)
open Filter Finset

theorem near_or_peak {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ m : ℕ in atTop, Four.High A m →
      ∀ d : ℕ, 0 < d → d^16 ≤ order m → a (m+d) ≤ 1 →
        ∃ t, t ≤ m ∧ m ≤ t+order m ∧ m ≤ 2*t ∧ Peak B t := by
  obtain ⟨L,hL⟩ := exists_nat_gt (32*A^2*B)
  have hl : 0 < L := by exact_mod_cast (lt_trans (by positivity) hL : (0:ℝ) < L)
  filter_upwards [before_drop ha,order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (eventually_ge_atTop (L^8))] with m hv hk hh
  intro hm d hd he hc
  obtain ⟨r,hr,h₁,h₂⟩ := choose_r hl (by omega) hh he
  have h₃ := hv hm d r hd hr h₂ hc
  have h₄ := Ramp.radius h₂
  have h₅ : r*d ≤ order m := (Nat.mul_le_mul_left r
    (Nat.le_self_pow (by decide : 3 ≠ 0) d)).trans h₄
  have h₆ := (Four.canonical (h := order m) hk le_rfl).2
  exact ⟨m-r*d,by omega,by omega,by omega,peak_of_growth ha hb hL hm hk h₁
    (by omega) (by omega) h₃⟩

theorem sparse_or_peak {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 →
      (∀ d : ℕ, 1 ≤ d → d^16 ≤ order (n-d) → ¬Four.High A (n-d)) ∨
        ∃ t, t ≤ n ∧ n ≤ t+2*order n ∧ n ≤ 4*t ∧ Peak B t := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (near_or_peak ha hb)
  filter_upwards [eventually_ge_atTop (2*M),eventually_gt_atTop 0] with n hn hn'
  intro hc
  by_cases h : ∀ d : ℕ, 1 ≤ d → d^16 ≤ order (n-d) → ¬Four.High A (n-d)
  · exact Or.inl h
  push Not at h
  obtain ⟨d,hd,he,hf⟩ := h
  have h₀ := (Nat.le_self_pow (by decide : 16 ≠ 0) d).trans he
  have h₁ : order (n-d) ≤ n-d := Nat.log_le_self _ _
  have h₂ : order (n-d) ≤ order n := Nat.log_mono_right (by omega)
  obtain ⟨t,ht,hu,hv,hp⟩ := hM (n-d) (by omega) hf d hd he
    (by rwa [Nat.sub_add_cancel (by omega)])
  exact Or.inr ⟨t,by omega,by omega,by omega,hp⟩

theorem eventually_good {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hs : ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, 1 ≤ d ∧ d^16 ≤ order (n-d) ∧ Four.High A (n-d))
    (hu : ∀ᶠ t : ℕ in atTop, count t ^ 2 * (order t:ℝ)^3 ≤ B * (t:ℝ)^2) :
    ∀ᶠ n : ℕ in atTop, 1 < a n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hu
  filter_upwards [hs,sparse_or_peak ha hb,eventually_ge_atTop (4*M)] with n hs hd hn
  by_contra! hc
  obtain ⟨d,h₁,h₂,h₃⟩ := hs
  rcases hd hc with h|⟨t,_,_,ht,hp⟩
  · exact h d h₁ h₂ h₃
  · exact (hM t (by omega)).not_gt hp
end A239428.Wide

namespace A239428.Translates
open Finset

def retain (T : Finset ℕ) (R : ℕ → Finset ℕ) (x : ℕ) := T.filter (fun t => x ∈ R t)

theorem incident (D T : Finset ℕ) (R : ℕ → Finset ℕ) :
    ∑ x ∈ D, (retain T R x).card = ∑ t ∈ T, (R t ∩ D).card := by
  simp only [retain,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]

theorem select_one {T U E : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card^2 ≤ 4*F*(R t).card ∧ 2*s ≤ (R t).card)
    (hu : U.card < s) (hs : s ≤ E.card) (he : 0 < E.card) :
    ∃ x ∈ E \ U, E.card*T.card ≤ 8*F*(retain T R x).card := by
  let D := E \ U
  have hd : D.Nonempty := by
    apply card_pos.mp
    have := le_card_sdiff U E
    unfold D
    omega
  have h₁ (t) (ht : t ∈ T) : E.card^2 ≤ 8*F*(R t ∩ D).card := by
    obtain ⟨hr,hh,hh'⟩ := hh t ht
    have h₂ : R t \ U ⊆ R t ∩ D := by
      intro i hi
      obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
      exact mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨hr hi,h'⟩⟩
    have h₃ := (le_card_sdiff U (R t)).trans (card_le_card h₂)
    have h₄ : (R t).card ≤ 2*(R t ∩ D).card := by omega
    linarith only [hh,Nat.mul_le_mul_left F h₄]
  obtain ⟨x,hx,hm⟩ := exists_max_image D (fun i => (retain T R i).card) hd
  have ht := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,← mul_sum,← incident] at ht
  have hv := sum_le_card_nsmul D _ _ hm
  rw [smul_eq_mul] at hv
  have ha := hv.trans (Nat.mul_le_mul_right _ (show D.card ≤ E.card from card_le_card sdiff_subset))
  refine ⟨x,hx,Nat.le_of_mul_le_mul_left ?_ he⟩
  linarith only [ht,Nat.mul_le_mul_left (8*F) ha]

theorem common {T E : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card^2 ≤ 4*F*(R t).card ∧ 2*s ≤ (R t).card)
    (hs : s ≤ E.card) (he : 0 < E.card) (j : ℕ) (hj : j ≤ s) :
    ∃ U ⊆ E, U.card = j ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      E.card^j*T.card ≤ (8*F)^j * V.card := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,T,Subset.rfl,fun _ _ => empty_subset _,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hc,V,hv,ha,hb⟩ := ih (by omega)
    obtain ⟨x,hx,ht⟩ := select_one (T := V) (R := R) (fun t h => hh t (hv h))
      (by omega : U.card < s) hs he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hx',hc],
      retain V R x,(filter_subset ..).trans hv,?_,?_⟩
    · intro t h
      obtain ⟨ht,h'⟩ := mem_filter.mp h
      exact insert_subset h' (ha t ht)
    · rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left E.card hb,Nat.mul_le_mul_left ((8*F)^j) ht]
end A239428.Translates

namespace A239428.Translates
open A239428.Frequency A239428.Sift
open Finset

theorem prune {T E : Finset ℕ} {s : ℕ} {R : ℕ → Finset ℕ}
    (hr : ∀ t ∈ T, R t ⊆ E)
    (hm : E.card^2 ≤ 2*∑ t ∈ T, (R t).card)
    (hs : 8*T.card*s ≤ E.card^2) (he : 0 < E.card) :
    ∃ V ⊆ T, E.card ≤ 4*V.card ∧
      ∀ t ∈ V, R t ⊆ E ∧ E.card^2 ≤ 4*T.card*(R t).card ∧ 2*s ≤ (R t).card := by
  let V := T.filter fun t => E.card^2 ≤ 4*T.card*(R t).card
  have h₀ : 0 < T.card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_empty,mul_zero] at hm
    exact (by positivity : 0 < E.card^2).not_ge hm
  have hh (t) (ht : t ∈ T) :
      4*T.card*(R t).card ≤ (if E.card^2 ≤ 4*T.card*(R t).card then
        4*T.card*E.card else 0) + E.card^2 := by
    split
    · exact le_add_right (Nat.mul_le_mul_left _ (card_le_card (hr _ ht)))
    · omega
  have hg := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hg
  change _ ≤ V.card*(4*T.card*E.card)+T.card*E.card^2 at hg
  refine ⟨V,filter_subset ..,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card*E.card by positivity)
    linarith only [hg,Nat.mul_le_mul_left (2*T.card) hm]
  intro t ht
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  refine ⟨hr t ht,hc,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*T.card by positivity)
  linarith only [hs,hc]

theorem select {T E : Finset ℕ} {s : ℕ} {R : ℕ → Finset ℕ}
    (hr : ∀ t ∈ T, R t ⊆ E)
    (hm : E.card^2 ≤ 2*∑ t ∈ T, (R t).card)
    (hs : 8*T.card*s ≤ E.card^2) (he : 0 < E.card) :
    ∃ U ⊆ E, U.card = s ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      E.card^(s+1) ≤ 4*(8*T.card)^s * V.card := by
  obtain ⟨L,hl,hc,hh⟩ := prune hr hm hs he
  have hs' : s ≤ E.card := by
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨h,_,h'⟩ := hh t ht
    have := card_le_card h
    omega
  obtain ⟨U,hu,h₀,V,hv,ha,hb⟩ := common hh hs' he s le_rfl
  refine ⟨U,hu,h₀,V,hv.trans hl,ha,?_⟩
  rw [pow_succ]
  linarith only [hb,Nat.mul_le_mul_left (E.card^s) hc]

theorem fiber_image (E : Finset ℕ) (t : ℕ) :
    ((fiber E t).image Prod.fst).card = (fiber E t).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
  have h₁ : x+y=t := (mem_filter.mp hx).2
  have h₂ : u+v=t := (mem_filter.mp hu).2
  change x=u at he
  exact Prod.ext he (by dsimp;omega)

theorem entrances {N s : ℕ} (hn : 0 < N)
    (hc : N ≤ 8*(Triple.order N)^2*(enters N).card)
    (hs : 8*(targets N).card*s ≤ (enters N).card^2) :
    ∃ U ⊆ enters N, U.card = s ∧ ∃ V ⊆ targets N,
      (∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) ∧
      (enters N).card^(s+1) ≤ 4*(8*(targets N).card)^s * V.card := by
  let E := enters N
  let R := fun t => (fiber E t).image Prod.fst
  have hr (t) (_ : t ∈ targets N) : R t ⊆ E := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  have hm : E.card^2 ≤ 2*∑ t ∈ targets N, (R t).card := by
    simp only [R,fiber_image]
    exact many_pairs hn (enters_sub _) (by linarith only [hc,hn])
  have he : 0 < E.card := by
    by_contra! h
    change (enters N).card ≤ 0 at h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hc
    omega
  obtain ⟨U,hu,h₀,V,hv,ha,hb⟩ := select hr hm hs he
  refine ⟨U,hu,h₀,V,hv,?_,hb⟩
  intro t ht x hx
  obtain ⟨⟨u,v⟩,hz,he⟩ := mem_image.mp (ha t ht hx)
  have h₁ : u+v=t := (mem_filter.mp hz).2
  change u=x at he
  rw [show t-x=v by omega]
  exact (mem_product.mp (mem_filter.mp hz).1).2
end A239428.Translates

namespace A239428.Translates
open A239428.Sift
open Triple (unitFactor base unit_pos base_pos)
open Finset
open Real (log)

noncomputable def v (s p : ℕ) := (s:ℝ)/((p:ℝ)-s)

theorem v_bounds {s p : ℕ} (hs : 1 ≤ s) (hp : 2*s < p) :
    0 < v s p ∧ v s p ≤ 1 := by
  have h : 2*(s:ℝ) < p := by exact_mod_cast hp
  have h' : (0:ℝ) < s := by exact_mod_cast hs
  unfold v
  exact ⟨div_pos h' (by linarith),
    (div_le_one (by linarith : (0:ℝ) < p-s)).mpr (by linarith)⟩

theorem bernoulli {s p : ℕ} (hp : 2*s < p) :
    1 ≤ (1+v s p) * unitFactor p ^ s := by
  have h : 2*(s:ℝ) < p := by exact_mod_cast hp
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h₀ : (0:ℝ) < p-s := by linarith
  have hu := inv_le_one_of_one_le₀ hp'
  have hh : 1-(s:ℝ)/p ≤ unitFactor p ^ s := by
    simpa [unitFactor,sub_eq_add_neg,div_eq_mul_inv] using
      one_add_mul_le_pow (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith) s
  have he : (1+v s p)*(1-(s:ℝ)/p)=1 := by
    unfold v
    have : (0:ℝ)<p := by linarith
    field_simp
    ring
  have hv : 0 ≤ v s p := by unfold v; positivity
  exact he.ge.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem euler {K Y s : ℕ} {P : Finset ℕ} (_hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : 1 ≤ s) (hd : 2*s ≤ K) (hP : P ⊆ primes K Y)
    (hc : 1/2 ≤ ∏ p ∈ primes K Y \ P, unitFactor p) :
    (base K * log Y)^s ≤ 2^s * ∏ p ∈ P, (1+v s p) := by
  have hp (p) (h : p ∈ P) : 2*s < p := hd.trans_lt (prime_info.mp (hP h)).2.1
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v s p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v_bounds hs (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v s p)) * (∏ p ∈ P, unitFactor p)^s := by
    rw [← prod_pow,← prod_mul_distrib]
    exact one_le_prod fun p h => bernoulli (hp p h)
  have h₂ := hc
  have h₃ := Triple.base_log Y (by omega)
  have ht : base Y = (∏ p ∈ primes K Y \ P, unitFactor p) *
      (∏ p ∈ P, unitFactor p) * base K := by
    rw [prod_sdiff hP]
    exact (prod_sdiff (Nat.primesLE_mono hy) (f := unitFactor)).symm
  have hu := base_pos K
  have hv : 0 ≤ ∏ p ∈ P, unitFactor p :=
    prod_nonneg fun _ h => (unit_pos (prime_info.mp (hP h)).1).le
  have hl := Real.log_natCast_nonneg Y
  have he : (base K * log Y) * (∏ p ∈ P, unitFactor p) ≤ 2 := by
    rw [ht] at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (∏ p ∈ P, unitFactor p) * base K * log Y by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) he s
  rw [mul_pow (base K * _)] at hh
  linarith only [mul_le_mul_of_nonneg_left hh h₀,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (base K * log Y)^s by positivity)]
end A239428.Translates

namespace A239428.Translates
open A239428.Sift
open Triple (unitFactor base unit_pos base_pos)
open Finset
open Real (log)

theorem keep {K Y s : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : 1 ≤ s) (hd : 2*s ≤ K) (hP : P ⊆ primes K Y) :
    (∏ p ∈ P, (1+v s p)) ≤ 2 * total (v s) P (Y^s) := by
  let F := ∏ p ∈ P, (1+v s p)
  have hp (p) (h : p ∈ P) : 2*s < p := hd.trans_lt (prime_info.mp (hP h)).2.1
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (v_bounds hs (hp p h)).1.le
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 10 * s * log Y * F ≤
      (∑ D ∈ P.powerset, mass (v s) D * log (modulus D)) +
        10 * s * log Y * total (v s) P (Y^s) := by
    have hh : F = ∑ D ∈ P.powerset, mass (v s) D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hD
    have hn : 0 ≤ mass (v s) D := prod_nonneg fun p h =>
      (v_bounds hs (hp p (mem_powerset.mp hD h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑((Y^s)^10 : ℕ):ℝ) by positivity)
        (show (↑((Y^s)^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum (v s) P (fun p h => ⟨(v_bounds hs (hp p h)).1,
    by have := (prime_info.mp (hP h)).2.1;omega⟩)] at hv
  have hc : (∑ p ∈ P, (v s p / (1+v s p)) * log p) ≤ 5*s*log Y := by
    calc
      _ = ∑ p ∈ P, s*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : 2*(s:ℝ) < p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-s := by linarith
        have hp' : (0:ℝ)<p := by linarith
        unfold v
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hP.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) s),
          show 0 ≤ (s:ℝ)*log Y by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)*log Y by positivity)
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem general_bound {K Y s X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : 1 ≤ s) (hd : 2*s ≤ K) (hP : P ⊆ primes K Y)
    (hc : 1/2 ≤ ∏ p ∈ primes K Y \ P, unitFactor p)
    (hx : (Y^s)^40 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + s ≤ p) :
    A.card * (base 8 * log Y)^s ≤ 4*X * (8*(1+10*log K))^s := by
  have hp (p) (h : p ∈ P) : 2*s < p := hd.trans_lt (prime_info.mp (hP h)).2.1
  have ht : Tests (v s) P (test (v s) A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hP h)).1) (fun _ h => v_bounds hs (hp _ h))
    intro p h
    apply cost_aux (v_bounds hs (hp p h)).1 (by have := ha p h;omega)
    have hl : 2*(s:ℝ)<p := by exact_mod_cast hp p h
    have hu : ((support A p).card:ℝ)+s ≤ p := by exact_mod_cast ha p h
    rw [v,div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-s)]
    nlinarith
  have he := sieve_bound ht (Nat.one_le_pow s Y (by omega))
    hx hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  have hw := euler hk hy hs hd hP hc
  have hm := keep hk hy hs hd hP
  have h₀ := Real.log_natCast_nonneg K
  have h₁ := Real.log_natCast_nonneg Y
  have h₂ := base_pos 8
  calc
    _ ≤ A.card * (4*(1+10*log K) * (base K * log Y))^s := by
      rw [← mul_assoc (4 * _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (Triple.base_lower hk) h₁) _) (by positivity)
    _ = (4*(1+10*log K))^s * (A.card * (base K * log Y)^s) := by rw [mul_pow (4*_)]; ring
    _ ≤ (4*(1+10*log K))^s * (2^s * (4*X)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := hw.trans (mul_le_mul_of_nonneg_left hm (by positivity))
      linarith only [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2^s by positivity),
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) A.card)]
    _ = _ := by
      rw [← mul_assoc,← mul_pow,show 4*(1+10*log K)*2=8*(1+10*log K) by ring,mul_comm]
end A239428.Translates

namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (base)
open Finset
open Real (log)

def divisors (U : Finset ℕ) :=
  (U ×ˢ U).biUnion (fun z => (z.1-z.2).primeFactors)

theorem divisor_bound {N : ℕ} {U : Finset ℕ} (hn : 1 ≤ N) (hu : U ⊆ enters N) :
    (divisors U).card ≤ U.card^2 * Nat.log 2 (2*N) := by
  have hh (z) (h : z ∈ U ×ˢ U) : (z.1-z.2).primeFactors.card ≤ Nat.log 2 (2*N) := by
    have he := (enter_info hn (hu (mem_product.mp h).1)).2.1
    rcases Nat.eq_zero_or_pos (z.1-z.2) with hz|hz
    · simp [hz]
    exact (primes_card_log hz).trans (Nat.log_mono_right (by omega))
  have ht := sum_le_card_nsmul (U ×ˢ U) _ _ hh
  rw [smul_eq_mul,card_product,← sq] at ht
  exact le_trans card_biUnion_le ht

theorem residue_inj {U : Finset ℕ} {p : ℕ} (hp : p.Prime) (hu : p ∉ divisors U) :
    Set.InjOn (fun i : ℕ => (i+(p+1)/2)%p) ↑U := by
  have aux (x y : ℕ) (hx : x ∈ U) (hy : y ∈ U) (hlt : x < y)
      (he : x ≡ y [MOD p]) : False :=
    hu (mem_biUnion.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,
      Nat.mem_primeFactors.mpr ⟨hp,(Nat.modEq_iff_dvd' hlt.le).mp he,
        (by dsimp;omega)⟩⟩)
  intro x hx y hy he
  have ht : x ≡ y [MOD p] :=
    Nat.ModEq.add_right_cancel' ((p+1)/2) (show x+(p+1)/2 ≡ y+(p+1)/2 [MOD p] from he)
  rcases lt_trichotomy x y with h|h|h
  · exact (aux _ _ hx hy h ht).elim
  · exact h
  · exact (aux _ _ hy hx h ht.symm).elim

theorem classes {N K Y p : ℕ} {U V : Finset ℕ}
    (hk : 8 ≤ K) (hy : Y ≤ N) (hp : p ∈ primes K Y) (hc : p ∉ divisors U)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    (support V p).card + U.card ≤ p := by
  obtain ⟨hp',hl,hu⟩ := prime_info.mp hp
  let R := U.image (fun i => (i+(p+1)/2)%p)
  have hr : R.card = U.card := Finset.card_image_of_injOn (residue_inj hp' hc)
  have hd : Disjoint (support V p) R := by
    rw [disjoint_left]
    intro a ha he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,hx'⟩ := mem_image.mp he
    obtain ⟨ht',_,_,hg⟩ := enter_info (by omega) (h t ht x hx)
    have hm : x+(p+1)/2 ≡ x+(t-x) [MOD p] := by
      rw [Nat.add_sub_of_le (by omega)]
      exact hx'
    have hn := (Nat.ModEq.add_left_cancel' _ hm).symm
    exact no_root hp' (by omega) (by omega : p < t-x) hg
      ((show (t-x)%p = (p+1)/2%p from hn).trans (Nat.mod_eq_of_lt (by omega)))
  have hs : support V p ∪ R ⊆ range p := by
    intro i hi
    rcases mem_union.mp hi with h|h <;> obtain ⟨x,_,rfl⟩ := mem_image.mp h <;>
      exact mem_range.mpr (Nat.mod_lt _ hp'.pos)
  have hh := card_le_card hs
  rwa [card_union_of_disjoint hd,hr,card_range] at hh

theorem intersections_of {K Y N : ℕ} {U V : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hy' : Y ≤ N) (hs : 1 ≤ U.card) (hd : 2*U.card ≤ K)
    (hc : ∀ D ⊆ primes K Y, D ⊆ divisors U → 1/2 ≤ ∏ p ∈ D, Triple.unitFactor p)
    (hx : (Y^U.card)^40 ≤ 8*N) (hv : V ⊆ targets N)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (base 8 * log Y)^U.card ≤
      32*N * (8*(1+10*log K))^U.card := by
  let P := primes K Y \ divisors U
  have hp : P ⊆ primes K Y := sdiff_subset
  have hs' : primes K Y \ P ⊆ divisors U := by
    intro i hi
    obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
    by_contra hc
    exact h' (mem_sdiff.mpr ⟨hi,hc⟩)
  have hr := hc _ sdiff_subset hs'
  have hl : V ⊆ range (8*N) := by
    intro t ht
    have := mem_Ioc.mp (mem_filter.mp (hv ht)).1
    exact mem_range.mpr (by omega)
  have hh := general_bound hk hy hs hd hp hr hx hl
    (fun p h' => classes hk hy' (hp h') (mem_sdiff.mp h').2 h)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc (4:ℝ) 8,show (4:ℝ)*8=32 by norm_num] at hh
  exact hh

theorem intersections {K Y N : ℕ} {U V : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hy' : Y ≤ N) (hs : 1 ≤ U.card) (hd : 2*U.card ≤ K)
    (hc : 8*(U.card^2 * Nat.log 2 (2*N)) ≤ K)
    (hx : (Y^U.card)^40 ≤ 8*N) (hu : U ⊆ enters N) (hv : V ⊆ targets N)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (base 8 * log Y)^U.card ≤
      32*N * (8*(1+10*log K))^U.card := by
  apply intersections_of hk hy hy' hs hd _ hx hv h
  intro D hd' hs'
  have hr := (Nat.mul_le_mul_left 8
    ((card_le_card hs').trans (divisor_bound (by omega) hu))).trans hc
  have he : primes K Y \ (primes K Y \ D) = D := by
    ext p
    simp only [mem_sdiff]
    have : p ∈ D → p ∈ primes K Y := fun h => hd' h
    tauto
  have hD := Triple.removed (Y := Y) (P := primes K Y \ D) hk (by rw [he];exact hr)
  rwa [he] at hD
end A239428.Translates

namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (order)
open Finset Filter
open Real (log)

def rank (k : ℕ) := order k + 1
def scale (k : ℕ) := 2^(k/(40*rank k))

theorem rank_pos (k : ℕ) : 0 < rank k := Nat.succ_pos _
theorem pow_rank (k : ℕ) : k ≤ 2^(rank k) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le

theorem rank_small :
    ∀ᶠ k : ℕ in atTop, 160*rank k^2 ≤ k := by
  have hx : ∀ u : ℕ, 20 ≤ u → 160*(u+1)^2 ≤ 2^u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u h ih => rw [pow_succ 2];nlinarith
  filter_upwards [Triple.order_tends.eventually (eventually_ge_atTop 20),
    eventually_gt_atTop 0] with k hk hp
  exact (hx _ hk).trans (Nat.pow_log_le_self 2 hp.ne')

theorem lower_exponent {k : ℕ} (hk : 160*rank k^2 ≤ k) :
    4*rank k ≤ k/(40*rank k) ∧ k ≤ 80*rank k*(k/(40*rank k)) := by
  let s := rank k
  have hs : 0 < s := rank_pos _
  have hh : 4*s ≤ k/(40*s) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    convert hk using 1
    unfold s
    ring
  refine ⟨hh,?_⟩
  have ht := Nat.lt_mul_div_succ k (by positivity : 0 < 40*s)
  have h₁ : 1 ≤ k/(40*s) := by omega
  change k ≤ 80*s*(k/(40*s))
  linarith only [ht,Nat.mul_le_mul_left s h₁]

theorem scale_window {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    (order N)^4 ≤ scale (order N) ∧ scale (order N) ≤ N ∧
      (scale (order N)^rank (order N))^40 ≤ 8*N := by
  let k := order N
  have hh := (lower_exponent hk).1
  have hs := rank_pos k
  have hn : 2^k ≤ N := Nat.pow_log_le_self 2 (by omega)
  refine ⟨?_,?_,?_⟩
  · have h := Nat.pow_le_pow_left (pow_rank k) 4
    rw [← pow_mul,mul_comm] at h
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_le_self k (40*rank k))).trans hn
  · have ha : k/(40*rank k)*rank k*40 ≤ k := by
      have := Nat.mul_div_le k (40*rank k)
      linarith only [this]
    unfold scale
    rw [← pow_mul,← pow_mul,← mul_assoc]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans (show 2^k ≤ 8*N by omega)

theorem scale_logs {k : ℕ} (hk : 160*rank k^2 ≤ k) :
    (k:ℝ) ≤ 160*rank k*log (scale k) ∧ 1+10*log (↑(k^4 : ℕ)) ≤ 41*rank k := by
  have hr := rank_pos k
  have h₀ : 1 ≤ k := by have := Nat.le_self_pow (by decide : 2 ≠ 0) (rank k);omega
  have hs : (1:ℝ) ≤ rank k := by exact_mod_cast hr
  constructor
  · have ht : (k:ℝ) ≤ 80*rank k*↑(k/(40*rank k)) :=
      by exact_mod_cast (lower_exponent hk).2
    rw [scale,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [ht,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
      (show (0:ℝ) ≤ rank k*↑(k/(40*rank k)) by positivity)]
  · have ht := Real.log_le_log (show (0:ℝ)<k by positivity)
      (show (k:ℝ) ≤ (2:ℝ)^rank k by exact_mod_cast pow_rank k)
    rw [Real.log_pow] at ht
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    linarith only [ht,hs,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) (rank k))]

theorem size_lower {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    2048*(order N)^4 *rank (order N) ≤ N := by
  let k := order N
  have hn : 2^k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hh : 160*rank k^2 ≤ k := hk
  have hl : 0 < rank k := rank_pos _
  have hu := Nat.le_self_pow (by decide : 2 ≠ 0) (rank k)
  calc
    _ ≤ 2048*(2^rank k)^4 * 2^rank k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_rank k) _)) (show rank k ≤ 2^rank k from (Nat.lt_two_pow_self).le)
    _ = 2^(11+rank k*4+rank k) := by rw [pow_add,pow_add,pow_mul]; norm_num
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := hn
end A239428.Translates

namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (order base)
open Finset Filter
open Real (log)

theorem allowed_size {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    8 ≤ (order N)^4 ∧ 2*rank (order N) ≤ (order N)^4 ∧
    8*(rank (order N)^2 * Nat.log 2 (2*N)) ≤ (order N)^4 := by
  rw [mul_comm 2 N,Nat.log_mul_base (by decide) (by omega)]
  let k := order N
  have hs := rank_pos k
  have hh : 160*rank k^2 ≤ k := hk
  have hl := Nat.le_self_pow (by decide : 2 ≠ 0) (rank k)
  have ht := Nat.le_self_pow (by decide : 4 ≠ 0) k
  have hu := Nat.pow_le_pow_right (by omega : 0<k) (by decide : 2 ≤ 4)
  change 8 ≤ k^4 ∧ 2*rank k ≤ k^4 ∧ 8*(rank k^2*(k+1)) ≤ k^4
  refine ⟨by omega,by omega,?_⟩
  linarith only [hu,hh,Nat.mul_le_mul_right k hh,Nat.le_self_pow (by decide : 2 ≠ 0) k]

theorem ample {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N)
    (he : N ≤ 8*(order N)^2*(enters N).card) :
    8*(targets N).card * rank (order N) ≤ (enters N).card^2 := by
  have ht : (targets N).card ≤ 4*N := by
    have h : targets N ⊆ Ioc (2*N) (6*N) := filter_subset ..
    exact (card_le_card h).trans (by rw [Nat.card_Ioc];omega)
  have h₀ := Nat.pow_le_pow_left he 2
  have h₁ := size_lower hN hk
  have hp : 0 < order N := by have := rank_pos (order N);nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*(order N)^4 by positivity)
  linarith only [h₀,Nat.mul_le_mul_right N h₁,
    Nat.mul_le_mul_right ((order N)^4*rank (order N)) ht]

theorem prepare {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N)
    (he : N ≤ 8*(order N)^2*(enters N).card) :
    ∃ M : ℕ, (enters N).card^(rank (order N)+1) ≤
      4*(8*(targets N).card)^rank (order N)*M ∧
      M * (base 8 * log (scale (order N)))^rank (order N) ≤
        32*N*(8*(1+10*log (↑((order N)^4 : ℕ))))^rank (order N) := by
  obtain ⟨U,hu,heq,V,hv,h₀,h₁⟩ := entrances hN he (ample hN hk he)
  obtain ⟨hy,hy',hx⟩ := scale_window hN hk
  obtain ⟨h₃,h₄,h₅⟩ := allowed_size hN hk
  have h₂ := intersections h₃ hy hy' (by rw [heq]; exact rank_pos _)
    (by rwa [heq]) (by rwa [heq]) (by rwa [heq]) hu hv h₀
  rw [heq] at h₂
  exact ⟨V.card,h₁,h₂⟩
end A239428.Translates

namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (order base)
open Finset Filter
open Real (log)

theorem compression {N E F M k K u : ℕ} (hn : 0 < N) (hk : 160*rank k^2 ≤ k)
    (he : N ≤ 8*k^2*E) (hc : E^(rank k+1) ≤ 4*(8*F)^rank k*M)
    (hu : 1+10*log K ≤ 41*u) (hm : M * (base 8 * log (scale k))^rank k ≤
      32*N*(8*(1+10*log K))^rank k) :
    N * base 8 ≤ (4096*1280*8*328:ℝ)*k*(rank k:ℝ)*u*F := by
  let s := rank k
  have hs : 0 < s := rank_pos k
  have he' : (N:ℝ) ≤ 8*(k:ℝ)^2*E := by exact_mod_cast he
  have hc' : (E:ℝ)^(s+1) ≤ 4*(8*(F:ℝ))^s*M := by exact_mod_cast hc
  have hp : 0 < E := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at he;omega
  have hb := Triple.base_pos 8
  have hl := Real.log_natCast_nonneg (scale k)
  obtain ⟨h₁,_⟩ := scale_logs hk
  have h₃ : N*base 8 ≤ 1280*k*s*(E:ℝ)*(base 8 * log (scale k)) := by
    change (k:ℝ) ≤ 160*s*log (scale k) at h₁
    linarith only [mul_le_mul_of_nonneg_right he' hb.le,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (k:ℝ)*E*base 8 by positivity)]
  have hv : (M:ℝ)*(base 8 * log (scale k))^s ≤ 32*N*(328*(u:ℝ))^s := by
    refine hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity))
    · have := Real.log_natCast_nonneg K
      positivity
    · linarith only [hu]
  have hx : (128:ℝ)*N ≤ 4096^s*E := by
    have hh : (k:ℝ)^2 ≤ 4^s := by
      have ht : (k:ℝ) ≤ 2^s := by exact_mod_cast pow_rank k
      have hu := pow_le_pow_left₀ (by positivity) ht 2
      rwa [← pow_mul,mul_comm s, pow_mul,show (2:ℝ)^2=4 by norm_num] at hu
    have ha : (1024:ℝ) ≤ 1024^s := le_self_pow₀ (by norm_num) hs.ne'
    have ht := mul_le_mul ha hh (sq_nonneg _) (by positivity)
    rw [← mul_pow,show (1024:ℝ)*4=4096 by norm_num] at ht
    linarith only [he',mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) E)]
  apply le_of_pow_le_pow_left₀ hs.ne' (by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < E by positivity)
  change (N * base 8)^s * E ≤ ((4096*1280*8*328:ℝ)*k*(s:ℝ)*u*F)^s * E
  calc
    _ ≤ (1280*k*s*(E:ℝ)*(base 8 * log (scale k)))^s * E :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity)
    _ = (1280*k*(s:ℝ))^s * (E:ℝ)^(s+1) * (base 8 * log (scale k))^s := by
      rw [pow_succ,mul_pow (_ * (E:ℝ)),mul_pow (1280*k*(s:ℝ))]
      ring
    _ ≤ (1280*k*(s:ℝ))^s * (4*(8*(F:ℝ))^s*M) * (base 8 * log (scale k))^s := by gcongr
    _ = ((1280*k*(s:ℝ))^s*4*(8*(F:ℝ))^s) * (M * (base 8 * log (scale k))^s) := by ring
    _ ≤ ((1280*k*(s:ℝ))^s*4*(8*(F:ℝ))^s) * (32*N*(328*(u:ℝ))^s) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 128*N*((1280*k*(s:ℝ))*(8*F)*(328*u))^s := by simp only [mul_pow];ring
    _ ≤ (4096^s*E)*((1280*k*(s:ℝ))*(8*F)*(328*u))^s :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by
      rw [mul_right_comm,← mul_pow]
      congr 2
      ring

theorem frequency :
    ∀ᶠ N : ℕ in atTop, N * base 8 ≤
      (4096*1280*8*328:ℝ)*order N*(rank (order N):ℝ)^2*(targets N).card := by
  filter_upwards [enough,Triple.order_tends.eventually rank_small,
    eventually_gt_atTop 0] with N he hk hn
  obtain ⟨M,h₁,h₂⟩ := prepare hn hk he
  rw [sq,← mul_assoc _ _ (↑(rank (order N)):ℝ)]
  exact compression hn hk he h₁ (scale_logs hk).2 h₂
end A239428.Translates

namespace A239428.Collision
open A239428.Sift
open Finset

noncomputable def weight (K Y d : ℕ) : ℝ :=
  ∏ p ∈ primes K Y ∩ d.primeFactors, (1+(K:ℝ)/p)

theorem positive (K Y d : ℕ) : 0 < weight K Y d :=
  prod_pos fun p _ => add_pos_of_pos_of_nonneg one_pos (by positivity)

theorem expand (K Y d : ℕ) :
    weight K Y d ≤ ∑ D ∈ (primes K Y).powerset,
      if modulus D ∣ d then ∏ p ∈ D, (K:ℝ)/p else 0 := by
  unfold weight
  rw [prod_one_add]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (powerset_mono.mpr (inter_subset_left (s₁ := primes K Y) (s₂ := d.primeFactors))) ?_)
  · refine sum_le_sum fun D h => ?_
    have hh := (mem_powerset.mp h).trans inter_subset_right
    have hd : modulus D ∣ d := dvd_trans (prod_dvd_prod_of_subset _ _ id hh)
      (Nat.prod_primeFactors_dvd d)
    rw [if_pos hd]
  · intro D _ _
    split
    · exact prod_nonneg fun _ _ => by positivity
    · exact le_rfl

theorem component {K Y n : ℕ} {D : Finset ℕ} (h : D ⊆ primes K Y) :
    (∑ j ∈ range n, if modulus D ∣ j+1 then ∏ p ∈ D, (K:ℝ)/p else 0) ≤
      n * ∏ p ∈ D, (K:ℝ)/p^2 := by
  rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
  have hm := modulus_pos (U := D) fun p hp => (prime_info.mp (h hp)).1
  have hd : ((n / modulus D:ℕ):ℝ) * modulus D ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (modulus D)
  have he : (∏ p ∈ D, (K:ℝ)/p) = modulus D * ∏ p ∈ D, (K:ℝ)/p^2 := by
    rw [modulus,Nat.cast_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have := (prime_info.mp (h hp)).1.pos
    field_simp
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (prod_nonneg fun _ _ => by positivity)
end A239428.Collision

namespace A239428.Collision
open A239428.Sift
open Finset

theorem mean {K Y : ℕ} (hk : 1 ≤ K) (hy : K ≤ Y) (n : ℕ) :
    (∑ j ∈ range n, weight K Y (j+1)) ≤ n * (3:ℝ) := by
  apply le_trans (sum_le_sum fun _ _ => expand K Y _)
  rw [sum_comm]
  apply le_trans (sum_le_sum fun D h => component (n := n) (mem_powerset.mp h))
  rw [← mul_sum,← prod_one_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ p ∈ primes K Y, Real.exp ((K:ℝ)/p^2) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp ((K:ℝ)*∑ p ∈ primes K Y, 1/(p:ℝ)^2) := by
      rw [← Real.exp_sum,mul_sum]
      simp only [← mul_div_assoc,mul_one]
    _ ≤ Real.exp 1 := by
      rw [Real.exp_le_exp]
      have ht := mul_le_mul_of_nonneg_left (inverse_square hk hy) (Nat.cast_nonneg (α := ℝ) K)
      exact ht.trans (by have : (0:ℝ)<K := by positivity
                         field_simp;exact le_rfl)
    _ ≤ _ := by linarith only [Real.exp_one_lt_d9]

open scoped Classical in
noncomputable def bad (K Y n s : ℕ) :=
  ((range n).filter fun j => (2:ℝ)^(16*s) < weight K Y (j+1)).image (·+1)

theorem bad_count {K Y : ℕ} (hk : 1 ≤ K) (hy : K ≤ Y) (n s : ℕ) :
    (bad K Y n s).card * 2^(16*s) ≤ n*3 := by
  classical
  let D := (range n).filter fun j => (2:ℝ)^(16*s) < weight K Y (j+1)
  have h : (bad K Y n s).card ≤ D.card := card_image_le
  apply le_trans (Nat.mul_le_mul_right _ h)
  have hh := sum_le_sum (s := D) (fun j hj => (mem_filter.mp hj).2.le)
  rw [sum_const,nsmul_eq_mul] at hh
  have ht := hh.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun j _ _ => (positive _ _ _).le)).trans (mean hk hy n))
  exact_mod_cast ht

theorem not_bad {K Y n s d : ℕ} (hd : d ≤ n) (h : d ∉ bad K Y n s) :
    weight K Y d ≤ (2:ℝ)^(16*s) := by
  classical
  cases d with
  | zero =>
    simp only [weight,Nat.primeFactors_zero,inter_empty,prod_empty]
    exact one_le_pow₀ (by norm_num)
  | succ d =>
    by_contra! he
    exact h (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_range.mpr hd,he⟩,rfl⟩)
end A239428.Collision

namespace A239428.Collision
open A239428.Sift
open Finset
open Real (log)

theorem log_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : x ≤ 2*log (1+x) := by
  have he := Real.log_le_sub_one_of_pos (show 0 < (1+x)⁻¹ by positivity)
  rw [Real.log_inv] at he
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+x by positivity)
  rw [mul_sub,mul_inv_cancel₀ (by positivity : 1+x ≠ 0)] at ht
  nlinarith only [ht,mul_le_mul_of_nonneg_right hu (Real.log_nonneg (by linarith : 1 ≤ 1+x))]

theorem individual {K Y d s : ℕ} (h : weight K Y d ≤ (2:ℝ)^(16*s)) :
    (K:ℝ)*(∑ p ∈ primes K Y ∩ d.primeFactors, 4/(p:ℝ)) ≤ 128*s := by
  have hl := Real.log_le_log (positive K Y d) h
  rw [weight,Real.log_prod (fun _ _ => by positivity),Real.log_pow,Nat.cast_mul,
    Nat.cast_ofNat] at hl
  calc
    _ ≤ 8*∑ p ∈ primes K Y ∩ d.primeFactors, log (1+(K:ℝ)/p) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨h₀,h₁,_⟩ := prime_info.mp (mem_inter.mp hp).1
      have hh : (K:ℝ)/p ≤ 1 := (div_le_one (by exact_mod_cast h₀.pos : (0:ℝ)<p)).mpr
        (by exact_mod_cast h₁.le)
      have hv := log_lower (by positivity) hh
      rw [← mul_div_assoc,mul_comm (K:ℝ),mul_div_assoc]
      linarith only [hv]
    _ ≤ _ := by
      linarith only [hl,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
        (Nat.cast_nonneg (α := ℝ) s), Nat.cast_nonneg (α := ℝ) s]

theorem union_bound {ι : Type*} (T : Finset ι) (A : ι → Finset ℕ) (D : Finset ℕ)
    (h : D ⊆ T.biUnion A) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ p ∈ D, f p) ≤ ∑ x ∈ T, ∑ p ∈ A x, f p := by
  calc
    _ ≤ ∑ p ∈ D, ∑ x ∈ T, if p ∈ A x then f p else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨x,hx,hp⟩ := mem_biUnion.mp (h hp)
      simpa only [if_pos hp] using (single_le_sum (f := fun x => if p ∈ A x then f p else 0)
        (fun x _ => by split; exact hf _; exact le_rfl) hx)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ => hf _)
end A239428.Collision

namespace A239428.Collision
open A239428.Sift A239428.Translates
open Finset

def cutoff (s : ℕ) := 256*s^3

theorem combined {s Y : ℕ} {U D : Finset ℕ} (hs : 1 ≤ s)
    (hu : U.card = s) (hd : D ⊆ primes (cutoff s) Y) (hd' : D ⊆ divisors U)
    (h : ∀ x ∈ U, ∀ y ∈ U, weight (cutoff s) Y (x-y) ≤ (2:ℝ)^(16*s)) :
    (∑ p ∈ D, 4/(p:ℝ)) ≤ 1/2 := by
  let A := fun z : ℕ × ℕ => primes (cutoff s) Y ∩ (z.1-z.2).primeFactors
  have hh : D ⊆ (U ×ˢ U).biUnion A := by
    intro p hp
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp (hd' hp)
    exact mem_biUnion.mpr ⟨z,hz,mem_inter.mpr ⟨hd hp,h⟩⟩
  have hk : (0:ℝ) < cutoff s := by unfold cutoff; positivity
  apply le_of_mul_le_mul_left _ hk
  refine le_trans (mul_le_mul_of_nonneg_left (union_bound _ _ _ hh
    (fun p => 4/(p:ℝ)) (fun p => by positivity)) hk.le) ?_
  rw [mul_sum]
  have hu' (z) (hz : z ∈ U ×ˢ U) :
      (cutoff s : ℝ) * (∑ p ∈ A z, 4/(p:ℝ)) ≤ 128*s :=
    individual (h _ (mem_product.mp hz).1 _ (mem_product.mp hz).2)
  apply le_trans (sum_le_sum hu')
  rw [sum_const,card_product,hu,nsmul_eq_mul,cutoff]
  push_cast
  exact le_of_eq (by ring)

def exclude (B U : Finset ℕ) :=
  U ∪ ((U ×ˢ B).image (fun z => z.1+z.2) ∪ (U ×ˢ B).image (fun z => z.1-z.2))

theorem exclude_card (B U : Finset ℕ) :
    (exclude B U).card ≤ U.card*(1+2*B.card) := by
  unfold exclude
  apply le_trans (card_union_le ..)
  have hh := (card_union_le ((U ×ˢ B).image (fun z => z.1+z.2))
    ((U ×ˢ B).image (fun z => z.1-z.2))).trans (Nat.add_le_add card_image_le card_image_le)
  rw [card_product] at hh
  linarith only [hh]

theorem excluded {x y : ℕ} {B U : Finset ℕ} (hx : x ∉ exclude B U)
    (hy : y ∈ U) (hB : 0 ∉ B) : x-y ∉ B ∧ y-x ∉ B := by
  constructor
  · intro h
    have : y ≤ x := by by_contra! h';exact hB (by rwa [Nat.sub_eq_zero_of_le h'.le] at h)
    exact hx (mem_union_right _ (mem_union_left _
      (mem_image.mpr ⟨(y,x-y),mem_product.mpr ⟨hy,h⟩,by dsimp;omega⟩)))
  · intro h
    have : x ≤ y := by by_contra! h';exact hB (by rwa [Nat.sub_eq_zero_of_le h'.le] at h)
    exact hx (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨(y,y-x),mem_product.mpr ⟨hy,h⟩,by dsimp;omega⟩)))
end A239428.Collision

namespace A239428.Collision
open A239428.Translates
open Finset

def clean (B U : Finset ℕ) := ∀ x ∈ U, ∀ y ∈ U, x-y ∉ B

theorem clean_insert {B U : Finset ℕ} {x : ℕ} (hc : clean B U) (hB : 0 ∉ B)
    (hx : x ∉ exclude B U) : clean B (insert x U) := by
  intro a ha b hb
  rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with h|hb
  · simpa [h] using hB
  · exact (excluded hx hb hB).1
  · rw [h]
    exact (excluded hx ha hB).2
  · exact hc _ ha _ hb

def cost (s : ℕ) (B : Finset ℕ) := s*(1+2*B.card)

theorem common_clean {T E B : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card^2 ≤ 4*F*(R t).card ∧ 2*cost s B ≤ (R t).card)
    (hs : cost s B ≤ E.card) (he : 0 < E.card) (hB : 0 ∉ B) (j : ℕ) (hj : j ≤ s) :
    ∃ U ⊆ E, U.card = j ∧ clean B U ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      E.card^j*T.card ≤ (8*F)^j * V.card := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [clean],T,Subset.rfl,fun _ _ => empty_subset _,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hc,hh',V,hv,ha,hb⟩ := ih (by omega)
    have ht : (exclude B U).card < cost s B :=
      (exclude_card B U).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    obtain ⟨x,hx,ht⟩ := select_one (T := V) (R := R) (fun t h => hh t (hv h)) ht hs he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have hn : x ∉ U := fun h => hx' (mem_union_left _ h)
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hn,hc],clean_insert hh' hB hx',
      retain V R x,(filter_subset ..).trans hv,?_,?_⟩
    · intro t h
      obtain ⟨ht,h'⟩ := mem_filter.mp h
      exact insert_subset h' (ha t ht)
    · rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left E.card hb,Nat.mul_le_mul_left ((8*F)^j) ht]
end A239428.Collision

namespace A239428.Collision
open A239428.Frequency A239428.Sift A239428.Translates
open Finset

theorem clean_entrances {N s : ℕ} {B : Finset ℕ} (hn : 0 < N) (hB : 0 ∉ B)
    (hc : N ≤ 8*(Triple.order N)^2*(enters N).card)
    (hs : 8*(targets N).card*cost s B ≤ (enters N).card^2) :
    ∃ U ⊆ enters N, U.card = s ∧ clean B U ∧ ∃ V ⊆ targets N,
      (∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) ∧
      (enters N).card^(s+1) ≤ 4*(8*(targets N).card)^s * V.card := by
  let E := enters N
  let R := fun t => (fiber E t).image Prod.fst
  have hr (t) (_ : t ∈ targets N) : R t ⊆ E := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  have hm : E.card^2 ≤ 2*∑ t ∈ targets N, (R t).card := by
    simp only [R,fiber_image]
    exact many_pairs hn (enters_sub _) (by linarith only [hc,hn])
  have he : 0 < E.card := by
    by_contra! h
    change (enters N).card ≤ 0 at h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hc
    omega
  obtain ⟨L,hl,hc,hh⟩ := prune hr hm hs he
  have hs' : cost s B ≤ E.card := by
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨h,_,h'⟩ := hh t ht
    have := card_le_card h
    omega
  obtain ⟨U,hu,h₀,hb,V,hv,ha,ht⟩ := common_clean hh hs' he hB s le_rfl
  refine ⟨U,hu,h₀,hb,V,hv.trans hl,?_,?_⟩
  · intro t h x hx
    obtain ⟨⟨u,v⟩,hz,he⟩ := mem_image.mp (ha t h hx)
    have h₁ : u+v=t := (mem_filter.mp hz).2
    change u=x at he
    rw [show t-x=v by omega]
    exact (mem_product.mp (mem_filter.mp hz).1).2
  · rw [pow_succ]
    change E.card ^ s * E.card ≤ _
    linarith only [ht,Nat.mul_le_mul_left (E.card^s) hc]

theorem clean_sieve {s N Y : ℕ} {U V : Finset ℕ}
    (hn : 0 < N) (hy : cutoff s ≤ Y) (hy' : Y ≤ N) (hs : 1 ≤ s)
    (hx : (Y^s)^40 ≤ 8*N) (hu : U ⊆ enters N) (hc : U.card = s)
    (hb : clean (bad (cutoff s) Y (2*N) s) U) (hv : V ⊆ targets N)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (Triple.base 8 * Real.log Y)^s ≤
      32*N * (8*(1+10*Real.log (cutoff s)))^s := by
  have h₁ : 8 ≤ cutoff s ∧ 2*s ≤ cutoff s := by
    unfold cutoff
    have := Nat.le_self_pow (by decide : 3 ≠ 0) s
    omega
  conv => lhs;rhs;rhs;rw [← hc]
  conv => rhs;rhs;rhs;rw [← hc]
  apply intersections_of h₁.1 hy hy' (by omega) (by omega) _ (by rwa [hc]) hv h
  intro D hd hd'
  refine Triple.removed_from_weight (fun _ hp => (prime_info.mp (hd hp)).1)
    (combined hs hc hd hd' ?_)
  intro x hu' y hv'
  exact not_bad ((Nat.sub_le _ _).trans (enter_info hn (hu hu')).2.1) (hb _ hu' _ hv')
end A239428.Collision

namespace A239428.Collision
open A239428.Translates A239428.Sift A239428.Frequency
open Triple (order)
open Finset

theorem parameters {k : ℕ} (hk : 160*rank k^2 ≤ k) :
    1 ≤ cutoff (rank k) ∧ cutoff (rank k) ≤ scale k ∧
    2^(16*rank k) ≤ 2^k ∧ 2048*k^4 * (13 * rank k) ≤ 2^(16*rank k) := by
  let s := rank k
  have hs : 0 < s := rank_pos k
  have hk' : 160*s^2 ≤ k := hk
  have h₀ := Nat.le_self_pow (by decide : 2 ≠ 0) s
  have h : 8 ≤ s := by
    by_contra! h
    have ha : k ≤ 2^s := pow_rank k
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 7 by omega)
    omega
  have h₁ : 1 ≤ cutoff s := by unfold cutoff; exact Nat.succ_le_of_lt (by positivity)
  have h₂ : 8+3*s ≤ k/(40*s) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    nlinarith
  refine ⟨h₁,?_,Nat.pow_le_pow_right (by decide) (show 16*s ≤ k by omega),?_⟩
  · calc
      _ ≤ 256*(2^s)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(8+3*s) := by rw [pow_add,mul_comm 3 s,pow_mul]; norm_num
      _ ≤ scale k := Nat.pow_le_pow_right (by decide) h₂
  · calc
      _ ≤ 2048*(2^s)^4 * (16*2^s) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_rank k) _))
        (Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le)
      _ = 2^(11+s*4+(4+s)) := by rw [pow_add,pow_add,pow_add,pow_mul]; norm_num
      _ ≤ 2^(16*s) := Nat.pow_le_pow_right (by decide) (by omega)

theorem affordable {N : ℕ} (hn : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    let k := order N
    let s := rank k
    2048*k^4 * cost s (bad (cutoff s) (scale k) (2*N) s) ≤ N := by
  intro k s
  let B := bad (cutoff s) (scale k) (2*N) s
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parameters hk
  have hh : B.card * 2^(16*s) ≤ 2*N*3 := bad_count h₁ h₂ _ _
  have h₅ : 2^(16*s) ≤ N := h₃.trans (Nat.pow_log_le_self 2 (by omega))
  have h₆ : (1+2*B.card)*2^(16*s) ≤ 13*N := by linarith only [hh,h₅]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(16*s))
  change 2048*k^4 * (s * (1+2*B.card)) * 2^(16*s) ≤ N * 2^(16*s)
  change 2048*k^4 * (13*s) ≤ 2^(16*s) at h₄
  linarith only [Nat.mul_le_mul_left (2048*k^4*s) h₆,Nat.mul_le_mul_left N h₄]
end A239428.Collision

namespace A239428.Collision
open A239428.Translates A239428.Sift A239428.Frequency
open Triple (order base)
open Finset Filter
open Real (log)

theorem cutoff_log {s : ℕ} (hs : 1 ≤ s) :
    1+10*log (cutoff s) ≤ 41*↑(3*rank s : ℕ) := by
  have hr : (1:ℝ) ≤ rank s := by exact_mod_cast rank_pos s
  have hv : (0:ℝ) < s := by positivity
  have ht := Real.log_le_log hv (show (s:ℝ) ≤ 2^rank s by exact_mod_cast pow_rank s)
  rw [Real.log_pow] at ht
  rw [cutoff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),
      show (256:ℝ) = 2^8 by norm_num,Real.log_pow,Real.log_pow,Nat.cast_mul]
  norm_num
  linarith only [Real.log_two_lt_d9,ht,hr,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) (rank s))]

theorem cost_ok {N : ℕ} (hn : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N)
    (he : N ≤ 8*(order N)^2*(enters N).card) :
    let k := order N
    let s := rank k
    8*(targets N).card * cost s (bad (cutoff s) (scale k) (2*N) s) ≤ (enters N).card^2 := by
  intro k s
  let c := cost s (bad (cutoff s) (scale k) (2*N) s)
  have ht : (targets N).card ≤ 4*N := by
    have h : targets N ⊆ Ioc (2*N) (6*N) := filter_subset ..
    exact (card_le_card h).trans (by rw [Nat.card_Ioc];omega)
  have h₀ : N^2 ≤ (8*k^2*(enters N).card)^2 := Nat.pow_le_pow_left he 2
  have h₁ : 2048*k^4*c ≤ N := affordable hn hk
  have hp : 0 < k := by
    have : 160*s^2 ≤ k := hk
    have : 0 < s := rank_pos k
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*k^4 by positivity)
  change 64*k^4 * (8*(targets N).card*c) ≤ _
  linarith only [h₀,Nat.mul_le_mul_right N h₁,Nat.mul_le_mul_right (k^4*c) ht]

def const : ℕ := 4096*1280*8*328*3

theorem frequency :
    ∀ᶠ N : ℕ in atTop, N * base 8 ≤
      (const:ℝ)*order N*rank (order N)*rank (rank (order N))*(targets N).card := by
  filter_upwards [enough,Triple.order_tends.eventually rank_small,
    eventually_gt_atTop 0] with N he hk hn
  let k := order N
  let s := rank k
  let B := bad (cutoff s) (scale k) (2*N) s
  have hb : 0 ∉ B := by simp [B,bad]
  obtain ⟨U,hu,hc,hb',V,hv,h,h₀⟩ := clean_entrances hn hb he (cost_ok hn hk he)
  obtain ⟨_,ht,_,_⟩ := parameters hk
  obtain ⟨_,hy,hx⟩ := scale_window hn hk
  have h₁ := clean_sieve hn ht hy (rank_pos _) hx hu hc hb' hv h
  have h₂ := compression hn hk he h₀ (cutoff_log (rank_pos _)) h₁
  apply h₂.trans
  apply le_of_eq
  unfold const
  push_cast
  ring
end A239428.Collision

namespace A239428.Harmonic
open A239428.Translates
open Finset Filter

theorem rank_mono : Monotone rank :=
  fun _ _ h => Nat.succ_le_succ (Nat.log_mono_right h)

theorem rank_double {j : ℕ} (hj : 0 < j) : rank (2*j) ≤ 2*rank j := by
  unfold rank Triple.order
  rw [mul_comm 2 j,Nat.log_mul_base (by decide) hj.ne']
  omega

theorem condense (f : ℕ → ℝ) (hf : ∀ j, 0 < j → 0 < f j) (hm : Monotone f)
    (hs : Summable fun j : ℕ => 1/((j:ℝ)*f (rank j))) :
    Summable fun i : ℕ => 1/f i := by
  have h := (summable_condensed_iff_of_nonneg (f := fun j : ℕ => 1/((j:ℝ)*f (rank j)))
    (by intro j;have := hf (rank j) (rank_pos _); positivity) (by
      intro i j hi h
      have := hf (rank i) (rank_pos _)
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul (Nat.cast_le.mpr h) (hm (rank_mono h)) this.le (by positivity))).mpr hs
  apply (summable_nat_add_iff 1).mp
  convert h using 1
  · rfl
  funext i
  rw [rank,Triple.order,Nat.log_pow (by decide),Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem first : ¬Summable (fun j : ℕ => 1/((j:ℝ)*rank j)) := by
  intro h
  exact Real.not_summable_one_div_natCast (condense (fun i => i)
    (fun _ hi => by exact_mod_cast hi) (fun _ _ h => Nat.cast_le.mpr h) h)

noncomputable def term (j : ℕ) : ℝ := 1/((j:ℝ)*(rank j*↑(rank (rank j))))

theorem second : ¬Summable term := by
  intro h
  apply first
  exact condense (fun i => (i:ℝ)*rank i)
    (fun i hi => by have := rank_pos i; positivity)
    (fun i j h => mul_le_mul (Nat.cast_le.mpr h) (Nat.cast_le.mpr (rank_mono h))
      (by positivity) (by positivity)) h
end A239428.Harmonic

namespace A239428.Harmonic
open A239428.Frequency A239428.Translates
open Finset Filter

def step (j : ℕ) := 2^(2*j)
def block (j : ℕ) := targets (step j)

theorem step_pos (j : ℕ) : 0 < step j := by unfold step; positivity

theorem step_tends : Tendsto step atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro i
  have ht := Nat.lt_two_pow_self (n := 2*i)
  change i ≤ 2^(2*i)
  omega

theorem disjoint_blocks {i j : ℕ} (h : i < j) {x : ℕ} (hx : x ∈ block i)
    (hy : x ∈ block j) : False := by
  have ha : step i * 4 ≤ step j := by
    unfold step
    rw [show 4 = 2^2 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ : x ≤ 6 * step i := (mem_Ioc.mp (mem_filter.mp hx).1).2
  have h₂ : 2*step j < x := (mem_Ioc.mp (mem_filter.mp hy).1).1
  omega

theorem grouped {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : Summable f) :
    Summable (fun i => ∑ x ∈ block i, f x) := by
  let p : (Σ i, ↥(block i)) → ℕ := fun z => z.2.val
  have hi : Function.Injective p := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    change x.val=y.val at he
    have : i=j := by
      rcases lt_trichotomy i j with h|h|h
      · exact (disjoint_blocks h x.property (he.symm ▸ y.property)).elim
      · exact h
      · exact (disjoint_blocks h y.property (he ▸ x.property)).elim
    subst j
    congr 1
    exact Subtype.ext he
  have hh := ((summable_sigma_of_nonneg (f := f ∘ p) (fun _ => hf _)).mp
    (hs.comp_injective hi)).2
  simp only [Function.comp_apply,p,tsum_fintype] at hh
  simpa only [← Finset.attach_eq_univ,Finset.sum_attach] using hh

theorem many (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ targets N, M < OMA.S_oeis_a239428.a n := by
  have hr : Tendsto (fun N => rank (Triple.order N)) atTop atTop :=
    tendsto_atTop_mono (f := Triple.order ∘ Triple.order) (fun i => Nat.le_succ (Triple.order (Triple.order i))) (Triple.order_tends.comp Triple.order_tends)
  filter_upwards [Triple.order_tends.eventually rank_small,hr.eventually
    (eventually_gt_atTop (2*M)),eventually_ge_atTop 1,Triple.order_tends.eventually
    (eventually_ge_atTop 1)] with N hk hr hn hh
  intro n ht
  have h₀ := (mem_filter.mp ht).2
  have h₁ := size_lower hn hk
  have h₂ := Nat.mul_lt_mul_of_pos_left hr
    (show 0 < 2048*(Triple.order N)^4 by positivity)
  by_contra! h
  linarith only [h₀,h₁,h₂,Nat.mul_le_mul_left (4096*(Triple.order N)^4) h]
end A239428.Harmonic

namespace A239428.Harmonic
open A239428.Frequency A239428.Translates OMA.S_oeis_a239428
open Finset Filter
open Triple (order base)

theorem block_count :
    ∀ᶠ j : ℕ in atTop, step j * base 8 ≤
      8*Collision.const*((j:ℝ)*(rank j*↑(rank (rank j))))*(block j).card := by
  filter_upwards [step_tends.eventually Collision.frequency,eventually_gt_atTop 0] with j hf hj
  rw [show order (step j) = 2*j from Nat.log_pow (by decide) _] at hf
  have h₁ : (rank (2*j):ℝ) ≤ 2*rank j := by exact_mod_cast rank_double hj
  have h₂ : (rank (rank (2*j)):ℝ) ≤ 2*rank (rank j) := by
    exact_mod_cast (rank_mono (rank_double hj)).trans (rank_double (rank_pos j))
  refine hf.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (Collision.const:ℝ)*(2*j)*(2*rank j)*(2*rank (rank j))*(targets (step j)).card := by
      gcongr
    _ = _ := by unfold block; ring

noncomputable def value (M n : ℕ) : ℝ := if M < a n then 1/(n:ℝ) else 0

theorem block_lower (M : ℕ) :
    ∀ᶠ j : ℕ in atTop, (block j).card ≤
      6 * (step j:ℝ) * ∑ n ∈ block j, value M n := by
  filter_upwards [step_tends.eventually (many M)] with j h
  have he : ((block j).card:ℝ) = ∑ _ ∈ block j, (1:ℝ) := by simp
  rw [he,mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  rw [value,if_pos (h n hn),← mul_div_assoc,mul_one,le_div_iff₀ (by
    exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n),one_mul]
  exact_mod_cast h₂

theorem divergence (M : ℕ) :
    ¬Summable (fun n : ℕ => if M < a n then 1/(n:ℝ) else 0) := by
  intro h
  change Summable (value M) at h
  have hs := grouped (fun i => by unfold value;split <;> positivity) h
  apply second
  apply Summable.of_norm_bounded_eventually_nat
    (hs.mul_left (48*Collision.const / base 8))
  filter_upwards [block_count,block_lower M,eventually_gt_atTop 0] with j hc hl hj
  have h₁ := rank_pos j
  have h₂ := rank_pos (rank j)
  have hp := step_pos j
  have hb := Triple.base_pos 8
  rw [Real.norm_of_nonneg (show 0 ≤ term j by unfold term;positivity),term,
    div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hb]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<step j by positivity)
  have ht := hc.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  linarith only [ht]
end A239428.Harmonic

namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Triple (order depth)
open Finset
open scoped Classical

def Frame (A : ℝ) (N : ℕ) (L R : Finset ℕ) : Prop :=
  ∀ l ∈ L, ∀ r ∈ R, l+r ∈ Four.drops A N

theorem frame_info {A : ℝ} {N l r : ℕ} {L R : Finset ℕ}
    (h : Frame A N L R) (hl : l ∈ L) (hr : r ∈ R) :
    (N < l+r ∧ l+r ≤ 2*N) ∧ Four.High A (l+r) ∧ a (l+r+1) ≤ 1 := by
  obtain ⟨ht,hv⟩ := mem_filter.mp (h l hl r hr)
  exact ⟨mem_Ioc.mp ht,hv⟩

noncomputable def discard (N : ℕ) (R : Finset ℕ) (l r : ℕ) :=
  let I := range (depth (order N))
  I ∪ Triple.reflectAt (l+r) I ∪ R.biUnion (fun j => ordered (l+j+1))

noncomputable def rows (N h : ℕ) (R : Finset ℕ) (l r : ℕ) :=
  thick (l+r) h \ discard N R l r

theorem discarded {A : ℝ} {N l r : ℕ} {L R : Finset ℕ}
    (h : Frame A N L R) (hl : l ∈ L) :
    (discard N R l r).card ≤ 2*depth (order N)+2*R.card := by
  let I := range (depth (order N))
  have hi : (Triple.reflectAt (l+r) I).card ≤ depth (order N) :=
    card_image_le.trans (card_range _).le
  have he : (R.biUnion (fun j => ordered (l+j+1))).card ≤ R.card*2 := by
    apply le_trans card_biUnion_le
    simpa using sum_le_card_nsmul R (fun j => (ordered (l+j+1)).card) 2
      (fun j hj => ordered_small (frame_info h hl hj).2.2)
  unfold discard
  have ht := card_union_le (I ∪ Triple.reflectAt (l+r) I) (R.biUnion (fun j => ordered (l+j+1)))
  have hu := card_union_le I (Triple.reflectAt (l+r) I)
  have : I.card = depth (order N) := card_range _
  change (I ∪ Triple.reflectAt (l+r) I ∪ _).card ≤ _
  omega

theorem rows_info {N h l r x : ℕ} {R : Finset ℕ} (hx : x ∈ rows N h R l r) :
    x ≤ l+r ∧ endsAt x ∧ endsAt (l+r-x) ∧ deep h x ∧ deep h (l+r-x) ∧
    depth (order N) ≤ x ∧ depth (order N) ≤ l+r-x ∧
    ∀ j ∈ R, x ∉ ordered (l+j+1) := by
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp ht
  obtain ⟨_,h₃,h₄⟩ := mem_filter.mp he
  have h₅ := deep_gt h₂
  simp only [discard,mem_union,mem_range,not_or,not_lt,mem_biUnion,not_exists,not_and] at hn
  refine ⟨by omega,h₃,h₄,h₁,h₂,hn.1.1,?_,hn.2⟩
  by_contra! h
  exact hn.1.2 (mem_image.mpr ⟨l+r-x,mem_range.mpr h,by omega⟩)
end A239428.Grid

namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Triple (order depth)
open Finset Filter
open scoped Classical

theorem loss {A : ℝ} {N h l r : ℕ} {L R : Finset ℕ}
    (hf : Frame A N L R) (hl : l ∈ L) (hr : r ∈ R) (hc : R.card = h) :
    (ordered (l+r)).card ≤ (rows N h R l r).card +
      (4 + (thin (l+r) h).card) + (2*depth (order N)+2*h) := by
  have h₁ := ends_cover (l+r)
  have h₂ := ordered_small (frame_info hf hl hr).2.2
  have h₃ : ends (l+r) ⊆ thick (l+r) h ∪ thin (l+r) h := by
    intro x hx
    simp only [thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  have h₄ := (card_le_card h₃).trans (card_union_le ..)
  have h₅ := le_card_sdiff (discard N R l r) (thick (l+r) h)
  have h₆ := discarded (r := r) hf hl
  unfold rows
  omega

theorem row_bound {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
    ∀ L R : Finset ℕ, Frame A N L R → R.card = h →
    ∀ l ∈ L, ∀ r ∈ R,
      (N:ℝ) < 8*A*(order N:ℝ)^2*(rows N h R l r).card := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (thin_small (by positivity : 0 < 4*A))
  filter_upwards [eventually_ge_atTop M,Triple.order_tends.eventually
    (eventually_ge_atTop 1600),Triple.plain_small (by positivity : 0 < 32*A)]
    with N hN hk hp
  intro h hh L R hf hc l hl r hr
  obtain ⟨⟨hn,hu⟩,ht,_⟩ := frame_info hf hl hr
  let m := l+r
  have h₀ : order N ≤ order m := Nat.log_mono_right hn.le
  have h₁ : order m ≤ 2*order N := by
    have h₁ : order m ≤ Nat.log 2 (2*N) := Nat.log_mono_right hu
    have h₂ : N ≠ 0 := by omega
    rw [mul_comm 2 N,Nat.log_mul_base (by decide) h₂] at h₁
    change order m ≤ order N+1 at h₁
    omega
  have h₂ : (order m:ℝ)^2 ≤ 4*(order N:ℝ)^2 := by
    have ht : (order m:ℝ) ≤ 2*order N := by exact_mod_cast h₁
    nlinarith only [pow_le_pow_left₀ (by positivity) ht 2]
  have h₃ := hM m (by unfold m; omega) h (hh.trans (Nat.pow_le_pow_left h₀ _))
  have h₄ := hp 0 (by simp)
  rw [Nat.cast_zero] at h₄
  have h₅ : (h:ℝ) ≤ depth (order N) := by
    have := Triple.deep_enough hk
    unfold Triple.large at this
    exact_mod_cast (show h ≤ depth (order N) by have := radius hh;omega)
  have h₆ := Nat.cast_le (α := ℝ) |>.mpr (loss hf hl hr hc)
  push_cast at h₆
  change (m:ℝ) < A*(order m:ℝ)^2*(ordered m).card at ht
  have h₇ : (N:ℝ) ≤ m := by exact_mod_cast hn.le
  change ((ordered m).card:ℝ) ≤ (rows N h R l r).card + (4 + (thin m h).card) + _ at h₆
  linarith only [h₃,h₄,ht,h₇,
    mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ A*(order m:ℝ)^2),
    mul_le_mul_of_nonneg_right h₂
      (by positivity : 0 ≤ A*((rows N h R l r).card + (2*(depth (order N):ℝ)+2*h))),
    mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ A*(order N:ℝ)^2),
    show 0 ≤ A*(order N:ℝ)^2 by positivity]
end A239428.Grid

namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Triple (order depth)
open Finset Filter
open scoped Classical

abbrev Cell := ℕ × ℕ
abbrev Color := Bool × Bool

def label (N l x : ℕ) := 2*N+x-l

noncomputable def cloud (N h : ℕ) (R : Finset ℕ) (c : Color) (i : Cell) :=
  ((rows N h R i.1 i.2).filter fun x =>
    gateAt 0 c.1 (x+1) ∧ gateAt 0 c.2 (i.1+i.2-x+1)).image (label N i.1)

theorem has_test {x : ℕ} (hx : endsAt x) : ∃ b, gateAt 0 b (x+1) := by
  obtain ⟨u,hl,hu,b,h⟩ := Triple.transition (Nat.le_succ x)
    (show ¬ ((intervalCount x).Prime ↔ (intervalCount (x+1)).Prime) from fun h => hx.2 (h.mp hx.1))
  exact ⟨b,by rwa [show u = x+1 by omega] at h⟩

theorem color_cover {N h : ℕ} {R : Finset ℕ} {i : Cell} (hi : i.1 ≤ 2*N) :
    (rows N h R i.1 i.2).card ≤ ∑ c : Color, (cloud N h R c i).card := by
  let D := (rows N h R i.1 i.2).image (label N i.1)
  have hd : D.card = (rows N h R i.1 i.2).card := by
    apply Finset.card_image_of_injOn
    intro x _ y _ he
    unfold label at he
    omega
  have ht : D ⊆ univ.biUnion (fun c => cloud N h R c i) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨_,h₁,h₂,_⟩ := rows_info hx
    obtain ⟨a,ha⟩ := has_test h₁
    obtain ⟨b,hb⟩ := has_test h₂
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_image.mpr
      ⟨x,mem_filter.mpr ⟨hx,ha,hb⟩,rfl⟩⟩
  rw [← hd]
  exact (card_le_card ht).trans card_biUnion_le

theorem label_info {N h : ℕ} {R : Finset ℕ} {c : Color} {i : Cell} {z : ℕ}
    (hi : i.1+i.2 ≤ 2*N) (hz : z ∈ cloud N h R c i) :
    z ≤ 4*N ∧ ∃ x y, x+y=i.1+i.2 ∧ z+i.1=2*N+x ∧ z+y=2*N+i.2 ∧
      depth (order N) ≤ x ∧ depth (order N) ≤ y ∧
      gateAt 0 c.1 (x+1) ∧ gateAt 0 c.2 (y+1) ∧
      deep h y ∧ (intervalCount x).Prime ∧ ∀ j ∈ R, x ∉ ordered (i.1+j+1) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨ht,he,_,_,hd,h₃,h₄,h₅⟩ := rows_info hx
  unfold label
  exact ⟨by omega,x,i.1+i.2-x,by omega,by omega,by omega,h₃,h₄,h₁,h₂,hd,he.1,h₅⟩
end A239428.Grid

namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Finset
open scoped Classical

noncomputable def allLabels (N h : ℕ) (L R : Finset ℕ) (c : Color) :=
  (L ×ˢ R).biUnion (cloud N h R c)

theorem small_cell {A : ℝ} {N : ℕ} {L R : Finset ℕ} {i : Cell}
    (hf : Frame A N L R) (hi : i ∈ L ×ˢ R) : i.1+i.2 ≤ 2*N :=
  (frame_info hf (mem_product.mp hi).1 (mem_product.mp hi).2).1.2

theorem gap {A : ℝ} {N h u v : ℕ} {L R : Finset ℕ} {c : Color}
    (hf : Frame A N L R) (hu : u ∈ allLabels N h L R c)
    (hv : v ∈ allLabels N h L R c) (hlt : u < v) : u+h < v := by
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  obtain ⟨_,x,y,_,_,he,_,_,_,_,hd,_⟩ := label_info (small_cell hf hi) hu
  obtain ⟨_,a,b,_,ha,_,_,_,_,_,_,hp,hn⟩ := label_info (small_cell hf hj) hv
  by_contra! hh
  have hy := deep_gt hd
  apply hn i.2 (mem_product.mp hi).2
  apply mem_ordered.mpr
  exact ⟨hp,by rw [show j.1+i.2+1-a=y-(v-u-1) by omega];exact hd _ (by omega)⟩

theorem packing {A : ℝ} {N h : ℕ} {L R : Finset ℕ} (c : Color) (hf : Frame A N L R)
    (hh : h ≤ N) : (allLabels N h L R c).card * h ≤ 5*N := by
  let U := allLabels N h L R c
  let f := fun z : ℕ × ℕ => z.1+z.2
  have hm : Set.MapsTo f ↑(U ×ˢ range h) ↑(range (5*N)) := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
    have he := (label_info (small_cell hf hi) hu).1
    have ht := mem_range.mp hv
    exact mem_range.mpr (by unfold f;omega)
  have hi : Set.InjOn f ↑(U ×ˢ range h) := by
    intro z hz w hw he
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨hu',hv'⟩ := mem_product.mp hw
    have := mem_range.mp hv
    have := mem_range.mp hv'
    unfold f at he
    rcases lt_trichotomy z.1 w.1 with h₀|h₀|h₀
    · have := gap hf hu hu' h₀
      omega
    · exact Prod.ext h₀ (by omega)
    · have := gap hf hu' hu h₀
      omega
  have ht := card_le_card_of_injOn _ hm hi
  rw [card_product,card_range,card_range] at ht
  exact ht
end A239428.Grid

namespace A239428.Grid
open A239428.Sift
open Triple (order depth large)
open Finset

def parallel (i j : ℕ) := (i-j).primeFactors ∪ (j-i).primeFactors

theorem parallel_ne {p i j : ℕ} (hp : p.Prime) (h : p ∉ parallel i j)
    (hne : i ≠ j) : ¬ (i ≡ j [MOD p]) := by
  intro he
  rcases lt_or_gt_of_ne hne with h₀|h₀
  · exact h (mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp,(Nat.modEq_iff_dvd' h₀.le).mp he,by omega⟩))
  · exact h (mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨hp,(Nat.modEq_iff_dvd' h₀.le).mp he.symm,by omega⟩))

theorem parallel_size {N i j : ℕ} (hn : 0 < N) (hi : i ≤ 2*N) (hj : j ≤ 2*N) :
    (parallel i j).card ≤ 2*(order N+1) := by
  have aux (d : ℕ) (hd : d ≤ 2*N) : d.primeFactors.card ≤ order N+1 := by
    rcases Nat.eq_zero_or_pos d with h|h
    · simp [h]
    have ht := (primes_card_log h).trans (Nat.log_mono_right hd)
    rw [mul_comm 2 N,Nat.log_mul_base (by decide) hn.ne'] at ht
    exact ht
  exact (card_union_le ..).trans ((Nat.add_le_add (aux (i-j) (by omega))
    (aux (j-i) (by omega))).trans (by omega))

def cross (l r : ℕ) := (discriminant (l+r+2)).primeFactors

theorem cross_size {N l r : ℕ} (hn : 0 < N) (hl : l ≤ 2*N) (hr : r ≤ 2*N) :
    (cross l r).card ≤ 3*(order N+5) :=
  (primes_card_log (discr_pos (show 2 ≤ l+r+2 by omega))).trans
    ((Nat.log_mono_right (Triple.disc_mono (show l+r+2 ≤ 2*(4*N) by omega))).trans
      (Triple.disc_log _))

def banned (i j : Cell) :=
  parallel i.1 j.1 ∪ parallel i.2 j.2 ∪ cross i.1 i.2 ∪
    cross i.1 j.2 ∪ cross j.1 i.2 ∪ cross j.1 j.2

def allowed (N : ℕ) (i j : Cell) :=
  primes (large (order N)) (depth (order N)) \ banned i j

theorem few {N : ℕ} {i j : Cell} (hk : 1600 ≤ order N)
    (hi : i.1+i.2 ≤ 2*N) (hj : j.1+j.2 ≤ 2*N) :
    8*(primes (large (order N)) (depth (order N)) \ allowed N i j).card ≤ large (order N) := by
  have hn : 0 < N := by have : order N ≤ N := Nat.log_le_self _ _;omega
  have ht : primes (large (order N)) (depth (order N)) \ allowed N i j ⊆ banned i j := by
    intro p hp
    simp only [allowed,mem_sdiff] at hp
    tauto
  have hh : (banned i j).card ≤ 2*(order N+1)+2*(order N+1)+3*(order N+5)+
      3*(order N+5)+3*(order N+5)+3*(order N+5) := by
    unfold banned
    repeat' first | exact parallel_size hn (by omega) (by omega)
                  | exact cross_size hn (by omega) (by omega)
                  | apply le_trans (card_union_le ..); apply Nat.add_le_add
  have := (card_le_card ht).trans hh
  unfold large at *
  omega
end A239428.Grid

namespace A239428.Grid
open A239428.Sift A239428.Residues
open Triple (order depth large)
open Finset

def leftRoot (N p l : ℕ) (a : Bool) :=
  back p ((2*N+rootAt p a)%p) ((l+1)%p)
def rightRoot (N p r : ℕ) (b : Bool) :=
  back p ((2*N+r+1)%p) (rootAt p b)

theorem left_eq {p : ℕ} (hp : 2 < p) (N l : ℕ) (a : Bool) :
    l+1+leftRoot N p l a ≡ 2*N+rootAt p a [MOD p] := by
  unfold Nat.ModEq
  rw [← Nat.mod_add_mod (l+1)]
  exact back_add (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

theorem right_eq {p : ℕ} (hp : 2 < p) (N r : ℕ) (b : Bool) :
    rootAt p b + rightRoot N p r b ≡ 2*N+r+1 [MOD p] :=
  back_add (Nat.mod_lt _ (by omega)) (rootAt_lt hp b)

theorem left_ne {p l j : ℕ} (hp : p.Prime) (hl : 2 < p) (h : p ∉ parallel l j)
    (hne : l ≠ j) (N : ℕ) (a : Bool) :
    leftRoot N p l a ≠ leftRoot N p j a := by
  intro he
  have hh := (left_eq hl N l a).trans (left_eq hl N j a).symm
  rw [he] at hh
  exact parallel_ne hp h hne ((hh.add_right_cancel' _).add_right_cancel' _)

theorem right_ne {p r j : ℕ} (hp : p.Prime) (hl : 2 < p) (h : p ∉ parallel r j)
    (hne : r ≠ j) (N : ℕ) (b : Bool) :
    rightRoot N p r b ≠ rightRoot N p j b := by
  intro he
  have ht := right_eq hl N r b
  rw [he] at ht
  have hh := ht.symm.trans (right_eq hl N j b)
  exact parallel_ne hp h hne (Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ hh))

theorem cross_ne {K Y p l r : ℕ} (hk : 8 ≤ K) (hp : p ∈ primes K Y)
    (hc : p ∉ cross l r) (N : ℕ) (a b : Bool) :
    leftRoot N p l a ≠ rightRoot N p r b := by
  have hv : p ∈ pairPrimes K Y (l+r+2) := by
    by_contra hn
    exact hc (omitted_subset hk (by omega : 2 ≤ l+r+2) (mem_sdiff.mpr ⟨hp,hn⟩))
  have hl : 2 < p := by have := (prime_info.mp hp).2.1;omega
  intro he
  have ht := (left_eq hl N l a).add (Nat.ModEq.refl (rootAt p b))
  rw [he,show l+1+rightRoot N p r b + rootAt p b = l+1+(rootAt p b + rightRoot N p r b)
    by omega] at ht
  have hu := ((Nat.ModEq.refl (l+1)).add (right_eq hl N r b)).symm.trans ht
  rw [show l+1+(2*N+r+1)=2*N+(l+r+2) by omega,add_assoc (2*N) (rootAt p a)] at hu
  exact (mem_filter.mp hv).2 a b (Nat.ModEq.add_left_cancel' _ hu)
end A239428.Grid

namespace A239428.Grid
open A239428.Sift
open Triple (order depth large)
open Finset

theorem avoids {N h z p : ℕ} {R : Finset ℕ} {c : Color} {i : Cell}
    (hp : p.Prime) (hl : 2 < p) (hy : p ≤ depth (order N)) (hi : i.1+i.2 ≤ 2*N)
    (hz : z ∈ cloud N h R c i) :
    z%p ≠ leftRoot N p i.1 c.1 ∧ z%p ≠ rightRoot N p i.2 c.2 := by
  obtain ⟨_,x,y,_,hx,hy',hx₀,hy₀,ha,hb,_⟩ := label_info hi hz
  constructor
  · intro he
    have ht := left_eq hl N i.1 c.1
    rw [← he] at ht
    have hh : i.1+1+z ≡ 2*N+rootAt p c.1 [MOD p] := by
      unfold Nat.ModEq at *
      rwa [Nat.add_mod_mod] at ht
    rw [show i.1+1+z=2*N+(x+1) by omega] at hh
    have hu : x+1 ≡ rootAt p c.1 [MOD p] := Nat.ModEq.add_left_cancel' _ hh
    exact rootAt_avoid hp hl (by omega) ha
      (Eq.trans hu (Nat.mod_eq_of_lt (rootAt_lt hl _)))
  · intro he
    have ht := right_eq hl N i.2 c.2
    rw [← he] at ht
    have hh : rootAt p c.2 + z ≡ 2*N+i.2+1 [MOD p] := by
      unfold Nat.ModEq at *
      rwa [Nat.add_mod_mod] at ht
    rw [show 2*N+i.2+1=y+1+z by omega] at hh
    have hu : y+1 ≡ rootAt p c.2 [MOD p] := Nat.ModEq.add_right_cancel' _ hh.symm
    exact rootAt_avoid hp hl (by omega) hb
      (Eq.trans hu (Nat.mod_eq_of_lt (rootAt_lt hl _)))

theorem roots {N h p : ℕ} {R : Finset ℕ} {c : Color} {i j : Cell}
    (hk : 8 ≤ large (order N)) (hi : i.1+i.2 ≤ 2*N) (hj : j.1+j.2 ≤ 2*N)
    (hp : p ∈ allowed N i j) :
    let w := (support (cloud N h R c i ∩ cloud N h R c j) p).card
    (i ≠ j → w + 3 ≤ p) ∧ (i.1 ≠ j.1 → i.2 ≠ j.2 → w + 4 ≤ p) := by
  intro w
  obtain ⟨hp,hb⟩ := mem_sdiff.mp hp
  simp only [banned,mem_union,not_or] at hb
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := hb
  obtain ⟨hpp,hl,hy⟩ := prime_info.mp hp
  have hl' : 2 < p := by omega
  have ht (z) (hz : z ∈ cloud N h R c i ∩ cloud N h R c j) :=
    And.intro (avoids hpp hl' hy hi (mem_inter.mp hz).1)
      (avoids hpp hl' hy hj (mem_inter.mp hz).2)
  have ha := cross_ne hk hp h₃ N c.1 c.2
  have hd := cross_ne hk hp h₄ N c.1 c.2
  have he := cross_ne hk hp h₅ N c.1 c.2
  have hf := cross_ne hk hp h₆ N c.1 c.2
  have hL := fun h => left_ne hpp hl' h₁ h N c.1
  have hR := fun h => right_ne hpp hl' h₂ h N c.2
  have l (u) : leftRoot N p u c.1 < p := Nat.mod_lt _ hpp.pos
  have r (u) : rightRoot N p u c.2 < p := Nat.mod_lt _ hpp.pos
  constructor
  · intro h
    by_cases h' : i.1 = j.1
    · have h'' : i.2 ≠ j.2 := fun he => h (Prod.ext h' he)
      exact Triple.support_three (l _) (r _) (r _) ha hd (hR h'')
        (fun z hz => ⟨(ht z hz).1.1,(ht z hz).1.2,(ht z hz).2.2⟩)
    · exact Triple.support_three (l _) (l _) (r _) (hL h') ha he
        (fun z hz => ⟨(ht z hz).1.1,(ht z hz).2.1,(ht z hz).1.2⟩)
  · intro u v
    exact Four.support_four (l _) (l _) (r _) (r _) (hL u) ha hd he hf (hR v)
      (fun z hz => ⟨(ht z hz).1.1,(ht z hz).2.1,(ht z hz).1.2,(ht z hz).2.2⟩)
end A239428.Grid

namespace A239428.Grid
open A239428.Sift
open Triple (order depth large base)
open Real (log)
open Finset

noncomputable def err3 (N : ℕ) := Triple.error (large (order N)) (depth (order N)) (4*N)
noncomputable def err4 (N : ℕ) := Four.error (large (order N)) (depth (order N)) (4*N)

theorem overlap {N h : ℕ} {R : Finset ℕ} {c : Color} {i j : Cell}
    (hk : 1600 ≤ order N) (hi : i.1+i.2 ≤ 2*N) (hj : j.1+j.2 ≤ 2*N) :
    let w : ℝ := (cloud N h R c i ∩ cloud N h R c j).card
    (i ≠ j → w ≤ 2*err3 N) ∧ (i.1 ≠ j.1 → i.2 ≠ j.2 → w ≤ 2*err4 N) := by
  intro w
  let K := large (order N)
  let Y := depth (order N)
  let S := cloud N h R c i ∩ cloud N h R c j
  have hn : 0 < N := by have : order N ≤ N := Nat.log_le_self _ _;omega
  have hK : 8 ≤ K := by unfold K large;omega
  have hy : K ≤ Y := Triple.deep_enough hk
  have hx : Y^80 ≤ 8*N := (Triple.depth_pow hn).trans (by omega)
  have hp : allowed N i j ⊆ primes K Y := sdiff_subset
  have hf := few hk hi hj
  have hS : S ⊆ range (8*N) := by
    intro z hz
    have := (label_info hi (mem_inter.mp hz).1).1
    exact mem_range.mpr (by omega)
  have hh (p) (hp : p ∈ allowed N i j) := roots (R := R) (h := h) (c := c) hK hi hj hp
  have hb := Triple.base_pos 8
  have hl := Real.log_pos (by exact_mod_cast (show 1 < Y by omega) : (1:ℝ)<Y)
  have hw : 0 ≤ w := Nat.cast_nonneg _
  constructor
  · intro h
    have ht := Triple.sieve_three hK hy hp hf hx hS (fun p h' => (hh p h').1 h)
    change w * (base 8 * log Y)^3 ≤ 2048 * ↑(8*N:ℕ) * (1+10*log K)^3 at ht
    change w ≤ 2 * (2048 * (↑(4*N:ℕ):ℝ) * (1+10*log K)^3 / (base 8 * log Y)^3)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    push_cast at ht ⊢
    linarith only [ht]
  · intro h₁ h₂
    have hr := Four.reciprocal_bound hK hf (fun _ h => (prime_info.mp (mem_sdiff.mp h).1).2.1.le)
    have ht := sieve4 hK hy hp hr hx hS (fun p h' => (hh p h').2 h₁ h₂)
    have hm := Real.log_natCast_nonneg K
    have hu := pow_le_pow_left₀ (mul_nonneg hb.le hl.le)
      (mul_le_mul_of_nonneg_right (Triple.base_lower hK) hl.le) 4
    rw [← Triple.base_sq] at ht
    change w * ((base K ^ 2)^2 * log Y ^ 4) ≤ 8 * ↑(8*N:ℕ) at ht
    change w ≤ 2 * (2048 * (↑(4*N:ℕ):ℝ) * (1+10*log K)^4 / (base 8 * log Y)^4)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    push_cast at ht ⊢
    linarith only [mul_le_mul_of_nonneg_left hu hw,
      mul_le_mul_of_nonneg_right ht (show 0 ≤ (1+10*log K)^4 by positivity)]
end A239428.Grid

namespace A239428.Grid
open Finset

def solo (T : Finset Cell) (F : Cell → Finset ℕ) (i : Cell) :=
  F i \ (T.erase i).biUnion F

theorem solo_packing (T : Finset Cell) (F : Cell → Finset ℕ) :
    ∑ i ∈ T, (solo T F i).card ≤ (T.biUnion F).card := by
  have hd : Set.PairwiseDisjoint ↑T (solo T F) := by
    intro i hi j hj he
    rw [Function.onFun,disjoint_left]
    intro x hx h
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨j,mem_erase.mpr ⟨Ne.symm he,hj⟩,(mem_sdiff.mp h).1⟩)
  rw [← card_biUnion hd]
  apply card_le_card
  intro x h
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp h).1⟩

theorem solo_cover (T : Finset Cell) (F : Cell → Finset ℕ) (i : Cell) :
    (F i).card ≤ (solo T F i).card + ∑ j ∈ T.erase i, (F i ∩ F j).card := by
  have hc : F i ⊆ solo T F i ∪ (T.erase i).biUnion (fun j => F i ∩ F j) := by
    intro x hx
    by_cases he : x ∈ (T.erase i).biUnion F
    · obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hx,h⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
  exact (card_le_card hc).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

noncomputable def charge (N : ℕ) (i j : Cell) :=
  2*err4 N + (if i.1 = j.1 then 2*err3 N else 0) + (if i.2 = j.2 then 2*err3 N else 0)

theorem charge_nonneg (N : ℕ) (i j : Cell) : 0 ≤ charge N i j := by
  have h₀ : 0 ≤ err3 N := Triple.error_nonneg ..
  have h₁ : 0 ≤ err4 N := by unfold err4 Four.error; positivity
  unfold charge
  split_ifs <;> positivity

theorem charge_sum {L R : Finset ℕ} {h : ℕ} (hl : L.card = h) (hr : R.card = h)
    {i : Cell} (hi : i ∈ L ×ˢ R) (N : ℕ) :
    ∑ j ∈ L ×ˢ R, charge N i j = (h:ℝ)^2*(2*err4 N)+4*h*err3 N := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  simp only [charge,sum_add_distrib]
  rw [sum_const,card_product,nsmul_eq_mul,sum_product,sum_product]
  rw [sum_comm]
  simp [h₁,h₂,hl,hr]
  ring
end A239428.Grid

namespace A239428.Grid
open Finset
open Triple (order)
open scoped Classical

noncomputable def bill (N h : ℕ) := (h:ℝ)^2*(2*err4 N)+4*h*err3 N

noncomputable def free (N h : ℕ) (L R T : Finset ℕ) (i : Cell) : ℕ :=
  ∑ c : Color, (solo (L ×ˢ R) (cloud N h T c) i).card

theorem overhead {N h : ℕ} {L R T : Finset ℕ} {i : Cell} (c : Color)
    (hk : 1600 ≤ order N) (hf : ∀ i ∈ L ×ˢ R, i.1+i.2 ≤ 2*N) (hl : L.card = h) (hr : R.card = h)
    (hi : i ∈ L ×ˢ R) :
    ((cloud N h T c i).card:ℝ) ≤ (solo (L ×ˢ R) (cloud N h T c) i).card + bill N h := by
  let F := cloud N h T c
  have hs := Nat.cast_le (α := ℝ) |>.mpr (solo_cover (L ×ˢ R) F i)
  rw [Nat.cast_add,Nat.cast_sum] at hs
  apply hs.trans
  apply add_le_add le_rfl
  rw [bill,← charge_sum hl hr hi]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i (L ×ˢ R))
    (fun j _ _ => charge_nonneg N i j))
  apply sum_le_sum
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨ht,hu⟩ := overlap (h := h) (R := T) (c := c) hk
    (hf _ hi) (hf _ hj)
  have ht' := ht hne.symm
  have h₀ : 0 ≤ err3 N := Triple.error_nonneg ..
  have h₁ : 0 ≤ err4 N := by unfold err4 Four.error;positivity
  unfold F charge
  split_ifs with h₁' h₂' h₂'
  · linarith
  · linarith
  · linarith
  · simpa using hu h₁' h₂'

theorem row_bill {N h : ℕ} {L R T : Finset ℕ} {i : Cell}
    (hk : 1600 ≤ order N) (hf : ∀ i ∈ L ×ˢ R, i.1+i.2 ≤ 2*N) (hl : L.card = h) (hr : R.card = h)
    (hi : i ∈ L ×ˢ R) :
    ((rows N h T i.1 i.2).card:ℝ) ≤ free N h L R T i + 4*bill N h := by
  have he := hf _ hi
  have ht := Nat.cast_le (α := ℝ) |>.mpr
    (color_cover (N := N) (h := h) (R := T) (i := i) (by omega))
  rw [Nat.cast_sum] at ht
  apply ht.trans
  apply le_trans (sum_le_sum fun c _ => overhead (T := T) c hk hf hl hr hi)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,free,Nat.cast_sum]
  simp [Color]

theorem free_bound {N h : ℕ} {L R : Finset ℕ} {A : ℝ}
    (hf : Frame A N L R) (hh : h ≤ N) :
    (∑ i ∈ L ×ˢ R, free N h L R R i) * h ≤ 20*N := by
  unfold free
  rw [sum_comm,sum_mul]
  have he (c : Color) (_ : c ∈ univ) :=
    (Nat.mul_le_mul_right h (solo_packing (L ×ˢ R) (cloud N h R c))).trans (packing c hf hh)
  apply le_trans (sum_le_sum he)
  simp [Color]
  omega
end A239428.Grid

namespace A239428.Grid
open Triple (order depth large base base_pos depth_log)
open Real (log)
open Filter

theorem compare :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
    (h:ℝ)*err4 N ≤ err3 N := by
  have hb := base_pos 8
  filter_upwards [Triple.order_tends.eventually (eventually_ge_atTop 1600),
    Triple.order_tends.eventually (Ramp.coeff_small
      (by positivity : 0 < 320/base 8))] with N hk hc
  intro h hh
  let k := order N
  have ht := hc h hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hb] at ht
  have hl := depth_log hk
  have hp : (0:ℝ) < order N := by positivity
  have hY : 0 < log (depth (order N)) := by linarith
  have hv := Real.log_natCast_nonneg (large (order N))
  have hw := le_self_pow₀ (show 1 ≤ 1+10*log (large (order N)) by linarith) (by decide : 3 ≠ 0)
  have hm : (h:ℝ) * (1+10*log (large k)) ≤ base 8 * log (depth k) := by
    unfold k
    linarith only [ht,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) h),
      mul_le_mul_of_nonneg_left hl hb.le]
  unfold err4 Four.error err3 Triple.error
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold k at hm
  have hh := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2048 * (↑(4*N:ℕ):ℝ) * (1+10*log (large (order N)))^3 *
      (base 8 * log (depth (order N)))^3 by positivity)
  linarith only [hh]

theorem small_bill {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
      64*A*(order N:ℝ)^2 * bill N h ≤ N := by
  filter_upwards [compare,Ramp.sieve_error (by positivity : 0 < 48*A)] with N hc he
  intro h hh
  have ht : 64*A*(order N:ℝ)^2 * bill N h ≤ 48*A*(order N:ℝ)^2 * (8*h*err3 N) := by
    have hu := mul_le_mul_of_nonneg_left (hc h hh)
      (show 0 ≤ A * (order N:ℝ)^2 * h by positivity)
    unfold bill
    linarith only [hu]
  exact ht.trans (he h hh)
end A239428.Grid

namespace A239428.Grid
open Triple (order order_tends)
open Finset Filter
open scoped Classical

theorem impossible {A : ℝ} {N k h T : ℕ} (ha : 0 < A) (hh : 0 < h)
    (hk : 320*A*(k:ℝ)^2 ≤ (h:ℝ)^3)
    (hl : (h:ℝ)^2*N < 16*A*(k:ℝ)^2*T) (hu : T*h ≤ 20*N) : False := by
  have hu' : (T:ℝ)*h ≤ 20*N := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) N),
    mul_lt_mul_of_pos_right hl (by positivity : (0:ℝ)<h),
    mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ A*(k:ℝ)^2)]

theorem no_frame {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h^4 ≤ (order N)^3 →
      320*A*(order N:ℝ)^2 ≤ (h:ℝ)^3 →
      ∀ L R : Finset ℕ, L.card = h → R.card = h → ¬ Frame A N L R := by
  filter_upwards [row_bound ha,small_bill ha,order_tends.eventually
    (eventually_ge_atTop 1600)] with N hr hb hk
  intro h hh hh' hs L R hl hv hf
  have he (i) (hi : i ∈ L ×ˢ R) :
      (N:ℝ) < 16*A*(order N:ℝ)^2*free N h L R R i := by
    have ht := hr h hh' L R hf hv i.1 (mem_product.mp hi).1 i.2 (mem_product.mp hi).2
    have hu := mul_le_mul_of_nonneg_left (row_bill (T := R) hk (fun _ hi => small_cell hf hi) hl hv hi)
      (by positivity : 0 ≤ A*(order N:ℝ)^2)
    linarith only [ht,hu,hb h hh']
  have ht := sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_product,hl,hv];positivity
    : 0 < (L ×ˢ R).card)) he
  rw [sum_const,nsmul_eq_mul,card_product,hl,hv,Nat.cast_mul,← sq,← mul_sum,
    ← Nat.cast_sum] at ht
  exact impossible ha hh hs ht
    (free_bound hf ((Ramp.radius hh').trans (Nat.log_le_self _ _)))
end A239428.Grid

namespace A239428.Grid
open Translates (rank pow_rank)
open Triple (order order_tends)
open Filter

def root (k : ℕ) := 2^(order k / 4)
def side (k : ℕ) := (root k)^3
def saving (k : ℕ) := 2^(root k/2)

theorem root_pos (k : ℕ) : 0 < root k := by unfold root; positivity

theorem root_tends : Tendsto root atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [order_tends.eventually (eventually_ge_atTop (4*b))] with k hk
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b ≤ order k / 4 by omega))

theorem root_low {k : ℕ} (hk : 0 < k) : root k^4 ≤ k := by
  unfold root
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show order k/4*4 ≤ order k by omega)).trans
    (Nat.pow_log_le_self 2 hk.ne')

theorem root_high (k : ℕ) : k ≤ 16 * root k ^ 4 := by
  unfold root
  rw [← pow_mul,show 16 = 2^4 by rfl,← pow_add]
  refine (pow_rank k).trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold rank
  omega

theorem capacity {N : ℕ} (hn : 0 < N) (hk : 0 < order N) (hr : 8 ≤ root (order N)) :
    side (order N) * (6*saving (order N))^(side (order N)) ≤ N := by
  let k := order N
  let u := root k
  let h := side k
  have hu : 8 ≤ u := hr
  calc
    _ ≤ 2^h * (2^3 * 2^(u/2))^h := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 6 ≤ 2^3)) _)
    _ = 2^((4+u/2)*h) := by rw [← pow_add,← pow_mul,← pow_add];ring_nf
    _ ≤ 2^k := by
      apply Nat.pow_le_pow_right (by decide)
      have he : u*h=u^4 := by change u*u^3=u^4;ring
      exact (Nat.mul_le_mul_right h (show 4+u/2 ≤ u by omega)).trans (he.le.trans (root_low hk))
    _ ≤ N := Nat.pow_log_le_self 2 hn.ne'

theorem room {A : ℝ} (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, 320*A*(k:ℝ)^2 ≤ (side k:ℝ)^3 := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp root_tends).eventually
    (eventually_ge_atTop (81920*A))] with k hk
  change 81920*A ≤ (root k:ℝ) at hk
  have hu : (k:ℝ) ≤ 16*(root k:ℝ)^4 := by exact_mod_cast root_high k
  rw [side,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) ha.le,
    mul_le_mul_of_nonneg_right hk (show (0:ℝ) ≤ (root k:ℝ)^8 by positivity)]
end A239428.Grid

namespace A239428.Grid
open Translates
open Finset

def shifts (D : Finset ℕ) (r : ℕ) := D.image fun d => d-r

theorem shift_degree {D : Finset ℕ} {N r : ℕ}
    (hd : D ⊆ Ioc N (2*N)) (hr : r ≤ N) :
    shifts D r ⊆ range (2*N+1) ∧ (shifts D r).card = D.card ∧
    ∀ l ∈ shifts D r, l+r ∈ D := by
  refine ⟨?_,?_,?_⟩
  · intro l hl
    obtain ⟨d,h,rfl⟩ := mem_image.mp hl
    have := mem_Ioc.mp (hd h)
    exact mem_range.mpr (by omega)
  · apply Finset.card_image_of_injOn
    intro x hx y hy he
    have := mem_Ioc.mp (hd hx)
    have := mem_Ioc.mp (hd hy)
    change x-r=y-r at he
    omega
  · intro l hl
    obtain ⟨d,h,rfl⟩ := mem_image.mp hl
    rwa [Nat.sub_add_cancel (by have := mem_Ioc.mp (hd h);omega)]

theorem choose_shift {D T U : Finset ℕ} {N b h : ℕ} (hn : 0 < N) (_hb : 0 < b)
    (hd : D ⊆ Ioc N (2*N)) (hd' : N ≤ D.card*b) (hh : 2*h ≤ D.card)
    (ht : ∀ r ∈ T, r ≤ N) (hu : U.card < h) :
    ∃ l ∉ U, T.card ≤ (6*b)*(retain T (shifts D) l).card := by
  let E := range (2*N+1) \ U
  have hc : D.card ≤ N := (card_le_card hd).trans (by rw [Nat.card_Ioc];omega)
  have he : 0 < E.card := by
    have ht := le_card_sdiff U (range (2*N+1))
    rw [card_range] at ht
    unfold E
    omega
  obtain ⟨l,hl,hm⟩ := exists_max_image E (fun i => (retain T (shifts D) i).card) (card_pos.mp he)
  have ht' (r) (hr : r ∈ T) : D.card ≤ 2*(shifts D r ∩ E).card := by
    obtain ⟨hs,hc,_⟩ := shift_degree hd (ht _ hr)
    have hs' : shifts D r \ U ⊆ shifts D r ∩ E := by
      intro j hj
      obtain ⟨hj,h'⟩ := mem_sdiff.mp hj
      exact mem_inter.mpr ⟨hj,mem_sdiff.mpr ⟨hs hj,h'⟩⟩
    have hh := (le_card_sdiff U _).trans (card_le_card hs')
    omega
  have h₁ := sum_le_sum ht'
  rw [sum_const,smul_eq_mul,← mul_sum,← incident] at h₁
  have h₂ := sum_le_card_nsmul E _ _ hm
  rw [smul_eq_mul] at h₂
  have h₃ : E.card ≤ 3*N := (card_le_card (show E ⊆ range (2*N+1) from sdiff_subset)).trans
    (by rw [card_range];omega)
  have h₄ := h₂.trans (Nat.mul_le_mul_right _ h₃)
  refine ⟨l,(mem_sdiff.mp hl).2,Nat.le_of_mul_le_mul_left ?_ hn⟩
  linarith only [Nat.mul_le_mul_right b h₁,Nat.mul_le_mul_right b h₄,
    Nat.mul_le_mul_right T.card hd']
end A239428.Grid

namespace A239428.Grid
open Finset Filter
open Triple (order order_tends)
open Translates (retain)
open scoped Classical

theorem select_rows {D : Finset ℕ} {N b h : ℕ} (hn : 0 < N) (hb : 0 < b)
    (hd : D ⊆ Ioc N (2*N)) (hd' : N ≤ D.card*b) (hh : 2*h ≤ D.card)
    (j : ℕ) (hj : j ≤ h) :
    ∃ L T : Finset ℕ, L.card = j ∧ N ≤ (6*b)^j*T.card ∧
      (∀ r ∈ T, r ≤ N) ∧ (∀ l ∈ L, ∀ r ∈ T, l+r ∈ D) := by
  induction j with
  | zero =>
    exact ⟨∅,range N,rfl,by simp,fun i hi => (mem_range.mp hi).le,by simp⟩
  | succ j ih =>
    obtain ⟨L,T,hl,ht,hu,hv⟩ := ih (by omega)
    obtain ⟨l,h₁,h₂⟩ := choose_shift hn hb hd hd' hh hu (by omega : L.card < h)
    refine ⟨insert l L,retain T (shifts D) l,by rw [card_insert_of_notMem h₁,hl],?_,
      fun r hr => hu _ (mem_filter.mp hr).1,?_⟩
    · rw [pow_succ,mul_assoc]
      exact ht.trans (Nat.mul_le_mul_left _ h₂)
    · intro i hi r hr
      obtain ⟨hr,h'⟩ := mem_filter.mp hr
      rcases mem_insert.mp hi with h|h
      · rw [h]
        exact (shift_degree hd (hu _ hr)).2.2 _ h'
      · exact hv _ h _ hr

theorem rectangle {D : Finset ℕ} {N b h : ℕ} (hn : 0 < N) (hb : 0 < b)
    (hd : D ⊆ Ioc N (2*N)) (hd' : N ≤ D.card*b)
    (hh : 0 < h) (hc : h*(6*b)^h ≤ N) :
    ∃ L R : Finset ℕ, L.card = h ∧ R.card = h ∧ ∀ l ∈ L, ∀ r ∈ R, l+r ∈ D := by
  have h₂ : 2*h ≤ D.card := by
    have he := Nat.le_self_pow hh.ne' (6*b)
    apply Nat.le_of_mul_le_mul_right _ hb
    linarith only [hc,hd',Nat.mul_le_mul_left h he, Nat.zero_le (h*b)]
  obtain ⟨L,T,hl,ht,_,hv⟩ := select_rows hn hb hd hd' h₂ h le_rfl
  have he : h ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (6*b)^h)
    rw [mul_comm]
    exact hc.trans ht
  obtain ⟨R,hr,he⟩ := exists_subset_card_eq he
  exact ⟨L,R,hl,he,fun l h r h' => hv _ h _ (hr h')⟩

theorem rare {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, (Four.drops A N).card * saving (order N) < N := by
  filter_upwards [no_frame ha,order_tends.eventually (room ha),
    order_tends.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    (root_tends.comp order_tends).eventually (eventually_ge_atTop 8)]
    with N hf hr hk hn hu
  by_contra! hd
  have hh : 0 < side (order N) := pow_pos (root_pos _) _
  obtain ⟨L,R,hl,h₁,h₂⟩ := rectangle hn (by unfold saving;positivity)
    (show Four.drops A N ⊆ Ioc N (2*N) from filter_subset ..) hd hh (capacity hn hk hu)
  apply hf (side (order N)) hh _ hr L R hl h₁ h₂
  unfold side
  rw [← pow_mul,mul_comm 3 4,pow_mul]
  exact Nat.pow_le_pow_left (root_low hk) _
end A239428.Grid

namespace A239428.Fall
open OMA.S_oeis_a239428 A239428.Ramp
open Finset
open scoped Classical

def reach (n x u : ℕ) : Prop := x ≤ u ∧ ∀ z, x ≤ z → z < u → z ∈ ordered n

theorem unique_reach {n x y u : ℕ} (hx : x ∈ lost n) (hy : y ∈ lost n)
    (ha : reach n x u) (hb : reach n y u) : x = y := by
  have aux (x y : ℕ) (hy : y ∈ lost n) (ha : reach n x u) (hb : reach n y u)
      (h : x < y) : False := by
    obtain ⟨hl,_,_,he⟩ := mem_lost.mp hy
    have ht := (mem_ordered.mp (ha.2 (y-1) (by omega) (by have := hb.1;omega))).2
    exact he (by rwa [show n-(y-1)=n-y+1 by omega] at ht)
  exact le_antisymm (le_of_not_gt (aux y x hx hb ha)) (le_of_not_gt (aux x y hy ha hb))

noncomputable def long (n d : ℕ) :=
  (lost n).filter fun x => reach n x (x+d+1)

noncomputable def matched (n d : ℕ) :=
  (lost n).filter fun x => ∃ u ∈ gained n, u ≤ x+d ∧ reach n x u

theorem long_bound (n d : ℕ) :
    (long n d).card * (d+1) ≤ (ordered n).card := by
  let F := fun z : ℕ × ℕ => z.1+z.2
  have h (z) (hz : z ∈ long n d ×ˢ range (d+1)) :
      z.1 ∈ lost n ∧ F z ∈ ordered n ∧ reach n z.1 (F z) := by
    obtain ⟨hx,hi⟩ := mem_product.mp hz
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have hl := mem_range.mp hi
    unfold F
    exact ⟨hx,ht.2 _ (by omega) (by omega),by omega,fun i a b => ht.2 i a (by omega)⟩
  have hm : Set.MapsTo F ↑(long n d ×ˢ range (d+1)) ↑(ordered n) := fun z hz => (h z hz).2.1
  have hi : Set.InjOn F ↑(long n d ×ˢ range (d+1)) := by
    intro z hz w hw he
    obtain ⟨hz,_,ha⟩ := h z hz
    obtain ⟨hw,_,hb⟩ := h w hw
    rw [he] at ha
    have hh := unique_reach hz hw ha hb
    exact Prod.ext hh (by unfold F at he;omega)
  have ht := card_le_card_of_injOn _ hm hi
  rwa [card_product,card_range] at ht

theorem matched_bound (n d : ℕ) :
    (matched n d).card ≤ (gained n).card := by
  have h (x) (hx : x ∈ matched n d) : ∃ u ∈ gained n, u ≤ x+d ∧ reach n x u :=
    (mem_filter.mp hx).2
  choose! f hf he using h
  apply card_le_card_of_injOn f (fun x hx => hf x hx)
  intro x hx y hy h
  have ha := (he x hx).2
  rw [h] at ha
  exact unique_reach (mem_filter.mp hx).1 (mem_filter.mp hy).1 ha (he y hy).2
end A239428.Fall

namespace A239428.Fall
open OMA.S_oeis_a239428 A239428.Ramp
open Finset
open scoped Classical

noncomputable def pushed (n d : ℕ) :=
  (range d).biUnion fun i => (ends (n+i)).image (·-i)

theorem alternatives {n d x : ℕ} (hx : x ∈ lost n) :
    x ∈ long n d ∪ matched n d ∪ pushed n d := by
  by_cases h : reach n x (x+d+1)
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
  unfold reach at h
  push Not at h
  obtain ⟨z,h₁,h₂,h₃⟩ := h (by omega)
  have ht : ∃ u, x ≤ u ∧ u ∉ ordered n := ⟨z,h₁,h₃⟩
  let u := Nat.find ht
  obtain ⟨hu,hv⟩ := Nat.find_spec ht
  have hl : u ≤ z := Nat.find_min' ht ⟨h₁,h₃⟩
  change x ≤ u at hu
  change u ∉ ordered n at hv
  have hr : reach n x u := by
    refine ⟨hu,?_⟩
    intro i hi hi'
    exact by_contra fun h => Nat.find_min ht hi' ⟨hi,h⟩
  have he : x < u := lt_of_le_of_ne hu (fun h => hv (h ▸ (mem_sdiff.mp hx).1))
  obtain ⟨ha,hb⟩ := mem_ordered.mp (hr.2 (u-1) (by omega) (by omega))
  have hp := pos_of_good hb
  by_cases h : (intervalCount u).Prime
  · have hg : u ∈ gained n := mem_sdiff.mpr ⟨mem_ordered.mpr ⟨h,
      by rwa [show n+1-u=n-(u-1) by omega]⟩,hv⟩
    exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hx,u,hg,by omega,hr⟩))
  apply mem_union_right
  let i := u-1-x
  apply mem_biUnion.mpr
  refine ⟨i,mem_range.mpr (by unfold i;omega),mem_image.mpr ⟨u-1,?_,by unfold i;omega⟩⟩
  have hh : endsAt (u-1) := ⟨ha,by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hy : endsAt (n+i-(u-1)) := by
    rw [show n+i-(u-1)=n-x by unfold i;omega]
    exact (mem_lost.mp hx).2.2
  exact mem_filter.mpr ⟨mem_ordered.mpr ⟨ha,hy.1⟩,hh,hy⟩

theorem fall (n d : ℕ) :
    (ordered n).card ≤ (ordered (n+1)).card + (long n d).card +
      ∑ i ∈ range d, (ends (n+i)).card := by
  have ht := card_le_card (show lost n ⊆ long n d ∪ matched n d ∪ pushed n d from
    fun _ h => alternatives h)
  have hu := ht.trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have hv : (pushed n d).card ≤ ∑ i ∈ range d, (ends (n+i)).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have := matched_bound n d
  have := balance n
  omega
end A239428.Fall

namespace A239428.Fall
open OMA.S_oeis_a239428 A239428.Ramp
open Finset

theorem criterion (h : ∀ m ≥ 1000001, 4+(ends m).card < (ordered m).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  by_contra! hh
  have ht := ends_cover (n-1)
  rw [Nat.sub_add_cancel (by omega)] at ht
  have := ordered_small hh
  have := h (n-1) (by omega)
  omega

theorem big_end {m D : ℕ} (hd : 0 < D)
    (hc : (ordered m).card + D*(ordered (m+1)).card ≤ D*(ordered m).card) :
    ∃ i < 2*D, (ordered m).card ≤ (2*D)^2 * (ends (m+i)).card := by
  let d := 2*D
  have hh : 0 < d := by unfold d;omega
  obtain ⟨i,hi,he⟩ := exists_max_image (range d) (fun j => (ends (m+j)).card)
    (by simp [hh.ne'])
  have ht := sum_le_card_nsmul (range d) _ _ he
  rw [card_range,smul_eq_mul] at ht
  have hu := fall m d
  have hv := long_bound m d
  change ∃ i < d, (ordered m).card ≤ d^2 * (ends (m+i)).card
  refine ⟨i,mem_range.mp hi,?_⟩
  have he : d*(ordered (m+1)).card + 2*(ordered m).card ≤ d*(ordered m).card :=
    by unfold d;linarith only [hc]
  linarith only [he,hv,Nat.mul_le_mul_left d hu,Nat.mul_le_mul_left d ht,
    Nat.zero_le (long m d).card]
end A239428.Fall

namespace A239428.Near
open Finset

def close (X : Finset ℕ) (w : ℕ) :=
  (X ×ˢ X).filter fun z => z.1 < z.2 ∧ z.2 ≤ z.1+w

def together (X : Finset ℕ) (w : ℕ) :=
  (X ×ˢ X).filter fun z => z.1/w=z.2/w

theorem short {x y w : ℕ} (hw : 0 < w) (h : x/w=y/w) : y ≤ x+w := by
  have ht := Nat.div_mul_le_self x w
  have hu := Nat.lt_mul_div_succ y hw
  rw [← h,mul_add,mul_one,mul_comm w (x/w)] at hu
  omega

theorem together_bound (X : Finset ℕ) {w : ℕ} (hw : 0 < w) :
    (together X w).card ≤ X.card+2*(close X w).card := by
  let D := X.image fun x => (x,x)
  let R := (close X w).image Prod.swap
  have hs : together X w ⊆ D ∪ close X w ∪ R := by
    rintro ⟨x,y⟩ h
    obtain ⟨hh,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    change x/w=y/w at he
    rcases lt_trichotomy x y with h|h|h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hh,h,short hw he⟩))
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr
        ⟨mem_product.mpr ⟨hy,hx⟩,h,short hw he.symm⟩,rfl⟩)
  have ht := (card_le_card hs).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have : D.card ≤ X.card := card_image_le
  have : R.card ≤ (close X w).card := card_image_le
  omega

def group (X : Finset ℕ) (w i : ℕ) := X.filter (fun x => x/w=i)

theorem grouped_square {X : Finset ℕ} {N : ℕ} (hx : ∀ x ∈ X, x ≤ 4*N)
    (w : ℕ) :
    (together X w).card = ∑ i ∈ range (4*N/w+1), (group X w i).card ^ 2 := by
  let f := fun z : ℕ × ℕ => z.1/w
  have ht : Set.MapsTo f ↑(together X w) ↑(range (4*N/w+1)) := by
    intro z hz
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hx _ (mem_product.mp (mem_filter.mp hz).1).1)))
  rw [card_eq_sum_card_fiberwise ht]
  apply sum_congr rfl
  intro i _
  rw [sq,← card_product]
  congr 1
  ext ⟨x,y⟩
  simp only [f,together,group,mem_product,mem_filter]
  grind
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem lower {X : Finset ℕ} {N w : ℕ} (hx : ∀ x ∈ X, x ≤ 4*N)
    (hw : 0 < w) (hw' : w ≤ N) (b : ℕ) :
    b * X.card * w ≤ 5*N*b^2 + 2*(close X w).card*w := by
  have hf : Set.MapsTo (fun x => x/w) ↑X ↑(range (4*N/w+1)) := fun x h =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hx x h)))
  have he : X.card = ∑ i ∈ range (4*N/w+1), (group X w i).card :=
    card_eq_sum_card_fiberwise hf
  have ht (t : ℕ) : (b+1)*t ≤ b^2+t^2 := by
    rcases le_total b t with h|h
    · rcases eq_or_lt_of_le h with h|h
      · subst t; nlinarith
      · nlinarith
    · nlinarith
  have hu := sum_le_sum (s := range (4*N/w+1))
    (fun i _ => ht (group X w i).card)
  rw [← mul_sum,← he,sum_add_distrib,sum_const,smul_eq_mul,card_range,
    ← grouped_square hx] at hu
  have hv := together_bound X hw
  have hm : (4*N/w+1)*w ≤ 5*N := by rw [add_mul];have := Nat.div_mul_le_self (4*N) w;omega
  linarith only [Nat.mul_le_mul_right w hu,Nat.mul_le_mul_right w hv,
    Nat.mul_le_mul_right (b^2) hm]

noncomputable def labels (N h : ℕ) (L R : Finset ℕ) (c : Color) :=
  (L ×ˢ R).biUnion (cloud N h ∅ c)

def fits (N : ℕ) (L R : Finset ℕ) := ∀ i ∈ L ×ˢ R, N < i.1+i.2 ∧ i.1+i.2 ≤ 2*N

theorem witness {N h z : ℕ} {L R : Finset ℕ} {c : Color}
    (hf : fits N L R) (hz : z ∈ labels N h L R c) :
    z ≤ 4*N ∧ ∃ l ∈ L, ∃ r ∈ R, ∃ x y, z+l=2*N+x ∧ z+y=2*N+r ∧
      (intervalCount x).Prime ∧ endsAt y ∧ deep h y := by
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨ht,hx,hy,_,hd,_⟩ := rows_info (mem_filter.mp hx).1
  have he := (hf i hi).2
  unfold label
  exact ⟨by omega,i.1,(mem_product.mp hi).1,i.2,(mem_product.mp hi).2,
    x,i.1+i.2-x,by omega,by omega,hx.1,hy,hd⟩
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

abbrev tickets (L R : Finset ℕ) (j : ℕ) :=
  (L ×ˢ R).sigma (fun i => ordered (i.1+i.2-j+1))

theorem charge_pair {N h j w : ℕ} {L R : Finset ℕ} {c : Color} {z : ℕ × ℕ}
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N)
    (hz : z ∈ close (labels N h L R c) w) :
    ∃ t ∈ tickets L R j, z.2+t.1.1=2*N+t.2 ∧
      ∃ y, z.1+y=2*N+t.1.2 ∧ endsAt y ∧ deep h y := by
  obtain ⟨hz,h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨_,_,_,r,hr,_,y,_,he,_,hy,hd⟩ := witness hf (mem_product.mp hz).1
  obtain ⟨_,l,hl,_,_,x,_,ht,_,hx,_⟩ := witness hf (mem_product.mp hz).2
  have hc : N < l+r := (hf (l,r) (mem_product.mpr ⟨hl,hr⟩)).1
  refine ⟨⟨(l,r),x⟩,mem_sigma.mpr ⟨mem_product.mpr ⟨hl,hr⟩,?_⟩,ht,y,he,hy,hd⟩
  change x ∈ ordered (l+r-j+1)
  apply mem_ordered.mpr
  refine ⟨hx,?_⟩
  rw [show l+r-j+1-x=y-(z.2-z.1+j-1) by omega]
  exact hd _ (by omega)

theorem close_bound {N h j w : ℕ} {L R : Finset ℕ} (c : Color)
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N) :
    (close (labels N h L R c) w).card ≤
      ∑ i ∈ L ×ˢ R, (ordered (i.1+i.2-j+1)).card := by
  have ht (z) (hz : z ∈ close (labels N h L R c) w) := charge_pair hf hh hn hz
  choose! f hf' he using ht
  rw [← card_sigma]
  apply card_le_card_of_injOn f (fun z hz => hf' z hz)
  intro z hz u hu h
  obtain ⟨hv,y,hy,hy',hd⟩ := he z hz
  obtain ⟨hv',x,hx,hx',hd'⟩ := he u hu
  rw [h] at hv hy
  have h₁ := (mem_filter.mp hz).2
  have h₂ := (mem_filter.mp hu).2
  have ht : x=y := by
    rcases lt_trichotomy x y with h|h|h
    · have := spacing hx' hd h
      omega
    · exact h
    · have := spacing hy' hd' h
      omega
  exact Prod.ext (by omega) (by omega)
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

noncomputable def total (L R : Finset ℕ) := ∑ i ∈ L ×ˢ R, (ends (i.1+i.2)).card
noncomputable def mass (N h : ℕ) (L R : Finset ℕ) :=
  ∑ c : Color, (labels N h L R c).card

theorem close_total {N h j w : ℕ} {L R : Finset ℕ}
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N) (hw : 0 < w) (b : ℕ) :
    b * mass N h L R * w ≤ 20*N*b^2 + 8*(tickets L R j).card*w := by
  have aux (c : Color) (_ : c ∈ univ) :
      b * (labels N h L R c).card * w ≤ 5*N*b^2 + 2*(tickets L R j).card*w := by
    apply (lower (X := labels N h L R c) (N := N)
      (fun _ h => (witness hf h).1) hw (by omega) b).trans
    have ht := close_bound c hf hh hn
    unfold tickets
    rw [card_sigma]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 ht)) _
  have ht := sum_le_sum aux
  rw [← sum_mul,← mul_sum,sum_const,smul_eq_mul,
    show (univ : Finset Color).card=4 by decide] at ht
  unfold mass
  linarith only [ht]

theorem concentration {N h j w B : ℕ} {L R : Finset ℕ}
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N) (hw : 0 < w)
    (hp : total L R ≤ 2 * mass N h L R)
    (hu : ∀ i ∈ L ×ˢ R, (ordered (i.1+i.2-j+1)).card ≤ B*(ends (i.1+i.2)).card) :
    total L R * w ≤ 20*N*(16*B+2)^2 := by
  have hc : (tickets L R j).card ≤ B*total L R := by
    rw [tickets,card_sigma,total,mul_sum]
    exact sum_le_sum hu
  have ht := close_total hf hh hn hw (16*B+2)
  linarith only [ht,Nat.mul_le_mul_right w hc,Nat.mul_le_mul_right ((8*B+1)*w) hp]

theorem minor {N h l r : ℕ} :
    (ends (l+r)).card ≤ (rows N h ∅ l r).card +
      (thin (l+r) h).card + 2*depth (order N) := by
  have h₀ : ends (l+r) ⊆ thick (l+r) h ∪ thin (l+r) h := by
    intro x hx
    simp only [thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  have h₁ := (card_le_card h₀).trans (card_union_le ..)
  have h₂ := le_card_sdiff (discard N ∅ l r) (thick (l+r) h)
  have h₃ : (discard N ∅ l r).card ≤ 2*depth (order N) := by
    unfold Grid.discard
    simp only [biUnion_empty,union_empty]
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (le_refl _) (show (Triple.reflectAt (l+r)
      (range (depth (order N)))).card ≤ (range (depth (order N))).card from card_image_le)).trans
    rw [card_range]
    omega
  unfold rows
  omega
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

def major (A : ℝ) (N t : ℕ) := (N:ℝ) < A*(order N:ℝ)^2*(ends t).card

theorem retained {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
      ∀ L R : Finset ℕ, fits N L R → L.card = h → R.card = h →
      ∀ i ∈ L ×ˢ R, major A N (i.1+i.2) →
        (ends (i.1+i.2)).card ≤ 2*free N h L R ∅ i := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (thin_small (by positivity : 0 < 16*A))
  filter_upwards [eventually_ge_atTop M,order_tends.eventually (eventually_ge_atTop 1600),
    small_bill ha,Triple.plain_small (by positivity : 0 < 16*A)] with N hN hk hb hp
  intro h hh L R hf hl hr i hi he
  let t := i.1+i.2
  have ht : N < t ∧ t ≤ 2*N := hf i hi
  have ho : order N ≤ order t := Nat.log_mono_right ht.1.le
  have h₀ := hM t (by omega) h (hh.trans (Nat.pow_le_pow_left ho _))
  have h₁ : 16*A*(order N:ℝ)^2 * (thin t h).card ≤ 2*N := by
    have h₀' : (t:ℝ) ≤ 2*N := by exact_mod_cast ht.2
    refine le_trans ?_ (h₀.trans h₀')
    gcongr
    exact le_add_of_nonneg_left (by norm_num)
  have h₂ := hp 0 (by simp)
  rw [Nat.cast_zero] at h₂
  have h₃ := row_bill (T := ∅) hk (fun j hj => (hf j hj).2) hl hr hi
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr (minor (N := N) (l := i.1) (r := i.2) (h := h))
  push_cast at h₄
  change (N:ℝ) < A*(order N:ℝ)^2*(ends t).card at he
  change ((ends t).card:ℝ) ≤ _ + (thin t h).card + _ at h₄
  have hw : 0 < A * (order N:ℝ)^2 := by positivity
  have hv : ((ends t).card:ℝ) ≤ 2*free N h L R ∅ i := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [h₁,h₂,hb h hh,he,hw,
      mul_le_mul_of_nonneg_left h₄ hw.le,
      mul_le_mul_of_nonneg_left h₃ hw.le]
  exact_mod_cast hv

theorem mass_lower {N h : ℕ} {L R : Finset ℕ}
    (hs : ∀ i ∈ L ×ˢ R, (ends (i.1+i.2)).card ≤ 2*free N h L R ∅ i) :
    total L R ≤ 2*mass N h L R := by
  apply le_trans (sum_le_sum hs)
  rw [← mul_sum]
  unfold free mass
  rw [sum_comm]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun c _ => solo_packing (L ×ˢ R) (cloud N h ∅ c))
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

noncomputable def restricted (A : ℝ) (B N j : ℕ) :=
  (Ioc N (2*N)).filter fun t => major A N t ∧
    (ordered (t-j+1)).card ≤ B*(ends t).card

theorem too_small {N h k B T : ℕ} {A : ℝ}
    (ha : 0 < A) (hh : 2 ≤ h)
    (hr : 60*A*(↑(16*B+2:ℕ):ℝ)^2*(k:ℝ)^2 ≤ (h:ℝ)^3)
    (ht : (h:ℝ)^2 * N < A*(k:ℝ)^2*T)
    (hu : T*(h/2) ≤ 20*N*(16*B+2)^2) : False := by
  have hv : (T:ℝ)*h ≤ 60*N*(↑(16*B+2:ℕ):ℝ)^2 := by
    exact_mod_cast (show T*h ≤ 60*N*(16*B+2)^2 by
      linarith only [hu,Nat.mul_le_mul_left T (show h ≤ 3*(h/2) by omega)])
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ A*(k:ℝ)^2),
    mul_lt_mul_of_pos_right ht (by positivity : (0:ℝ) < h),
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) N)]

theorem no_grid {A : ℝ} (ha : 0 < A) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 2 ≤ h → h^4 ≤ (order N)^3 →
      60*A*(↑(16*B+2:ℕ):ℝ)^2*(order N:ℝ)^2 ≤ (h:ℝ)^3 →
      ∀ j ≤ h/2, ∀ L R : Finset ℕ, L.card = h → R.card = h →
      (∀ l ∈ L, ∀ r ∈ R, l+r ∈ restricted A B N j) → False := by
  filter_upwards [retained ha] with N hs
  intro h hh hh' hr j hj L R hl hv hR
  have aux (i) (hi : i ∈ L ×ˢ R) :=
    mem_filter.mp (hR i.1 (mem_product.mp hi).1 i.2 (mem_product.mp hi).2)
  have hf : fits N L R := fun i hi => mem_Ioc.mp (aux i hi).1
  have hp := mass_lower (fun i hi => hs h hh' L R hf hl hv i hi (aux i hi).2.1)
  have hu := concentration (B := B) (j := j) (w := h/2) hf (by omega)
    ((radius hh').trans (Nat.log_le_self _ _)) (by omega) hp (fun i hi => (aux i hi).2.2)
  have ht := sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_product,hl,hv];positivity
    : 0 < (L ×ˢ R).card)) (fun i hi => (aux i hi).2.1)
  rw [sum_const,nsmul_eq_mul,card_product,hl,hv,Nat.cast_mul,← sq,← mul_sum,
    ← Nat.cast_sum] at ht
  exact too_small ha hh hr ht hu
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

theorem side_large : Tendsto side atTop atTop :=
  tendsto_atTop_mono (f := root) (fun _ => Nat.le_self_pow (by decide : 3 ≠ 0) _) root_tends

theorem rare {A : ℝ} (ha : 0 < A) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j ≤ side (order N)/2,
      (restricted A B N j).card * saving (order N) < N := by
  let M := 60*A*(↑(16*B+2:ℕ):ℝ)^2/320
  have hm : 0 < M := by unfold M;positivity
  filter_upwards [no_grid ha B,order_tends.eventually (room hm),
    order_tends.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    (root_tends.comp order_tends).eventually (eventually_ge_atTop 8),
    (side_large.comp order_tends).eventually (eventually_ge_atTop 2)]
    with N hf hr hk hn hu hh
  change 2 ≤ side (order N) at hh
  intro j hj
  by_contra! hd
  obtain ⟨L,R,hl,h₁,h₂⟩ := rectangle hn (by unfold saving;positivity)
    (show restricted A B N j ⊆ Ioc N (2*N) from filter_subset ..) hd (by omega)
    (capacity hn hk hu)
  apply hf (side (order N)) hh _ _ j hj L R hl h₁ h₂
  · unfold side
    rw [← pow_mul,mul_comm 3 4,pow_mul]
    exact Nat.pow_le_pow_left (root_low hk) _
  · unfold M at hr
    linarith only [hr]

noncomputable def falls (A : ℝ) (D N : ℕ) :=
  (Ioc N (2*N)).filter fun m => Four.High A m ∧
    (ordered m).card + D*(ordered (m+1)).card ≤ D*(ordered m).card

theorem offset {N D m : ℕ} {A : ℝ} (ha : 0 < A) (hd : 0 < D)
    (hk : 1 ≤ order N) (hm : m ∈ falls A D N) (ht : m + 2*D ≤ 2*N) :
    ∃ i < 2*D, m+i ∈ restricted (4*A*↑((2*D)^2 : ℕ)) ((2*D)^2) N i := by
  obtain ⟨hm,hh,hc⟩ := mem_filter.mp hm
  obtain ⟨hn,hu⟩ := mem_Ioc.mp hm
  obtain ⟨i,hi,he⟩ := Fall.big_end hd hc
  have h₀ : order m ≤ 2*order N := by
    have h₁ : order m ≤ Nat.log 2 (2*N) := Nat.log_mono_right hu
    rw [mul_comm 2 N,Nat.log_mul_base (by decide) (by omega)] at h₁
    change order m ≤ order N+1 at h₁
    omega
  have h₁ : ((ordered m).card:ℝ) ≤ ((2*D)^2 : ℕ)*(↑(ends (m+i)).card:ℝ) :=
    by exact_mod_cast he
  have h₂ : (order m:ℝ)^2 ≤ 4*(order N:ℝ)^2 := by
    have : (order m:ℝ) ≤ 2*order N := by exact_mod_cast h₀
    nlinarith only [pow_le_pow_left₀ (by positivity) this 2]
  refine ⟨i,hi,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_,?_⟩⟩
  · change (m:ℝ) < A*(order m:ℝ)^2*(ordered m).card at hh
    unfold major
    linarith only [hh,Nat.cast_le (α := ℝ) |>.mpr hn.le,
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ A*(order N:ℝ)^2),
      mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ A*(ordered m).card)]
  · rw [Nat.add_sub_cancel]
    exact (show (ordered (m+1)).card ≤ (ordered m).card by
      apply Nat.le_of_mul_le_mul_left _ hd
      omega).trans he
end A239428.Near

namespace A239428.Near
open A239428.Grid
open Finset Filter
open Triple (order order_tends)
open scoped Classical

theorem falls_rare {A : ℝ} (ha : 0 < A) {D : ℕ} (hd : 0 < D) :
    ∀ᶠ N : ℕ in atTop, (falls A D N).card * saving (order N) ≤ 4*D*N := by
  let B := (2*D)^2
  let C := 4*A*B
  have hC : 0 < C := by unfold C B;positivity
  filter_upwards [rare hC B,order_tends.eventually (eventually_ge_atTop 1),
    (side_large.comp order_tends).eventually (eventually_ge_atTop (4*D)),
    eventually_gt_atTop 0] with N hr hk hs hn
  change 4*D ≤ side (order N) at hs
  let F := fun i => (restricted C B N i).image (·-i)
  let Z := Ioc (2*N-2*D) (2*N)
  have ht : falls A D N ⊆ Z ∪ (range (2*D)).biUnion F := by
    intro m hm
    by_cases h : m+2*D ≤ 2*N
    · obtain ⟨i,hi,he⟩ := offset ha hd hk hm h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,
        mem_image.mpr ⟨m+i,he,Nat.add_sub_cancel m i⟩⟩)
    · have hu := mem_Ioc.mp (mem_filter.mp hm).1
      exact mem_union_left _ (mem_Ioc.mpr ⟨by omega,hu.2⟩)
  have h₀ : Z.card ≤ 2*D := by unfold Z; rw [Nat.card_Ioc];omega
  have h₁ (i) (hi : i ∈ range (2*D)) : (F i).card*saving (order N) ≤ N :=
    (Nat.mul_le_mul_right _ card_image_le).trans
      (hr i (by have := mem_range.mp hi;omega)).le
  have h₂ := sum_le_sum h₁
  rw [← sum_mul,sum_const,smul_eq_mul,card_range] at h₂
  have h₃ : saving (order N) ≤ N := by
    apply le_trans _ (Nat.pow_log_le_self 2 hn.ne')
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.div_le_self _ 2).trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (root_low hk)))
  have h₄ := (card_le_card ht).trans
    ((card_union_le ..).trans (Nat.add_le_add h₀ card_biUnion_le))
  linarith only [h₂,Nat.mul_le_mul_left (2*D) h₃,
    Nat.mul_le_mul_right (saving (order N)) h₄]
end A239428.Near

namespace A239428.Valley
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem advance {x : ℕ} (hx : (intervalCount x).Prime) (d : ℕ) :
    ∃ i ≤ d, (∀ j ≤ i, (intervalCount (x+j)).Prime) ∧ (i=d ∨ endsAt (x+i)) := by
  induction d with
  | zero => exact ⟨0,le_rfl,by simpa,Or.inl rfl⟩
  | succ d ih =>
    obtain ⟨i,hi,hg,he⟩ := ih
    rcases he with h|h
    · subst i
      by_cases hc : (intervalCount (x+d+1)).Prime
      · refine ⟨d+1,le_rfl,?_,Or.inl rfl⟩
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with he|he
        · rwa [he,← add_assoc]
        · exact hg j (by omega)
      · exact ⟨d,by omega,hg,Or.inr ⟨hg _ le_rfl,hc⟩⟩
    · exact ⟨i,by omega,hg,Or.inr h⟩

noncomputable def extended (m d : ℕ) :=
  (range (d+1)).biUnion fun i => (ordered (m+d)).image (·-i)

theorem cover (m d : ℕ) :
    ordered m ⊆ extended m d ∪
      ((range d ×ˢ range d).filter (fun z => z.1+z.2<d)).biUnion
        (fun z => (ends (m+z.1+z.2)).image (·-z.1)) := by
  intro x hx
  obtain ⟨hx,hy⟩ := mem_ordered.mp hx
  have := pos_of_good hy
  obtain ⟨i,hi,ha,h₁⟩ := advance hx d
  obtain ⟨j,hj,hb,h₂⟩ := advance hy d
  by_cases ht : d ≤ i+j
  · apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨i,mem_range.mpr (by omega),mem_image.mpr ⟨x+i,?_,by omega⟩⟩
    apply mem_ordered.mpr
    rw [show m+d-(x+i)=m-x+(d-i) by omega]
    exact ⟨ha _ le_rfl,hb _ (by omega)⟩
  · apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
      mem_range.mpr (by dsimp;omega)⟩,Nat.lt_of_not_ge ht⟩,
      mem_image.mpr ⟨x+i,?_,by dsimp;omega⟩⟩
    have h₃ := h₁.resolve_left (by omega)
    have h₄ := h₂.resolve_left (by omega)
    change x+i ∈ ends (m+i+j)
    rw [ends,mem_filter,mem_ordered,show m+i+j-(x+i)=m-x+j by omega]
    exact ⟨⟨h₃.1,h₄.1⟩,h₃,h₄⟩
end A239428.Valley

namespace A239428.Valley
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem last_end {m d : ℕ} (hd : 0 < d) :
    ∃ i < d, (ordered m).card ≤
      (d+1)*(ordered (m+d)).card + d^2*(ends (m+i)).card := by
  obtain ⟨i,hi,he⟩ := exists_max_image (range d) (fun i => (ends (m+i)).card)
    (by simp [hd.ne'])
  refine ⟨i,mem_range.mp hi,?_⟩
  have h₁ : (extended m d).card ≤ (d+1)*(ordered (m+d)).card := by
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum (fun j _ => card_image_le (f := fun x : ℕ => x-j)
      (s := ordered (m+d))))
    rw [sum_const,smul_eq_mul,card_range]
  apply le_trans (card_le_card (cover m d))
  apply le_trans (card_union_le ..)
  apply Nat.add_le_add h₁
  apply le_trans card_biUnion_le
  let H := (range d ×ˢ range d).filter (fun z => z.1+z.2<d)
  have h₂ : H.card ≤ d^2 := by
    apply le_trans (card_le_card (filter_subset ..))
    rw [card_product,card_range,sq]
  have h₃ (z) (hz : z ∈ H) :
      ((ends (m+z.1+z.2)).image (·-z.1)).card ≤ (ends (m+i)).card := by
    rw [add_assoc]
    exact card_image_le.trans (he _ (mem_range.mpr (mem_filter.mp hz).2))
  apply le_trans (sum_le_card_nsmul H _ _ h₃)
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ h₂

theorem low_tail {m d v : ℕ} (hd : 0 < d) (hv : d ≤ v) (hh : a (m+d) ≤ 1) :
    ∃ i < d, (ordered m).card ≤ 2*(v+1) + v^2*(ends (m+i)).card := by
  obtain ⟨i,hi,he⟩ := last_end (m := m) hd
  refine ⟨i,hi,he.trans (Nat.add_le_add ?_ ?_)⟩
  · rw [mul_comm 2]
    exact Nat.mul_le_mul (by omega) (ordered_small hh)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _)
end A239428.Valley

namespace A239428.Valley
open A239428.Grid
open Filter
open Triple (order order_tends)

def len (k : ℕ) := 2^(order k/64)
def width (k : ℕ) := (2^(order k/4-order k/64))^3

theorem len_pos (k : ℕ) : 0 < len k := by unfold len;positivity
theorem width_pos (k : ℕ) : 0 < width k := by unfold width;positivity

theorem len_tends : Tendsto len atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [order_tends.eventually (eventually_ge_atTop (64*b))] with k hk
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b ≤ order k / 64 by omega))

theorem len_root (k : ℕ) : len k ^ 16 ≤ root k := by
  rw [len,root,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem size_eq (k : ℕ) : len k ^ 3 * width k = side k := by
  rw [len,width,← mul_pow,← pow_add,show order k/64+(order k/4-order k/64)=order k/4 by omega]
  rfl

theorem width_le (k : ℕ) : width k ≤ side k :=
  (Nat.le_mul_of_pos_left _ (pow_pos (len_pos k) 3)).trans (size_eq k).le

theorem side_small {k : ℕ} (hk : 0 < k) : side k^4 ≤ k^3 := by
  unfold side
  rw [← pow_mul,mul_comm 3 4,pow_mul]
  exact Nat.pow_le_pow_left (root_low hk) _

theorem sizes {k : ℕ} (hk : 0 < k) :
    len k^3 ≤ k ∧ width k ≤ k ∧ width k ^ 4 ≤ k^3 := by
  have ht := Ramp.radius (side_small hk)
  have hh := width_le k
  exact ⟨(Nat.le_mul_of_pos_right _ (width_pos k)).trans ((size_eq k).le.trans ht),
    hh.trans ht,(Nat.pow_le_pow_left hh _).trans (side_small hk)⟩

theorem enough_space {A : ℝ} (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, 80*A*(k:ℝ)^2 * (len k:ℝ)^4 ≤ (width k:ℝ)^3 := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp len_tends).eventually
    (eventually_ge_atTop (20480*A))] with k hk
  change 20480*A ≤ (len k:ℝ) at hk
  have hv : 1 ≤ (len k:ℝ) := by exact_mod_cast len_pos k
  have hu : (len k:ℝ)^16 ≤ root k := by exact_mod_cast len_root k
  have ht : (k:ℝ) ≤ 16*(root k:ℝ)^4 := by exact_mod_cast root_high k
  have hs : (len k:ℝ)^3*width k = (root k:ℝ)^3 := by
    exact_mod_cast (show len k ^ 3 * width k = root k ^ 3 from size_eq k)
  have hm : 20480*A*(len k:ℝ)^13 ≤ root k :=
    (mul_le_mul_of_nonneg_right hk (by positivity)).trans (by
      rw [← pow_succ']
      exact (pow_le_pow_right₀ hv (by decide : 14 ≤ 16)).trans hu)
  apply le_of_mul_le_mul_left _ (show 0 < (len k:ℝ)^9 by positivity)
  linarith only [congrArg (fun x : ℝ => x^3) hs,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ (root k:ℝ)^8 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
      (by positivity : 0 ≤ A*(len k:ℝ)^13)]
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order order_tends depth large)

theorem plain {A : ℝ} (_ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, A * (order N:ℝ)^3 * depth (order N) ≤ N := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp order_tends).eventually
      (eventually_ge_atTop A),eventually_gt_atTop 0] with N hk he hn
  let k := order N
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold large at this
    unfold k
    omega
  have hp := (Nat.pow_le_pow_right (show 0 < depth k from
    lt_of_lt_of_le (show 0 < k by unfold k;omega) hd) (by decide : 5 ≤ 80)).trans (Triple.depth_pow hn)
  change A ≤ (k:ℝ) at he
  change A * (k:ℝ)^3 * depth k ≤ N
  have hd' : (k:ℝ) ≤ depth k := by exact_mod_cast hd
  calc
    _ ≤ (depth k:ℝ) * (depth k:ℝ)^3 * depth k := by gcongr;exact he.trans hd'
    _ = (depth k:ℝ)^5 := by ring
    _ ≤ _ := by exact_mod_cast hp

theorem scaled_thin {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ v h t : ℕ, v ≤ order N → h ≤ order N →
    (v*h)^4 ≤ (order N)^3 → h ≤ t → t ≤ 2*N →
    A*(order N:ℝ)^2*v*(thin t h).card ≤ N := by
  filter_upwards [plain (by positivity : 0 < 12*A),
    sieve_error (by positivity : 0 < 4*A),
    order_tends.eventually (eventually_ge_atTop 1600)] with N hp he hk
  intro v h t hv hh hs hl hu
  let k := order N
  change h ≤ k at hh
  change v ≤ k at hv
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold large at this
    unfold k
    omega
  have ht := he (v*h) hs
  rw [Nat.cast_mul] at ht
  obtain ⟨s,hs⟩ := Four.canonical hk hh
  have hw := candidates_bound s.toSettings hl (by omega)
  have hg := Nat.cast_le (α := ℝ) |>.mpr (thin_count t h (depth k))
  push_cast at hg
  have h₁ : (depth k:ℝ)+h+1 ≤ 3*depth k := by exact_mod_cast
    (show depth k+h+1 ≤ 3*depth k by omega)
  have h₂ : (v:ℝ) ≤ k := by exact_mod_cast hv
  change ((thin t h).card:ℝ) ≤ 2*(↑(depth k)+(h:ℝ)+1)+2*(candidates (depth k) t h).card at hg
  have h₃ : ((thin t h).card:ℝ) ≤ 6*(depth k:ℝ) + 16*h*err3 N := by
    change ((candidates (depth k) t h).card:ℝ) ≤ 8*h*err3 N at hw
    linarith only [hg,hw,h₁]
  change 4*A*(k:ℝ)^2 * (8*((v:ℝ)*h)*err3 N) ≤ N at ht
  change 12*A*(k:ℝ)^3 * depth k ≤ N at hp
  change A*(k:ℝ)^2*(v:ℝ)*(thin t h).card ≤ N
  linarith only [hp,ht,mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ A*(k:ℝ)^2*(v:ℝ)),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ A*(k:ℝ)^2*depth k)]

theorem weighted_thin {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ t, N < t → t ≤ 2*N →
      A * (order N:ℝ)^2 * (len (order N):ℝ)^3 *
        (thin t (width (order N))).card ≤ N := by
  filter_upwards [scaled_thin ha,order_tends.eventually (eventually_gt_atTop 0)]
    with N h hk
  intro t hl hu
  obtain ⟨hv,hh,_⟩ := sizes hk
  rw [← Nat.cast_pow (len (order N)) 3]
  apply h _ _ _ hv hh _ (hh.trans ((Nat.log_le_self 2 N).trans hl.le)) hu
  rw [size_eq]
  exact side_small hk
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset Filter
open Triple (order order_tends depth)
open scoped Classical

def shifts (R : Finset ℕ) (q : ℕ) := R.image (·+(q-1))

noncomputable def poles (A : ℝ) (N q : ℕ) :=
  (Ioc N (2*N)).filter fun t => (N:ℝ) < 2*A*(order N:ℝ)^2 *
    (len (order N):ℝ)^3*(ends t).card ∧ a (t+q) ≤ 1

def rectangleAt (A : ℝ) (N q : ℕ) (L R : Finset ℕ) :=
  ∀ l ∈ L, ∀ r ∈ R, l+r ∈ poles A N q

theorem endpoints {A : ℝ} {N q : ℕ} {L R : Finset ℕ} {i : Cell}
    (hf : rectangleAt A N q L R) (hi : i ∈ L ×ˢ R) :
    (N < i.1+i.2 ∧ i.1+i.2 ≤ 2*N) ∧ (N:ℝ) < 2*A*(order N:ℝ)^2 *
    (len (order N):ℝ)^3*(ends (i.1+i.2)).card ∧ a (i.1+i.2+q) ≤ 1 := by
  have hh := mem_filter.mp (hf _ (mem_product.mp hi).1 _ (mem_product.mp hi).2)
  exact ⟨mem_Ioc.mp hh.1,hh.2⟩

theorem remaining {A : ℝ} {N h q : ℕ} {L R : Finset ℕ} {i : Cell}
    (hf : rectangleAt A N q L R) (hq : 0 < q) (hr : R.card = h) (hi : i ∈ L ×ˢ R) :
    (ends (i.1+i.2)).card ≤ (rows N h (shifts R q) i.1 i.2).card +
      (thin (i.1+i.2) h).card + (2*depth (order N) + 2*h) := by
  let t := i.1+i.2
  let T := shifts R q
  have he (j) (hj : j ∈ T) : (ordered (i.1+j+1)).card ≤ 2 := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    rw [show i.1+(r+(q-1))+1=i.1+r+q by omega]
    exact ordered_small (mem_filter.mp (hf _ (mem_product.mp hi).1 r hr)).2.2
  have ht : (T.biUnion (fun j => ordered (i.1+j+1))).card ≤ 2*h := by
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_card_nsmul T _ 2 he)
    rw [smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (card_image_le.trans hr.le)
  let I := range (depth (order N))
  have hd : (Grid.discard N T i.1 i.2).card ≤ 2*depth (order N)+2*h := by
    apply le_trans (card_union_le ..)
    apply Nat.add_le_add _ ht
    apply le_trans (card_union_le ..)
    have : (Triple.reflectAt t I).card ≤ depth (order N) := card_image_le.trans (card_range _).le
    change I.card+(Triple.reflectAt t I).card ≤ _
    unfold I at *
    rw [card_range]
    omega
  have hh : ends t ⊆ thick t h ∪ thin t h := by
    intro x hx
    simp only [thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  have h₁ := (card_le_card hh).trans (card_union_le ..)
  have h₂ := le_card_sdiff (Grid.discard N T i.1 i.2) (thick t h)
  change (ends t).card ≤ (thick t h \ Grid.discard N T i.1 i.2).card + (thin t h).card + _
  omega
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

noncomputable def points (N h q : ℕ) (L R : Finset ℕ) (c : Color) :=
  (L ×ˢ R).biUnion (cloud N h (shifts R q) c)

theorem gap {A : ℝ} {N h q u v : ℕ} {L R : Finset ℕ} {c : Color}
    (hf : rectangleAt A N q L R) (hq : 0 < q)
    (hu : u ∈ points N h q L R c) (hv : v ∈ points N h q L R c)
    (hlt : u < v) (he : u%q=v%q) : u+h < v := by
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  obtain ⟨_,x,y,_,_,hy,_,_,_,_,hd,_⟩ := label_info (endpoints hf hi).1.2 hu
  obtain ⟨_,a,b,_,ha,_,_,_,_,_,_,hp,hn⟩ := label_info (endpoints hf hj).1.2 hv
  have ht : q ≤ v-u := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hlt.le).mp he)
  by_contra! hh
  apply hn (i.2+(q-1)) (mem_image.mpr ⟨i.2,(mem_product.mp hi).2,rfl⟩)
  apply mem_ordered.mpr
  exact ⟨hp,by rw [show j.1+(i.2+(q-1))+1-a=y-(v-u-q) by omega];exact hd _ (by omega)⟩

theorem packing {A : ℝ} {N h q : ℕ} {L R : Finset ℕ} (c : Color)
    (hf : rectangleAt A N q L R) (hq : 0 < q) (hh : h ≤ N) :
    (points N h q L R c).card * h ≤ 5*N*q := by
  let U := points N h q L R c
  let f := fun z : ℕ × ℕ => (z.1+z.2,z.1%q)
  have hm : Set.MapsTo f ↑(U ×ˢ range h) ↑(range (5*N) ×ˢ range q) := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
    have he := (label_info (endpoints hf hi).1.2 hu).1
    have ht := mem_range.mp hv
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [f];omega),mem_range.mpr (Nat.mod_lt _ hq)⟩
  have hi : Set.InjOn f ↑(U ×ˢ range h) := by
    intro z hz w hw he
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨hu',hv'⟩ := mem_product.mp hw
    have := mem_range.mp hv
    have := mem_range.mp hv'
    simp only [f,Prod.mk.injEq] at he
    rcases lt_trichotomy z.1 w.1 with h₀|h₀|h₀
    · have := gap hf hq hu hu' h₀ he.2
      omega
    · exact Prod.ext h₀ (by omega)
    · have := gap hf hq hu' hu h₀ he.2.symm
      omega
  have ht := card_le_card_of_injOn _ hm hi
  rw [card_product,card_product,card_range,card_range,card_range] at ht
  exact ht

theorem pack_total {A : ℝ} {N h q : ℕ} {L R : Finset ℕ}
    (hf : rectangleAt A N q L R) (hq : 0 < q) (hh : h ≤ N) :
    (∑ i ∈ L ×ˢ R, free N h L R (shifts R q) i) * h ≤ 20*N*q := by
  unfold free
  rw [sum_comm,sum_mul]
  have he (c : Color) (_ : c ∈ univ) :=
    (Nat.mul_le_mul_right h (solo_packing (L ×ˢ R)
      (cloud N h (shifts R q) c))).trans (packing c hf hq hh)
  apply le_trans (sum_le_sum he)
  rw [sum_const,smul_eq_mul,show (univ : Finset Color).card = 4 by decide]
  exact le_of_eq (by ring)
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order order_tends depth)

theorem bill_scale (N k : ℕ) :
    (len k:ℝ)^3 * bill N (width k) ≤ bill N (side k) := by
  rw [← size_eq k,bill,bill,Nat.cast_mul,Nat.cast_pow]
  have ht : 1 ≤ (len k:ℝ) := by exact_mod_cast len_pos k
  have hh : (len k:ℝ)^3 ≤ ((len k:ℝ)^3)^2 := le_self_pow₀ (one_le_pow₀ ht) (by decide)
  have he : 0 ≤ err4 N := by unfold err4 Four.error;positivity
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (width k:ℝ)^2*err4 N by positivity)]

theorem weighed {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, let k := order N
      ∀ t, N < t → t ≤ 2*N →
        A*(k:ℝ)^2 * (len k:ℝ)^3 *
        ((thin t (width k)).card + (2*(depth k:ℝ)+2*width k) + 4*bill N (width k)) ≤ N := by
  filter_upwards [plain (by positivity : 0 < 16*A),small_bill ha,
    weighted_thin (by positivity : 0 < 4*A),order_tends.eventually
    (eventually_ge_atTop 1600)] with N hp hb ht hk
  intro k t hl hu
  have hk' : 0 < k := by unfold k;omega
  obtain ⟨hv,hh,_⟩ := sizes hk'
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold Triple.large at this
    unfold k
    omega
  have h₁ : (len k:ℝ)^3 * (2*(depth k:ℝ)+2*width k) ≤ k*(4*(depth k:ℝ)) := by
    exact_mod_cast Nat.mul_le_mul hv
      (show 2*depth k+2*width k ≤ 4*depth k by omega)
  have h₂ := mul_le_mul_of_nonneg_left (bill_scale N k)
    (by positivity : 0 ≤ A*(k:ℝ)^2)
  have h₃ := ht t hl hu
  have h₄ := hb _ (side_small hk')
  change 16*A*(k:ℝ)^3*depth k ≤ N at hp
  change 4*A*(k:ℝ)^2*(len k:ℝ)^3*(thin t (width k)).card ≤ N at h₃
  change 64*A*(k:ℝ)^2*bill N (side k) ≤ N at h₄
  linarith only [hp,h₂,h₃,h₄,Nat.cast_nonneg (α := ℝ) N,
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ A*(k:ℝ)^2)]
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order order_tends depth)
open scoped Classical

theorem no_rectangle {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, let k := order N
      ∀ q, 0 < q → q ≤ len k → ∀ L R : Finset ℕ,
        L.card = width k → R.card = width k → ¬ rectangleAt A N q L R := by
  filter_upwards [order_tends.eventually (enough_space ha),order_tends.eventually
    (eventually_ge_atTop 1600),weighed (by positivity : 0 < 4*A)] with N hs hk hw
  intro k q hq hq' L R hl hr hf
  let h := width k
  let v := len k
  let F := free N h L R (shifts R q)
  have hp : 0 < h := width_pos _
  have h₁ : h ≤ N := (sizes (by unfold k;omega : 0 < k)).2.1.trans (Nat.log_le_self _ _)
  have h₂ (i) (hi : i ∈ L ×ˢ R) : (N:ℝ) < 4*A*(k:ℝ)^2*(v:ℝ)^3*F i := by
    obtain ⟨⟨ht,hu⟩,he,_⟩ := endpoints hf hi
    have hm := Nat.cast_le (α := ℝ) |>.mpr (remaining hf hq hr hi)
    push_cast at hm
    have hb := row_bill (T := shifts R q) hk (fun _ hj => (endpoints hf hj).1.2) hl hr hi
    have hg := hw _ ht hu
    have ha' : 0 ≤ A*(k:ℝ)^2*(v:ℝ)^3 := by positivity
    unfold F h v k at *
    linarith only [he,hg,mul_le_mul_of_nonneg_left hm ha',
      mul_le_mul_of_nonneg_left hb ha']
  have ht := sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_product,hl,hr];exact Nat.mul_pos hp hp
    : 0 < (L ×ˢ R).card)) h₂
  rw [sum_const,nsmul_eq_mul,card_product,hl,hr,Nat.cast_mul,← sq,← mul_sum,
    ← Nat.cast_sum] at ht
  have hu : ((↑(∑ i ∈ L ×ˢ R, F i : ℕ)):ℝ) * h ≤ 20*N*(v:ℝ) := by
    exact_mod_cast (pack_total hf hq h₁).trans (Nat.mul_le_mul_left (20*N) hq')
  change 80*A*(k:ℝ)^2*(v:ℝ)^4 ≤ (h:ℝ)^3 at hs
  change (h:ℝ)^2*N < _ at ht
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) N),
    mul_lt_mul_of_pos_right ht (by positivity : (0:ℝ)<h),
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ A*(k:ℝ)^2*(v:ℝ)^3)]
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset Filter
open Triple (order order_tends depth)
open scoped Classical

theorem rare_poles {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ q, 0 < q → q ≤ len (order N) →
      (poles A N q).card * saving (order N) < N := by
  filter_upwards [no_rectangle ha,order_tends.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0,(root_tends.comp order_tends).eventually (eventually_ge_atTop 8)]
    with N hf hk hn hu
  intro q hq hq'
  by_contra! hd
  have hc : width (order N) * (6*saving (order N))^width (order N) ≤ N := by
    apply le_trans _ (capacity hn hk hu)
    exact Nat.mul_le_mul (width_le _) (Nat.pow_le_pow_right
      (by unfold saving;positivity) (width_le _))
  obtain ⟨L,R,hl,hr,he⟩ := rectangle hn (by unfold saving;positivity)
    (show poles A N q ⊆ Ioc N (2*N) from filter_subset ..) hd (width_pos _) hc
  exact hf q hq hq' L R hl hr he

theorem light {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, let k := order N
      4*A*(k:ℝ)^2*len k*(↑(len k)+1) ≤ N := by
  filter_upwards [plain (by positivity : 0 < 8*A),
    order_tends.eventually (eventually_ge_atTop 1600)] with N hp hk
  intro k
  have hv : len k ≤ k := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    (sizes (show 0 < k by unfold k;omega)).1
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold Triple.large at this
    unfold k
    omega
  have hh : (len k:ℝ) * (↑(len k)+1) ≤ k*(2*(depth k:ℝ)) := by
    have := len_pos k
    exact_mod_cast Nat.mul_le_mul hv (show len k+1 ≤ 2*depth k by omega)
  change 8*A*(k:ℝ)^3*depth k ≤ N at hp
  linarith only [hp,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A*(k:ℝ)^2)]

noncomputable def irregular (A : ℝ) (N : ℕ) :=
  (Ioc N (2*N)).filter fun n => a n ≤ 1 ∧ ∃ d, 1 ≤ d ∧ d ≤ len (order N) ∧
    (N:ℝ) < A*(order N:ℝ)^2*len (order N)*(ordered (n-d)).card

theorem shift_to_pole {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ irregular A N, N + len (order N) < n →
      ∃ q ∈ Icc 1 (len (order N)), n-q ∈ poles A N q := by
  filter_upwards [light ha] with N hp
  intro n hn hl
  obtain ⟨ht,he,d,hd,hu,hm⟩ := mem_filter.mp hn
  let v := len (order N)
  have hh := (mem_Ioc.mp ht).2
  obtain ⟨i,hi,hi'⟩ := low_tail (m := n-d) hd hu (by rwa [Nat.sub_add_cancel (by omega)])
  let q := d-i
  refine ⟨q,mem_Icc.mpr ⟨by unfold q;omega,by unfold q;omega⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold q;omega,by omega⟩,?_,?_⟩⟩
  · have h₀ := Nat.cast_le (α := ℝ) |>.mpr hi'
    rw [show n-d+i=n-q by unfold q;omega] at h₀
    push_cast at h₀
    dsimp only at hp
    linarith only [hp,hm,mul_le_mul_of_nonneg_left h₀
      (show 0 ≤ A*(order N:ℝ)^2*len (order N) by positivity)]
  · rwa [Nat.sub_add_cancel (by unfold q;omega)]
end A239428.Valley

namespace A239428.Valley
open A239428.Grid OMA.S_oeis_a239428
open Finset Filter
open Triple (order order_tends)
open scoped Classical

theorem saving_le {N : ℕ} (hn : 0 < N) (hk : 0 < order N) : saving (order N) ≤ N :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.div_le_self _ 2).trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
      (root_low hk)))).trans (Nat.pow_log_le_self 2 hn.ne')

theorem rare {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, (irregular A N).card * saving (order N) ≤ 2*len (order N)*N := by
  filter_upwards [shift_to_pole ha,rare_poles ha,order_tends.eventually
    (eventually_gt_atTop 0),eventually_gt_atTop 0] with N ht hp hk hn
  let v := len (order N)
  let F := fun q => (poles A N q).image (·+q)
  have hs : irregular A N ⊆ Ioc N (N+v) ∪ (Icc 1 v).biUnion F := by
    intro n h
    by_cases hl : N+v < n
    · obtain ⟨q,hq,he⟩ := ht _ h hl
      have hq' : q ≤ v := (mem_Icc.mp hq).2
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,
        mem_image.mpr ⟨n-q,he,Nat.sub_add_cancel (by omega)⟩⟩)
    · exact mem_union_left _ (mem_Ioc.mpr
        ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,by omega⟩)
  have h₁ := (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add
    (le_refl _) card_biUnion_le))
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at h₁
  have h₂ (q) (h : q ∈ Icc 1 v) : (F q).card*saving (order N) ≤ N :=
    (Nat.mul_le_mul_right _ card_image_le).trans
      (hp _ (mem_Icc.mp h).1 (mem_Icc.mp h).2).le
  have h₃ := sum_le_sum h₂
  rw [← sum_mul,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at h₃
  change (irregular A N).card * saving (order N) ≤ 2*v*N
  linarith only [h₃,Nat.mul_le_mul_right (saving (order N)) h₁,
    Nat.mul_le_mul_left v (saving_le hn hk)]

theorem alternative {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∃ D ⊆ Ioc N (2*N),
      D.card * saving (order N) ≤ 2*len (order N)*N ∧
      ∀ n ∈ Ioc N (2*N), n ∉ D → a n ≤ 1 →
      ∀ d ∈ Icc 1 (len (order N)),
        A*(order N:ℝ)^2*len (order N)*(ordered (n-d)).card ≤ N := by
  filter_upwards [rare ha] with N hn
  refine ⟨irregular A N,filter_subset ..,hn,?_⟩
  intro n hn hh hc d hd
  by_contra! h
  exact hh (mem_filter.mpr ⟨hn,hc,d,(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,h⟩)
end A239428.Valley

namespace A239428.Fan
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

abbrev Index := Σ _ : ℕ, Σ _ : ℕ, ℕ

def basket (n d : ℕ) (F : ℕ → Finset ℕ) : Finset Index :=
  (Icc 1 d).sigma (fun i => (range (d+1-i)).sigma (fun _ => F (n-i)))

def value (z : Index) := z.2.2-z.2.1

def weighted (n d : ℕ) (F : ℕ → Finset ℕ) :=
  ∑ i ∈ Icc 1 d, (d+1-i)*(F (n-i)).card

theorem basket_size (n d : ℕ) (F : ℕ → Finset ℕ) :
    (basket n d F).card = weighted n d F := by
  simp [basket,card_sigma,weighted]

noncomputable def profile (n d : ℕ) := weighted n d ends
noncomputable def cost (n d : ℕ) := weighted n d (fun m => thin m d)

theorem upper {n d : ℕ} (hd : d ≤ n) :
    (ordered (n-d)).card ≤ (d+1)*(ordered n).card + profile n d := by
  have he : (Valley.extended (n-d) d).card ≤ (d+1)*(ordered n).card := by
    unfold Valley.extended
    rw [Nat.sub_add_cancel hd]
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum (fun i _ => card_image_le (s := ordered n) (f := fun x : ℕ => x-i)))
    rw [sum_const,smul_eq_mul,card_range]
  have hs : ordered (n-d) ⊆ Valley.extended (n-d) d ∪ (basket n d ends).image value := by
    intro x hx
    rcases mem_union.mp (Valley.cover (n-d) d hx) with h|h
    · exact mem_union_left _ h
    obtain ⟨⟨a,b⟩,hab,h⟩ := mem_biUnion.mp h
    have ht : a+b<d := (mem_filter.mp hab).2
    obtain ⟨y,hy,hx⟩ := mem_image.mp h
    apply mem_union_right
    let i := d-(a+b)
    refine mem_image.mpr ⟨⟨i,a,y⟩,mem_sigma.mpr ⟨mem_Icc.mpr
      ⟨by change 1 ≤ i;unfold i;omega,by change i ≤ d;unfold i;omega⟩,
      mem_sigma.mpr ⟨mem_range.mpr ?_,?_⟩⟩,hx⟩
    · change a < d+1-i
      unfold i
      omega
    · change y ∈ ends (n-i)
      rw [show n-i=n-d+a+b by unfold i;omega]
      exact hy
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add he (card_image_le.trans (basket_size ..).le)))

theorem criterion (h : ∀ n > 1000001, ∃ d ≤ n,
    2*(d+1)+profile n d < (ordered (n-d)).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  obtain ⟨d,hd,he⟩ := h n hi
  by_contra! hc
  have ht := upper hd
  linarith only [ht,he,Nat.mul_le_mul_left (d+1) (ordered_small hc)]
end A239428.Fan

namespace A239428.Fan
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem unique_end {d x y z : ℕ}
    (hx : endsAt x ∧ deep d x) (hy : endsAt y ∧ deep d y)
    (hh : z ≤ x ∧ x ≤ z+d) (hh' : z ≤ y ∧ y ≤ z+d) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · have := spacing hx.1 hy.2 h
    omega
  · exact h
  · have := spacing hy.1 hx.2 h
    omega

noncomputable def full (d m : ℕ) := thick m d

theorem trace_info {n d i a x : ℕ} (hd : d ≤ n)
    (hx : (⟨i,a,x⟩ : Index) ∈ basket n d (full d)) :
    x-a ∈ ordered (n-d) ∧
    (endsAt x ∧ deep d x) ∧ (x-a ≤ x ∧ x ≤ x-a+d) ∧
    (endsAt (n-i-x) ∧ deep d (n-i-x)) ∧
    (n-d-(x-a) ≤ n-i-x ∧ n-i-x ≤ n-d-(x-a)+d) ∧
    i+x ≤ n ∧ a ≤ x := by
  obtain ⟨hi,h⟩ := mem_sigma.mp hx
  obtain ⟨ha,h⟩ := mem_sigma.mp h
  change x ∈ thick (n-i) d at h
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨_,h₃,h₄⟩ := mem_filter.mp he
  have hi : 1 ≤ i ∧ i ≤ d := mem_Icc.mp hi
  have ha : a < d+1-i := mem_range.mp ha
  have ht := deep_gt h₁
  have hu := deep_gt h₂
  refine ⟨mem_ordered.mpr ⟨h₁ _ (by omega),?_⟩,⟨h₃,h₁⟩,⟨by omega,by omega⟩,
    ⟨h₄,h₂⟩,⟨by omega,by omega⟩,by omega,by omega⟩
  rw [show n-d-(x-a)=n-i-x-(d-i-a) by omega]
  exact h₂ _ (by omega)

theorem full_bound {n d : ℕ} (hd : d ≤ n) :
    weighted n d (full d) ≤ (ordered (n-d)).card := by
  rw [← basket_size]
  apply card_le_card_of_injOn value
  · rintro ⟨i,a,x⟩ hx
    exact (trace_info hd hx).1
  rintro ⟨i,a,x⟩ hx ⟨j,b,y⟩ hy he
  change x-a=y-b at he
  obtain ⟨_,hx,h₁,hx',h₂,h₃,h₄⟩ := trace_info hd hx
  obtain ⟨_,hy,g₁,hy',g₂,g₃,g₄⟩ := trace_info hd hy
  rw [he] at h₁ h₂
  have hu := unique_end hx hy h₁ g₁
  have hv := unique_end hx' hy' h₂ g₂
  have : a=b := by omega
  have : i=j := by omega
  subst y b j
  rfl

theorem lower {n d : ℕ} (hd : d ≤ n) :
    profile n d ≤ (ordered (n-d)).card + cost n d := by
  apply le_trans _ (Nat.add_le_add_right (full_bound hd) _)
  unfold profile cost weighted
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hs : ends (n-i) ⊆ full d (n-i) ∪ thin (n-i) d := by
    intro x hx
    simp only [full,thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le ..))
end A239428.Fan

namespace A239428.Fan
open OMA.S_oeis_a239428 A239428.Ramp
open Finset Filter
open Triple (order order_tends count)

theorem largest {n d : ℕ} (hd : 0 < d) :
    ∃ i ∈ Icc 1 d, cost n d ≤ d^2*(thin (n-i) d).card := by
  obtain ⟨i,hi,he⟩ := exists_max_image (Icc 1 d) (fun j => (thin (n-j) d).card)
    ⟨d,mem_Icc.mpr ⟨hd,le_rfl⟩⟩
  have ht (j) (hj : j ∈ Icc 1 d) :
      (d+1-j)*(thin (n-j) d).card ≤ d*(thin (n-i) d).card :=
    Nat.mul_le_mul (by have := mem_Icc.mp hj;omega) (he j hj)
  refine ⟨i,hi,(sum_le_sum ht).trans ?_⟩
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_assoc,sq]

theorem small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d^4 ≤ order n →
      A * (order n:ℝ)^2 * cost n d ≤ n := by
  filter_upwards [Valley.scaled_thin ha,order_tends.eventually
    (eventually_ge_atTop 1600)] with n h hk
  intro d hd
  rcases Nat.eq_zero_or_pos d with he|he
  · simp [he,cost,weighted]
  obtain ⟨i,hi,h₁⟩ := largest (n := n) he
  have ht := Triple.radius_le hd
  have hv := (Nat.pow_le_pow_right he (by decide : 2 ≤ 4)).trans hd
  have hn := (Four.canonical hk ht).2
  have hi' := mem_Icc.mp hi
  have h₂ := h (d^2) d (n-i) hv ht (by
    rw [← pow_succ,← pow_mul,mul_comm 3 4,pow_mul]
    exact Nat.pow_le_pow_left hd _) (by omega) (by omega)
  rw [mul_assoc,Nat.cast_pow] at h₂
  exact le_trans (mul_le_mul_of_nonneg_left
    (show (cost n d:ℝ) ≤ (d:ℝ)^2*(thin (n-i) d).card by exact_mod_cast h₁) (by positivity)) h₂

theorem approx {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ d : ℕ, d^4 ≤ order n →
      A * (order n:ℝ)^2 * |count (n-d) - profile n d| ≤ n := by
  filter_upwards [small ha,Triple.plain_small ha,order_tends.eventually
    (eventually_ge_atTop 1600)] with n h hp hk
  intro he d hd
  have hd' := Triple.radius_le hd
  have h₁ : d ≤ n := hd'.trans (Nat.log_le_self _ _)
  rcases le_total (count (n-d)) (profile n d) with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    have ht : (profile n d:ℝ) ≤ count (n-d)+cost n d := by unfold count;exact_mod_cast lower h₁
    exact (mul_le_mul_of_nonneg_left (by linarith : -(count (n-d)-profile n d) ≤ cost n d)
      (by positivity)).trans (h d hd)
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    have ht := upper h₁
    have hs : (ordered (n-d)).card ≤ (d+1)*2 + profile n d :=
      ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ordered_small he)) _)
    have hu : count (n-d) ≤ ((d:ℝ)+1)*2 + profile n d := by unfold count;exact_mod_cast hs
    have hr := Triple.deep_enough hk
    unfold Triple.large at hr
    have hv : (d:ℝ) ≤ Triple.depth (order n) := by exact_mod_cast (show d ≤ Triple.depth (order n) by omega)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hp d hd)
    linarith
end A239428.Fan

namespace A239428.Fan
open A239428.Ramp
open Finset

theorem hinge {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (i : ℕ) :
    (c-a)*(b+1-i) ≤ (c-b)*(a+1-i) + (b-a)*(c+1-i) := by
  by_cases h : i ≤ b+1
  · have h₁ : (c-b)*(b+1-i) ≤ (c-b)*(a+1-i+(b-a)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h₂ : (b-a)*((b+1-i)+(c-b)) = (b-a)*(c+1-i) := by congr 1; omega
    rw [show c-a=(c-b)+(b-a) by omega]
    linarith only [h₁,h₂]
  · rw [Nat.sub_eq_zero_of_le (by omega : b+1 ≤ i),mul_zero]
    exact Nat.zero_le _

theorem padded (n : ℕ) {d c : ℕ} (hd : d ≤ c) :
    profile n d = ∑ i ∈ Icc 1 c, (d+1-i)*(ends (n-i)).card := by
  apply sum_subset (Icc_subset_Icc_right hd)
  intro i hi hi'
  have := mem_Icc.mp hi
  rw [mem_Icc] at hi'
  rw [Nat.sub_eq_zero_of_le (by omega : d+1 ≤ i),zero_mul]

theorem convex (n : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (c-a)*profile n b ≤ (c-b)*profile n a + (b-a)*profile n c := by
  rw [padded n hbc,padded n (hab.trans hbc),padded n (le_refl c),
    mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ (hinge hab hbc i)

theorem convex_real (n : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((c:ℝ)-a)*profile n b ≤ ((c:ℝ)-b)*profile n a + ((b:ℝ)-a)*profile n c := by
  have ht := Nat.cast_le (α := ℝ) |>.mpr (convex n hab hbc)
  rwa [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab,
    Nat.cast_sub hbc,Nat.cast_sub (hab.trans hbc)] at ht
end A239428.Fan

namespace A239428.Fan
open OMA.S_oeis_a239428
open Finset Filter
open Triple (order count)

theorem chord {n u v w : ℕ} (hu : u ≤ v) (hv : v ≤ w) (hw : w ≤ n) :
    (w-u)*(ordered (n-v)).card ≤
      (w-v)*((ordered (n-u)).card+cost n u) +
      (v-u)*((ordered (n-w)).card+cost n w) +
      (w-u)*(v+1)*(ordered n).card := by
  have h₀ := Nat.mul_le_mul_left (w-u) (upper (hv.trans hw))
  have h₁ := Nat.mul_le_mul_left (w-v) (lower (hu.trans (hv.trans hw)))
  have h₂ := Nat.mul_le_mul_left (v-u) (lower hw)
  linarith only [h₀,h₁,h₂,convex n hu hv]

noncomputable def excess (n u v w : ℕ) :=
    ((w:ℝ)-u)*count (n-v)-((w:ℝ)-v)*count (n-u)-((v:ℝ)-u)*count (n-w)

theorem below_chord {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ u v w : ℕ, u ≤ v → v ≤ w → w^4 ≤ order n →
      A*(order n:ℝ)^2*excess n u v w ≤ ((w:ℝ)-u)*n := by
  filter_upwards [approx (by positivity : 0 < 2*A)] with n h
  intro hn u v w hu hv hw
  have h₁ : (u:ℝ) ≤ v := by exact_mod_cast hu
  have h₂ : (v:ℝ) ≤ w := by exact_mod_cast hv
  let B := A*(order n:ℝ)^2
  have hb : 0 ≤ B := by unfold B;positivity
  have he (i : ℕ) (hi : i ≤ w) :
      -(n:ℝ) ≤ 2*B*(count (n-i)-profile n i) ∧ 2*B*(count (n-i)-profile n i) ≤ n := by
    rw [← abs_le,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*B)]
    unfold B
    rw [← mul_assoc 2 A]
    exact h hn i ((Nat.pow_le_pow_left hi 4).trans hw)
  have he₁ := mul_le_mul_of_nonneg_left (he u (hu.trans hv)).1 (sub_nonneg.mpr h₂)
  have he₂ := mul_le_mul_of_nonneg_left (he v hv).2 (sub_nonneg.mpr (h₁.trans h₂))
  have he₃ := mul_le_mul_of_nonneg_left (he w le_rfl).1 (sub_nonneg.mpr h₁)
  change B * _ ≤ _
  unfold excess
  linarith only [he₁,he₂,he₃,mul_le_mul_of_nonneg_left (convex_real n hu hv) hb]
end A239428.Fan

namespace A239428.Valley
open A239428.Grid A239428.Translates
open Triple (order order_tends)
open Filter Finset

theorem square_exp {r : ℕ} (hr : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ 2]
    nlinarith

theorem power_saving (p : ℕ) : ∀ᶠ k : ℕ in atTop, 2*len k*k^(p+2) ≤ saving k := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop (64*(p+4))),
    eventually_gt_atTop 0] with k hk hk'
  let r := order k / 4
  have hr : 16*(p+4) ≤ r := by unfold r;omega
  have ht : rank k ≤ 8*r := by unfold rank r;omega
  have hu : 2*(rank k*(p+4)) ≤ root k := by
    apply le_trans _ (square_exp (by omega : 4 ≤ r))
    linarith only [Nat.mul_le_mul_right (p+4) ht,Nat.mul_le_mul_left r hr]
  have hv : len k ≤ k := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (sizes hk').1
  have hp : 2 ≤ 2^rank k := le_self_pow₀ (by decide) (rank_pos k).ne'
  calc
    _ ≤ 2^rank k * 2^rank k * (2^rank k)^(p+2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hp (hv.trans (pow_rank k)))
        (Nat.pow_le_pow_left (pow_rank k) _)
    _ = 2^(rank k*(p+4)) := by rw [← pow_mul,← pow_add,← pow_add];ring_nf
    _ ≤ saving k := Nat.pow_le_pow_right (by decide) (by omega : rank k*(p+4) ≤ root k/2)

theorem fast_decay {A : ℝ} (ha : 0 < A) (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, (irregular A (2^k)).card * k^(p+2) ≤ 2^k := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (rare ha),power_saving p] with k hk hp
  rw [show order (2^k) = k from Nat.log_pow (by decide) k] at hk
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*len k by have := len_pos k;positivity)
  linarith only [hk,Nat.mul_le_mul_left (irregular A (2^k)).card hp]
end A239428.Valley

namespace A239428.Valley
open Triple (order)
open Finset Filter
open scoped Classical

noncomputable def blockSum (A : ℝ) (p k : ℕ) :=
  ∑ n ∈ irregular A (2^k), (k:ℝ)^p / n

theorem blocks {A : ℝ} (ha : 0 < A) (p : ℕ) : Summable (blockSum A p) := by
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  filter_upwards [fast_decay ha p,eventually_gt_atTop 0] with k hk h
  rw [Real.norm_of_nonneg (show 0 ≤ blockSum A p k by
    exact sum_nonneg fun _ _ => by positivity)]
  let S := irregular A (2^k)
  calc
    _ ≤ ∑ _ ∈ S, (k:ℝ)^p / ↑(2^k:ℕ) := by
      apply sum_le_sum
      intro n hn
      have ht : 2^k < n := (mem_Ioc.mp (mem_filter.mp hn).1).1
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast ht.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        mul_assoc,← pow_add]
      exact_mod_cast hk

abbrev Site (A : ℝ) := Σ k : ℕ, ↥(irregular A (2^k))

theorem sites {A : ℝ} (ha : 0 < A) (p : ℕ) :
    Summable (fun z : Site A => (z.1:ℝ)^p / z.2.val) := by
  refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have h (k : ℕ) : (∑' n : ↥(irregular A (2^k)), (k:ℝ)^p / n.val) = blockSum A p k := by
    simp only [tsum_fintype,← Finset.attach_eq_univ]
    exact sum_attach (irregular A (2^k)) (fun n => (k:ℝ)^p / n)
  simp only [h]
  exact blocks ha p

def level (n : ℕ) := order (n-1)
def rareSet (A : ℝ) : Set ℕ := {n | n ∈ irregular A (2^level n)}

theorem weighted_summable {A : ℝ} (ha : 0 < A) (p : ℕ) :
    Summable ((rareSet A).indicator fun n => (level n:ℝ)^p / n) := by
  let f := fun n : rareSet A => (⟨level n.val,n.val,n.property⟩ : Site A)
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : Site A => z.2.val) he)
  apply summable_subtype_iff_indicator.mp
  have h := (sites ha p).comp_injective hf
  simpa only [Function.comp_def, f] using h

theorem summable {A : ℝ} (ha : 0 < A) :
    Summable ((rareSet A).indicator fun n => 1/(n:ℝ)) := by
  simpa only [pow_zero] using weighted_summable ha 0
end A239428.Valley

namespace A239428.Valley
open Triple (order)
open OMA.S_oeis_a239428
open Finset Filter
open scoped Classical

theorem outside {A : ℝ} {n : ℕ} (hn : 1 < n) (hc : a n ≤ 1) (hr : n ∉ rareSet A) :
    ∀ d ∈ Icc 1 (len (level n)),
      A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card ≤ n := by
  have h₁ : 2^(level n) ≤ n-1 := Nat.pow_log_le_self 2 (by omega)
  have h₂ : n-1 < 2^(level n+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h₂
  have hh : order (2^level n)=level n := Nat.log_pow (by decide) _
  intro d hd
  by_contra! h
  apply hr
  simp only [rareSet,Set.mem_ofPred_eq]
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hc,d,(mem_Icc.mp hd).1,?_,?_⟩
  · rw [hh]
    exact (mem_Icc.mp hd).2
  · rw [hh]
    exact lt_trans (by exact_mod_cast (show 2^level n < n by omega)) h

theorem reciprocal_alternative {A : ℝ} (ha : 0 < A) :
    ∃ D : Set ℕ, (∀ p : ℕ, Summable (D.indicator fun n => (level n:ℝ)^p / n)) ∧
      (∀ n ∈ D, a n ≤ 1) ∧ ∀ n > 1, n ∉ D → a n ≤ 1 →
      ∀ d ∈ Icc 1 (len (level n)),
        A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card ≤ n := by
  refine ⟨rareSet A,weighted_summable ha,?_,fun _ hn hr hc => outside hn hc hr⟩
  intro n hn
  simp only [rareSet,Set.mem_ofPred_eq] at hn
  exact (mem_filter.mp hn).2.1

theorem if_windows {A : ℝ} (ha : 0 < A)
    (h : ∀ᶠ n : ℕ in atTop, ∃ d ∈ Icc 1 (len (level n)),
      (n:ℝ) < A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card) (p : ℕ) :
    Summable ({n : ℕ | a n ≤ 1}.indicator fun n => (level n:ℝ)^p / n) := by
  apply Summable.of_norm_bounded_eventually_nat (weighted_summable ha p)
  filter_upwards [h,eventually_gt_atTop 1] with n hw hn
  by_cases hc : a n ≤ 1
  · obtain ⟨d,hd,hg⟩ := hw
    have hr : n ∈ rareSet A := by
      by_contra he
      exact hg.not_ge (outside hn hc he d hd)
    rw [Set.indicator_of_mem (show n ∈ {j | a j ≤ 1} from hc),Set.indicator_of_mem hr,
      Real.norm_of_nonneg (by positivity)]
  · rw [Set.indicator_of_notMem (show n ∉ {j | a j ≤ 1} from hc),norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
end A239428.Valley

namespace A239428.Search
open OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Triple (order depth base)
open Finset Filter
open Real (log)

def sieveSet (b k : ℕ) := (range (2*k)).filter (fun i => (b+1+i).Prime)

theorem counting (b k : ℕ) :
    Nat.primeCounting (b+2*k) = Nat.primeCounting b + (sieveSet b k).card := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show b+2*k+1=b+1+2*k by omega,Nat.count_add,Nat.count_eq_card_filter_range _ (2*k)]
  rfl

theorem exclude {p b k : ℕ} (hp : p.Prime) (hb : p ≤ b) :
    (support (sieveSet b k) p).card+1 ≤ p := by
  let u := back p 0 ((b+1)%p)
  have hu : u < p := Nat.mod_lt _ hp.pos
  have he : u ∉ support (sieveSet b k) p := by
    intro h
    obtain ⟨x,hx,h⟩ := mem_image.mp h
    have hd : p ∣ b+1+x := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,h]
      exact back_add hp.pos (Nat.mod_lt _ hp.pos)
    exact Nat.not_prime_of_dvd_of_lt hd hp.two_le (by omega) (mem_filter.mp hx).2
  have hs : insert u (support (sieveSet b k) p) ⊆ range p := by
    intro a ha
    rcases mem_insert.mp ha with h|h
    · exact mem_range.mpr (by omega)
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hh := card_le_card hs
  rwa [card_insert_of_notMem he,card_range] at hh

theorem uniform :
    ∃ D : ℕ, ∀ k b : ℕ, 1600 ≤ order k → k ≤ b →
      order k*(sieveSet b k).card ≤ D*k := by
  have h₀ := Triple.base_pos 8
  obtain ⟨D,hD⟩ := exists_nat_gt ((20480:ℝ)*(1+10*log 8)/base 8)
  rw [div_lt_iff₀ h₀] at hD
  refine ⟨D,?_⟩
  intro k b hk hb
  have h₁ : order k ≤ k := Nat.log_le_self _ _
  have h₂ := Triple.depth_pow (by omega : 0 < k)
  have h₃ := Triple.deep_enough hk
  unfold Triple.large at h₃
  let Y := depth (order k)
  have hy : 8 ≤ Y := by unfold Y;omega
  have hh : Y ≤ k := (Nat.le_self_pow (by decide : 80 ≠ 0) _).trans h₂
  have ht := Translates.general_bound (K := 8) (s := 1) (P := primes 8 Y)
    (X := 2*k) (A := sieveSet b k) le_rfl hy le_rfl (by decide) Subset.rfl
    (by simp;norm_num) (by
      rw [pow_one]
      exact (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 40 ≤ 80)).trans
        (h₂.trans (by omega))) (filter_subset ..)
    (fun p h => exclude (prime_info.mp h).1 ((prime_info.mp h).2.2.trans (hh.trans hb)))
  simp only [Nat.cast_mul,Nat.cast_ofNat,pow_one] at ht
  have hl : (order k:ℝ) ≤ 320*log Y := Triple.depth_log hk
  have he : (order k:ℝ)*(sieveSet b k).card ≤ (D:ℝ)*k := by
    apply le_of_mul_le_mul_right _ h₀
    linarith only [ht,mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hl (show 0 ≤ (sieveSet b k).card * base 8 by positivity)]
  exact_mod_cast he
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Filter Finset Topology
open Real (log)

theorem pnt_lower :
    ∀ᶠ n : ℕ in atTop, n ≤ 4*intervalCount n * order n := by
  have hl := Short.interval_rate (k := 1) (by decide)
  unfold Short.rate at hl
  simp only [one_mul,pow_one,Nat.cast_one] at hl
  filter_upwards [hl.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    eventually_gt_atTop 0,order_tends.eventually (eventually_ge_atTop 1)] with n hh hn hk
  rw [lt_div_iff₀ (by positivity : (0:ℝ)<n)] at hh
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have he := Real.log_le_log (by positivity : (0:ℝ)<n)
    (show (n:ℝ) ≤ (2:ℝ)^(order n+1) by exact_mod_cast ht.le)
  rw [Real.log_pow] at he
  have hm : (1:ℝ) ≤ order n := by exact_mod_cast hk
  rw [Nat.cast_add_one] at he
  have hg : log n ≤ 2*(order n:ℝ) := by
    linarith only [he,hm,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (by positivity : (0:ℝ) ≤ order n + 1)]
  have : (n:ℝ) ≤ 4*(intervalCount n:ℝ)*order n := by
    linarith only [hh,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) (intervalCount n))]
  exact_mod_cast this

theorem first_size :
    ∀ᶠ n : ℕ in atTop, n ≤ 4*intervalCount n * order n ∧ n ≤ (intervalCount n)^2 := by
  filter_upwards [pnt_lower,order_tends.eventually Translates.rank_small,
    order_tends.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with n hn hr hk hu
  have h₀ := Translates.size_lower hu hr
  have ht := Translates.rank_pos (order n)
  have h₁ : 16*(order n)^2 ≤ n := by
    apply le_trans _ h₀
    have := Nat.pow_le_pow_right hk (by decide : 2 ≤ 4)
    nlinarith
  refine ⟨hn,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hu
  linarith only [Nat.pow_le_pow_left hn 2,Nat.mul_le_mul_right (intervalCount n ^ 2) h₁]

theorem distance :
    ∃ D : ℕ, ∀ n k g : ℕ, 1600 ≤ order g → k ≤ n/2 →
      intervalCount (n-k) + g ≤ intervalCount n → order g*g ≤ D*k := by
  obtain ⟨D,hD⟩ := uniform
  refine ⟨D,?_⟩
  intro n k g hg hk hh
  have he := interval_le_add (n-k) k
  rw [Nat.sub_add_cancel (by omega)] at he
  have h₀ : g ≤ k := by omega
  have ho : order g ≤ order k := Nat.log_mono_right h₀
  have hv := hD k (2*(n-k)) (hg.trans ho) (by omega)
  have ht := counting (2*(n-k)) k
  rw [show 2*(n-k)+2*k=2*n by omega] at ht
  have hm := Nat.monotone_primeCounting (Nat.sub_le n k)
  have h₁ := Nat.monotone_primeCounting (show n ≤ 2*n by omega)
  unfold intervalCount at hh
  exact (Nat.mul_le_mul ho (by omega : g ≤ (sieveSet (2*(n-k)) k).card)).trans hv
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem square_index {n r : ℕ} (hr : 0 < order r)
    (hn : n ≤ 4*intervalCount n * order n) (hs : n ≤ (intervalCount n)^2)
    (hp : intervalCount n ≤ 4*r^2) : n ≤ 192*r^2*order r := by
  have ht : n ≤ 2^(4+(order r+1)*4) := by
    have hu : r ≤ 2^(order r+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    apply le_trans (hs.trans (Nat.pow_le_pow_left
      (hp.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hu 2))) 2))
    rw [pow_add (2:ℕ) 4,pow_mul]
    exact le_of_eq (by ring)
  have hb := Nat.log_mono_right (b := 2) ht
  rw [Nat.log_pow (by decide)] at hb
  have hm : order n ≤ 12*order r := by unfold order at *;omega
  exact hn.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hm).trans (by exact le_of_eq (by ring)))

theorem growth_clash {r n k C D : ℕ} (hr : 0 < r) (ho : 192*D^2*C^2 < order r)
    (hn : n ≤ 192*r^2*order r) (hk : k ≤ C*n.sqrt) (hg : order r*r ≤ D*k) :
    False := by
  have ht : k^2 ≤ C^2*n := by
    apply le_trans (Nat.pow_le_pow_left hk 2)
    rw [mul_pow,pow_two n.sqrt]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)
  have h₁ := Nat.pow_le_pow_left hg 2
  rw [mul_pow D] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ hn)))
  have hh : 0 < order r := by omega
  linarith only [h₂,Nat.mul_lt_mul_of_pos_right ho (show 0 < order r*r^2 by positivity)]

theorem legendre_of_sqrt (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ∃ k ∈ reps n, k ≤ C*n.sqrt) :
    ∀ᶠ r : ℕ in atTop, ∃ p, p.Prime ∧ r^2 < p ∧ p < (r+1)^2 := by
  obtain ⟨D,hD⟩ := distance
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and first_size)
  filter_upwards [eventually_ge_atTop N,order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (eventually_gt_atTop (192*D^2*C^2)),eventually_gt_atTop 0]
    with r hn hk ho hr
  obtain ⟨n,hn',he,hf⟩ := first_hit (r^2+2*r)
  obtain ⟨⟨k,hk',hl⟩,hs,hs'⟩ := hN n (by omega)
  obtain ⟨hi,_,hp⟩ := mem_filter.mp hk'
  obtain ⟨hi,hj⟩ := mem_Icc.mp hi
  have hu := square_index (r := r) (by omega) hs hs' (by rw [he];nlinarith)
  have hh : intervalCount n < intervalCount (n-k)+r := by
    by_contra! hx
    exact growth_clash hr ho hu hl (hD n k r hk hj hx)
  have ht := hf (n-k) (by omega)
  exact ⟨_,hp,by omega,by nlinarith⟩
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

def wheel (r : ℕ) := ∏ p ∈ r.primesLE, p

theorem wheel_pos (r : ℕ) : 0 < wheel r :=
  prod_pos fun _ h => (Nat.mem_primesLE.mp h).2.pos

theorem composite {r p : ℕ} (hl : wheel r+2 ≤ p) (hu : p ≤ wheel r+r) :
    ¬ p.Prime := by
  let d := p-wheel r
  have hd : 2 ≤ d := by unfold d;omega
  have hv : d ≤ r := by unfold d;omega
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hx : d.minFac ≤ d := Nat.minFac_le (by omega)
  have ht : d.minFac ∣ wheel r := dvd_prod_of_mem (fun i => i)
    (Nat.mem_primesLE.mpr ⟨hx.trans hv,hp⟩)
  have hh : d.minFac ∣ p := by
    have he := dvd_add ht (Nat.minFac_dvd d)
    rwa [show wheel r+d=p by unfold d;omega] at he
  have := wheel_pos r
  exact Nat.not_prime_of_dvd_of_lt hh hp.two_le (by unfold d at *;omega)

theorem wheel_bound {n g : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ order g)
    (hn : n ≤ (wheel (g+1)+(g+1))^2) :
    order n * order (order n) ≤ 32*(order g * g) := by
  let r := g+1
  have he : wheel r+r ≤ 2^(2*r+1) := by
    have hw : wheel r ≤ 4^r := primorial_le_four_pow r
    have hh : r ≤ 4^r := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
    rw [pow_succ,pow_mul,show (2:ℕ)^2=4 by decide]
    omega
  have hx := hn.trans (Nat.pow_le_pow_left he 2)
  rw [← pow_mul] at hx
  have h₀ := Nat.log_mono_right (b := 2) hx
  rw [Nat.log_pow (by decide)] at h₀
  have h₁ : order n ≤ 8*g := by unfold order;unfold r at h₀;omega
  have h₂ := Nat.log_mono_right (b := 2) h₁
  rw [show 8*g=g*2*2*2 by ring,Nat.log_mul_base (by decide) (by omega),
    Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) (by omega)] at h₂
  have h₃ : order (order n) ≤ 4*order g := by
    change order (order n) ≤ order g+1+1+1 at h₂
    omega
  exact (Nat.mul_le_mul h₁ h₃).trans (le_of_eq (by ring))
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem long_desert :
    ∃ B : ℕ, ∀ N : ℕ, ∃ n > N, ∀ k ≤ n/2, (intervalCount (n-k)).Prime →
      order n*order (order n) ≤ B*k := by
  obtain ⟨D,hD⟩ := distance
  obtain ⟨M,hM⟩ := eventually_atTop.mp first_size
  refine ⟨32*D,?_⟩
  intro N
  obtain ⟨g,ho,hg,hn,hm⟩ := ((order_tends.eventually (eventually_ge_atTop 1600)).and
    ((eventually_ge_atTop 2).and ((eventually_gt_atTop N).and (eventually_ge_atTop M)))).exists
  obtain ⟨n,hu,he,hf⟩ := first_hit (wheel (g+1)+(g+1))
  have hs := (hM n (by omega)).2
  rw [he] at hs
  have hh := wheel_bound hg (by omega : 1 ≤ order g) hs
  refine ⟨n,by omega,?_⟩
  intro k hk hp
  have hl : intervalCount (n-k) ≤ wheel (g+1)+(g+1) := by
    rcases Nat.eq_zero_or_pos k with h|h
    · simp [h,he]
    · exact (hf (n-k) (by omega)).le
  have h₁ : intervalCount (n-k)+g ≤ intervalCount n := by
    rw [he]
    by_contra! h
    exact composite (by omega) hl hp
  exact hh.trans ((Nat.mul_le_mul_left 32 (hD _ _ _ ho hk h₁)).trans_eq
    (mul_assoc _ _ _).symm)

theorem no_log_witness (C : ℕ) :
    ∀ N : ℕ, ∃ n > N, ∀ k ∈ reps n, C*order n < k := by
  obtain ⟨B,hB⟩ := long_desert
  have ht := (order_tends.comp order_tends).eventually (eventually_gt_atTop (B*C))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.and (order_tends.eventually (eventually_gt_atTop 0)))
  intro N
  obtain ⟨n,hn,hh⟩ := hB (M+N)
  obtain ⟨ho,hp⟩ := hM n (by omega)
  change B*C < order (order n) at ho
  refine ⟨n,by omega,?_⟩
  intro k hk
  obtain ⟨hi,_,h⟩ := mem_filter.mp hk
  have he := hh k (mem_Icc.mp hi).2 h
  by_contra! h
  linarith only [he,Nat.mul_le_mul_left B h,Nat.mul_lt_mul_of_pos_left ho hp]
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem interval_good :
    ∀ᶠ t : ℕ in atTop, ∃ x, t < x ∧ x ≤ 2*t ∧ (intervalCount x).Prime := by
  filter_upwards [Frequency.enough,eventually_gt_atTop 0] with t h ht
  have hc : 0 < (Sift.enters t).card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨h₁,h₂,h₃,_⟩ := Sift.enter_info ht hx
  exact ⟨x,h₁,h₂,h₃⟩

theorem before {n : ℕ} (h : ∃ x, n/2 < x ∧ x ≤ 2*(n/2) ∧ (intervalCount x).Prime) :
    ∃ y, n/2 < y ∧ y ≤ n ∧ (intervalCount y).Prime ∧
      ∀ t, y < t → t ≤ n → ¬(intervalCount t).Prime := by
  obtain ⟨x,hl,hu,hx⟩ := h
  have ht : x ∈ good (n/2) n := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hx⟩
  obtain ⟨y,hy,he⟩ := exists_max_image (good (n/2) n) id ⟨x,ht⟩
  obtain ⟨hy,hg⟩ := mem_filter.mp hy
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
  refine ⟨y,h₁,h₂,hg,?_⟩
  intro t ht hu hh
  exact ht.not_ge (he t (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,hh⟩))

def Least (t s : ℕ) := s ∈ reps t ∧ ∀ k ∈ reps t, s ≤ k

theorem least_of_gap {n y s : ℕ} (hy : (intervalCount y).Prime)
    (he : ∀ t, y < t → t ≤ n → ¬(intervalCount t).Prime)
    (hl : s ≤ y) (hu : y+s ≤ n) (hs : (intervalCount s).Prime) : Least (y+s) s := by
  have := pos_of_good hs
  constructor
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hs,by rwa [Nat.add_sub_cancel]⟩
  intro k hk
  by_contra! h
  exact he (y+s-k) (by omega) (by omega) (mem_filter.mp hk).2.2
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem least_family :
    ∃ B : ℕ, ∀ M : ℕ, ∃ y H : ℕ, M < y ∧ M ≤ H ∧
      (∀ s ≤ 2*H, (intervalCount s).Prime → Least (y+s) s) ∧
      ∀ s ∈ Ioc H (2*H), order (y+s)*order (order (y+s)) < B*s := by
  obtain ⟨D,hD⟩ := long_desert
  let B := 4*(D+1)
  have hb : 0 < B := by unfold B;omega
  refine ⟨B,?_⟩
  intro M
  obtain ⟨T,hT⟩ := eventually_atTop.mp interval_good
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((order_tends.eventually (eventually_ge_atTop (B*M))).and
    ((order_tends.comp order_tends).eventually (eventually_ge_atTop 1)))
  obtain ⟨n,hn,he⟩ := hD (U+2*T+2*M)
  obtain ⟨hk,hl⟩ := hU n (by omega)
  change 1 ≤ order (order n) at hl
  let L := order n * order (order n)
  let H := L/B
  have hH : M ≤ H := by
    rw [show H=L/B from rfl,Nat.le_div_iff_mul_le hb,mul_comm M]
    exact hk.trans (Nat.le_mul_of_pos_right _ hl)
  obtain ⟨y,hy',hu,hy,hg⟩ := before (n := n) (hT _ (by omega))
  have hd : L ≤ D*(n-y) := he _ (by omega) (by rwa [show n-(n-y)=y by omega])
  have h₁ : B*H ≤ L := Nat.mul_div_le _ _
  have h₂ : y+2*H ≤ n := by
    have he' : B*(2*H) ≤ B*(n-y) := by
      unfold B at *
      linarith only [hd,h₁,Nat.zero_le (n-y),Nat.zero_le (D*(n-y))]
    have ht := Nat.le_of_mul_le_mul_left he' hb
    omega
  refine ⟨y,H,by omega,hH,fun s hs hp => least_of_gap hy hg (by omega) (by omega) hp,?_⟩
  intro s hs
  obtain ⟨hs,ht⟩ := mem_Ioc.mp hs
  have ho : order (y+s) ≤ order n := Nat.log_mono_right (by omega)
  have he : L < B*(H+1) := Nat.lt_mul_div_succ L hb
  exact lt_of_le_of_lt (Nat.mul_le_mul ho (Nat.log_mono_right (b := 2) ho))
    (he.trans_le (Nat.mul_le_mul_left B hs))

theorem fixed_least {s : ℕ} (hs : (intervalCount s).Prime) (M : ℕ) :
    ∃ n > M, Least n s := by
  obtain ⟨_,hh⟩ := least_family
  obtain ⟨y,H,hy,hH,he,_⟩ := hh (M+s)
  exact ⟨y+s,by omega,he s (by omega) hs⟩

theorem large_least :
    ∃ B : ℕ, ∀ M : ℕ, ∃ n > M, ∃ s, Least n s ∧ order n * order (order n) < B*s := by
  obtain ⟨B,hh⟩ := least_family
  obtain ⟨T,hT⟩ := eventually_atTop.mp interval_good
  refine ⟨B,?_⟩
  intro M
  obtain ⟨y,H,hy,hH,he,hg⟩ := hh (M+T)
  obtain ⟨s,hl,hu,hp⟩ := hT H (by omega)
  exact ⟨y+s,by omega,s,he s hu hp,hg s (mem_Ioc.mpr ⟨hl,hu⟩)⟩
end A239428.Search

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset

theorem half_mass {m n : ℕ} (hm : 32 ≤ m) (hn : 2^m ≤ n) :
    2^(m+1) < 64*(m+1)^2*(good 0 (n/2)).card := by
  let j := m/2
  have hj : 16 ≤ j := by unfold j; omega
  have he : 2*j ≤ m := by unfold j; omega
  have hu : m ≤ 2*j+1 := by unfold j; omega
  let b := 2^(2*j-9)
  have hb : 512*b = 2^(2*j) := by
    unfold b
    rw [show 512 = 2^9 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hN := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hn
  let R := (good 0 (n/2)).card
  have hs : 2^(2*j) ≤ 16*(2*j)^2*R := by
    have hd := dyadic_mass hj hb
    rw [hb] at hd
    apply le_trans hd
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro k hk
    obtain ⟨h,hg⟩ := mem_filter.mp hk
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hg⟩
  have hr : 0 < R := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hs)
  calc
    _ ≤ 2^(2*j+2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4*2^(2*j) := by rw [pow_add]; ring
    _ ≤ 4*(16*(2*j)^2*R) := Nat.mul_le_mul_left _ hs
    _ = 64*(2*j)^2*R := by ring
    _ < 64*(m+1)^2*R := by gcongr; omega

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order order_tends)

def G (n i : ℕ) := F n i + 2^i

theorem quadratic {n : ℕ} (hm : 32 ≤ order n) :
    4^(order n+1) < 4096*(order n+1)^4*G n (order n+1) := by
  have hn : n ≠ 0 := by
    intro h
    simp [order,h] at hm
  have h := half_mass hm (pow_log_le_self 2 hn)
  have ht : (good 0 (n/2)).card^2 ≤ G n (order n+1) :=
    (top_sum (lt_pow_succ_log_self (by decide : 1 < 2) n)).trans (Nat.le_add_right _ _)
  calc
    _ = (2^(order n+1))^2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
    _ < (64*(order n+1)^2*(good 0 (n/2)).card)^2 := by gcongr
    _ = 4096*(order n+1)^4*(good 0 (n/2)).card^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht

theorem grow {n : ℕ} (ha : a n ≤ 1) {j : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ i < j, (G n (i+1) : ℝ) ≤ c * G n i) :
    (G n j : ℝ) ≤ 3*c^j := by
  induction j with
  | zero =>
    have hh := ordered_small ha
    simp [G,F]
    norm_cast
    omega
  | succ j ih =>
    apply (h j (by omega)).trans
    rw [pow_succ, ← mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega))) hc.le

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Filter
open Triple (order order_tends)

theorem jump {n : ℕ} (hm : 32 ≤ order n) (ha : a n ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hp : 12288*((order n:ℝ)+1)^4*c^(order n+1) ≤ 4^(order n+1)) :
    ∃ i ≤ order n, c*G n i < (G n (i+1):ℝ) := by
  by_contra! h
  have hq : (4:ℝ)^(order n+1) < 4096*((order n:ℝ)+1)^4*G n (order n+1) := by
    exact_mod_cast quadratic hm
  apply hq.not_ge
  calc
    _ ≤ 4096*((order n:ℝ)+1)^4*(3*c^(order n+1)) :=
      mul_le_mul_of_nonneg_left (grow ha hc fun i hi => h i (by omega)) (by positivity)
    _ = 12288*((order n:ℝ)+1)^4*c^(order n+1) := by ring
    _ ≤ _ := hp

theorem factor {c : ℝ} (hc : 0 < c) (hc' : c < 4) :
    ∀ᶠ J : ℕ in atTop, 12288*(J:ℝ)^4*c^J ≤ 4^J := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 ((one_lt_div hc).mpr hc')
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12288))] with J hJ
  rw [div_pow, div_div_eq_mul_div] at hJ
  have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < 4^J)).mp hJ
  linarith

theorem eventual_jump {c : ℝ} (hc : 0 < c) (hc' : c < 4) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∃ i ≤ order n, c*G n i < (G n (i+1):ℝ) := by
  have ht : Tendsto (fun n => order n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (order n)) order_tends
  filter_upwards [order_tends.eventually (eventually_ge_atTop 32),
    ht.eventually (factor hc hc')] with n hn hp
  intro ha
  apply jump hn ha hc
  simpa using hp

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428
open Triple (order)

theorem three_step (J : ℕ) (hJ : 128 ≤ J) : 3*(J+1)^4 ≤ 4*J^4 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
  ring_nf
  gcongr <;> norm_num

theorem factor_three (J : ℕ) (hJ : 128 ≤ J) : 12288*J^4*3^J ≤ 4^J := by
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    calc
      _ = 12288*(3*(J+1)^4)*3^J := by rw [pow_succ 3]; ring
      _ ≤ 12288*(4*J^4)*3^J := by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12288 (three_step J hJ))
      _ = (12288*J^4*3^J)*4 := by ring
      _ ≤ _ := by rw [pow_succ 4]; exact Nat.mul_le_mul_right 4 ih

theorem triple_jump {n : ℕ} (hm : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, 3*F n i + 2^i < F n (i+1) := by
  obtain ⟨i,hi,h⟩ := jump (by omega : 32 ≤ order n) ha (by norm_num : (0:ℝ) < 3)
    (by exact_mod_cast factor_three (order n+1) (by omega))
  refine ⟨i,hi,?_⟩
  have h' : 3*G n i < G n (i+1) := by exact_mod_cast h
  unfold G at h'
  rw [pow_succ] at h'
  omega

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Filter
open Triple (order order_tends)

theorem margin_iteration {n : ℕ} (ha : a n ≤ 1) {j : ℕ} {B c : ℝ}
    (hb : 1 ≤ B) (hc : 2 ≤ c)
    (h : ∀ i < j, (F n (i+1):ℝ) ≤ c*F n i + (c-2)*B*2^i) :
    (F n j:ℝ)+B*2^j ≤ 3*B*c^j := by
  induction j with
  | zero =>
    have h₀ : F n 0 ≤ 2 := by simpa [F] using ordered_small ha
    have h' : (F n 0:ℝ) ≤ 2 := by exact_mod_cast h₀
    simp only [pow_zero,mul_one]
    linarith
  | succ j ih =>
    have hu := ih (fun i hi => h i (by omega))
    calc
      _ ≤ c*((F n j:ℝ)+B*2^j) := by rw [pow_succ]; linarith only [h j (by omega)]
      _ ≤ c*(3*B*c^j) := mul_le_mul_of_nonneg_left hu (by linarith)
      _ = _ := by rw [pow_succ]; ring

theorem margin {n : ℕ} (hm : 32 ≤ order n) (ha : a n ≤ 1)
    {c r : ℝ} (hc : 2 ≤ c) (hr : 1 ≤ r)
    (hp : 12288*((order n:ℝ)+1)^4*(c*r)^(order n+1) ≤ 4^(order n+1)) :
    ∃ i ≤ order n, c*F n i+(c-2)*r^(order n+1)*2^i < (F n (i+1):ℝ) := by
  by_contra! h
  have hq : (4:ℝ)^(order n+1) < 4096*((order n:ℝ)+1)^4*G n (order n+1) := by
    exact_mod_cast quadratic hm
  have hb := one_le_pow₀ hr (n := order n+1)
  have ht := margin_iteration ha hb hc (j := order n+1) fun i hi => h i (by omega)
  have hg : (G n (order n+1):ℝ) ≤ 3*r^(order n+1)*c^(order n+1) := by
    unfold G
    push_cast
    exact le_trans (add_le_add_right (le_mul_of_one_le_left (by positivity) hb) _) ht
  apply hq.not_ge
  calc
    _ ≤ 4096*((order n:ℝ)+1)^4*(3*r^(order n+1)*c^(order n+1)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 12288*((order n:ℝ)+1)^4*(c*r)^(order n+1) := by rw [mul_pow]; ring
    _ ≤ _ := hp

end A239428.Scale

namespace A239428.Scale
open Finset Triple

def shell (n i : ℕ) := Ico (n+1-2^(i+1)) (n+1-2^i)

theorem mem_shell {n i m : ℕ} : m ∈ shell n i ↔ m+2^i ≤ n ∧ n < m+2*2^i := by
  rw [shell,mem_Ico,pow_succ]
  omega

theorem shell_size (n i : ℕ) : (shell n i).card ≤ 2^i := by
  rw [shell,Nat.card_Ico,pow_succ]
  omega

theorem split (n i : ℕ) :
    (F n (i+1):ℝ) = (∑ m ∈ shell n i, count m) + F n i := by
  have hd : Disjoint (shell n i) (Icc (n+1-2^i) n) := by
    simp only [disjoint_left,mem_shell,mem_Icc]
    intros
    omega
  have h : Icc (n+1-2^(i+1)) n = shell n i ∪ Icc (n+1-2^i) n := by
    ext m
    rw [mem_union,mem_shell,mem_Icc,mem_Icc,pow_succ]
    omega
  unfold F count
  rw [h,sum_union hd,Nat.cast_add,Nat.cast_sum]

theorem shift_le (n i : ℕ) :
    (∑ m ∈ shell n i, count (m+2^i)) ≤ (F n i:ℝ) := by
  have he : (shell n i).image (fun m => m+2^i) ⊆ Icc (n+1-2^i) n := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    have := mem_shell.mp hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hinj : Set.InjOn (fun m => m+2^i) ↑(shell n i) := fun _ _ _ _ h => Nat.add_right_cancel h
  rw [← sum_image (f := count) hinj]
  unfold F count
  rw [Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)

end A239428.Scale

namespace A239428.Scale
open Triple OMA.S_oeis_a239428 Filter Finset

theorem drop {n i : ℕ} {c B : ℝ} (hc : 2 ≤ c) (hb : 0 ≤ B)
    (h : c*F n i+(c-2)*B*2^i < (F n (i+1):ℝ)) :
    ∃ m ∈ shell n i, (c-1)*count (m+2^i)+(c-2)*B < count m := by
  by_contra! hh
  have ht := sum_le_sum hh
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at ht
  have hs : ((shell n i).card:ℝ) ≤ 2^i := by exact_mod_cast shell_size n i
  have hu := mul_le_mul_of_nonneg_left (shift_le n i) (show 0 ≤ c-1 by linarith)
  have hv := mul_le_mul_of_nonneg_right hs (mul_nonneg (sub_nonneg.mpr hc) hb)
  rw [split] at h
  linarith

theorem drops {c r : ℝ} (hc : 2 ≤ c) (hr : 1 ≤ r) (hcr : c*r < 4) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∃ i ≤ order n, ∃ m : ℕ,
      m+2^i ≤ n ∧ n < m+2*2^i ∧
      (c-1)*count (m+2^i)+(c-2)*r^(order n+1) < count m := by
  have ht : Tendsto (fun n => order n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (order n)) order_tends
  have hr' : 0 < r := by linarith
  have hc' : 0 < c := by linarith
  filter_upwards [order_tends.eventually (eventually_ge_atTop 32),
    ht.eventually (factor (mul_pos hc' hr') hcr)] with n hn hp
  intro ha
  obtain ⟨i,hi,h⟩ := margin hn ha hc hr (by simpa using hp)
  obtain ⟨m,hm,hh⟩ := drop hc (by positivity) h
  exact ⟨i,hi,m,(mem_shell.mp hm).1,(mem_shell.mp hm).2,hh⟩

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order)

theorem factor_ratio211 (J : ℕ) (hJ : 41 ≤ J) :
    8192*J^4*211^J ≤ 400^J := by
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    have hs : 211*(J+1)^4 ≤ 400*J^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 8192*(211*(J+1)^4)*211^J := by rw [pow_succ 211];ring
      _ ≤ 8192*(400*J^4)*211^J := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (8192*J^4*211^J)*400 := by ring
      _ ≤ _ := by rw [pow_succ 400]; exact Nat.mul_le_mul_right _ ih

set_option maxRecDepth 4096 in
theorem middle_ratio211 : ∀ i : Fin 16,
    2*211^(i.val+24+1) < (estimate (i.val+24))^2*100^(i.val+24+1) := by
  decide +kernel

theorem low_ratio211 {m n : ℕ} (hn : 1000001 < n) (hp : 2^m ≤ n) (hm : m < 40) :
    2*211^(m+1) < (good 0 (n/2)).card^2*100^(m+1) := by
  by_cases hl : m ≤ 23
  · have hs : 12168 ≤ (good 0 (n/2)).card := by
      apply head_lower.trans
      apply card_le_card
      exact filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    have h : ∀ j : Fin 24, 2*211^(j.val+1) < 12168^2*100^(j.val+1) := by decide +kernel
    exact lt_of_lt_of_le (h ⟨m,by omega⟩)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _))
  have h := middle_ratio211 ⟨m-24,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 24 ≤ m)] at h
  exact lt_of_lt_of_le h
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (estimate_lower (by omega) hp) _))

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order)

theorem high_ratio211 {m n : ℕ} (hm : 40 ≤ m) (hn : 2^m ≤ n) :
    2*211^(m+1) < (good 0 (n/2)).card^2*100^(m+1) := by
  let R := (good 0 (n/2)).card
  have hs : 4^(m+1) < 4096*(m+1)^4*R^2 := by
    calc
      _ = (2^(m+1))^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl
      _ < (64*(m+1)^2*R)^2 := Nat.pow_lt_pow_left (half_mass (by omega) hn) (by decide)
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*(m+1)^4)
  calc
    _ = 8192*(m+1)^4*211^(m+1) := by ring
    _ ≤ 400^(m+1) := factor_ratio211 _ (by omega)
    _ = 4^(m+1)*100^(m+1) := by rw [← mul_pow];rfl
    _ < (4096*(m+1)^4*R^2)*100^(m+1) := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = _ := by unfold R;ring

theorem top_ratio211 {n : ℕ} (hn : 1000001 < n) :
    2*211^(order n+1) < F n (order n+1)*100^(order n+1) := by
  have ht := top_sum (lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hp := pow_log_le_self 2 (by omega : n ≠ 0)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ ht)
  rcases lt_or_ge (order n) 40 with hm|hm
  · exact low_ratio211 hn hp hm
  · exact high_ratio211 hm hp

theorem ratio211_iteration {n : ℕ} (ha : a n ≤ 1) {j : ℕ}
    (h : ∀ i < j, 100*F n (i+1) ≤ 211*F n i) :
    F n j*100^j ≤ 2*211^j := by
  induction j with
  | zero => simpa [F] using ordered_small ha
  | succ j ih =>
    have ht := Nat.mul_le_mul_right (100^j) (h j (by omega))
    have hs := Nat.mul_le_mul_left 211 (ih fun i hi => h i (by omega))
    rw [pow_succ 100,pow_succ 211]
    linarith only [ht,hs]

theorem ratio211_jump {n : ℕ} (hn : 1000001 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, 211*F n i < 100*F n (i+1) := by
  by_contra! h
  exact (top_ratio211 hn).not_ge (ratio211_iteration ha (fun i hi => h i (by omega)))

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Triple

theorem ratio211_drop {n : ℕ} (hn : 1000001 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, ∃ m ∈ shell n i, 111*(ordered (m+2^i)).card < 100*(ordered m).card := by
  obtain ⟨i,hi,h⟩ := ratio211_jump hn ha
  have h' : 211*(F n i:ℝ) < 100*F n (i+1) := by exact_mod_cast h
  obtain ⟨m,hm,ht⟩ := drop (n := n) (i := i) (by norm_num : (2:ℝ) ≤ 211/100)
    (by norm_num : (0:ℝ) ≤ 0) (by linarith)
  refine ⟨i,hi,m,hm,?_⟩
  have hu : 111*count (m+2^i) < 100*count m := by linarith
  unfold count at hu
  exact_mod_cast hu

theorem triple_drop {n : ℕ} (hn : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, ∃ m ∈ shell n i, 2*(ordered (m+2^i)).card + 1 < (ordered m).card := by
  obtain ⟨i,hi,h⟩ := triple_jump hn ha
  have h' : 3*(F n i:ℝ)+2^i < F n (i+1) := by exact_mod_cast h
  obtain ⟨m,hm,ht⟩ := drop (n := n) (i := i) (by norm_num : (2:ℝ) ≤ 3)
    (by norm_num : (0:ℝ) ≤ 1) (by linarith)
  refine ⟨i,hi,m,hm,?_⟩
  have hu : 2*count (m+2^i)+1 < count m := by linarith
  unfold count at hu
  exact_mod_cast hu

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Triple Lag

def abrupt (n : ℕ) : Prop :=
  (∃ i ≤ order n, 211*F n i < 100*F n (i+1)) ∧
  (127 ≤ order n → ∃ i ≤ order n, 3*F n i + 2^i < F n (i+1))

theorem obstruction {i : ℕ} (hi : 53 ≤ i) (ha : a i ≤ 1) :
    ∃ n > 1000001, abrupt n ∧
      (∀ d ≤ n, (ordered (n-d)).card ≤ 2*(d+1) + Fan.profile n d) ∧
      (∀ D, (pool n D).card ≤ 2) ∧
      ∀ d, 1 ≤ d → d + 53 ≤ n → 2 * (opposite n d).card < (same n d).card := by
  let T : Set ℕ := {v | ∃ k ≥ 53, (ordered k).card = v}
  have hm : (ordered i).card ∈ T := ⟨i,hi,rfl⟩
  let s := sInf T
  have hs : s ≤ 2 := (Nat.sInf_le hm).trans (ordered_small ha)
  have hmin : ∀ j ≥ 53, s ≤ (ordered j).card :=
    fun j hj => Nat.sInf_le (show (ordered j).card ∈ T from ⟨j,hj,rfl⟩)
  have hex : ∃ k, 53 ≤ k ∧ (ordered k).card = s := Nat.sInf_mem ⟨_,hm⟩
  let n := Nat.find hex
  have hn : 53 ≤ n ∧ (ordered n).card = s := Nat.find_spec hex
  have hbad : a n ≤ 1 := le_of_not_gt fun h => (ordered_large h).not_ge (hn.2.le.trans hs)
  have hl : 1000001 < n := lt_of_not_ge fun h => hbad.not_gt (Seg.through_million hn.1 h)
  refine ⟨n,hl,⟨ratio211_jump hl hbad,fun h => triple_jump h hbad⟩,?_,
    fun D => (Finset.card_le_card (pool_sub n D)).trans (hn.2.le.trans hs),?_⟩
  · intro d hd
    exact (Fan.upper hd).trans (Nat.add_le_add_right
      ((Nat.mul_le_mul_left _ (hn.2.le.trans hs)).trans_eq (mul_comm _ _)) _)
  intro d hd hu
  have hc : (ordered (n-d)).card ≠ s :=
    fun h => Nat.find_min hex (show n-d < n by omega) ⟨by omega,h⟩
  have h₁ := hmin (n-d) (by omega)
  have h₂ := hmin (n+d) (by omega)
  have h₃ := lag_diff (by omega : d ≤ n)
  omega

theorem criterion
    (h : ∀ n > 1000001, abrupt n →
      (∃ d ≤ n, 2*(d+1)+Fan.profile n d < (ordered (n-d)).card) ∨
      (∃ D, 2 < (pool n D).card) ∨
      ∃ d, 1 ≤ d ∧ d+53 ≤ n ∧ (same n d).card ≤ 2 * (opposite n d).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro i hi
  by_contra! ha
  obtain ⟨n,hn,hj,hf,h₁,h₂⟩ := obstruction hi ha
  rcases h n hn hj with ⟨d,hd,he⟩ | ⟨D,hD⟩ | ⟨d,hd,hu,he⟩
  · exact he.not_ge (hf d hd)
  · exact hD.not_ge (h₁ D)
  · exact he.not_gt (h₂ d hd hu)

end A239428.Scale

namespace A239428.Scale
open Edge Finset

theorem reflection_bound (v : ℕ → ℤ) (n : ℕ) :
    2*(∑ j ∈ range (n+1), v j)^2 ≤
    ((n:ℤ)+1)*((∑ j ∈ range (n+1), (v j)^2) + conv v v n) := by
  have h := sq_sum_le_card_mul_sum_sq (s := range (n+1)) (f := fun j => v j+v (n-j))
  have hr (f : ℕ → ℤ) :
      (∑ j ∈ range (n+1), f (n-j)) = ∑ j ∈ range (n+1), f j := by
    simpa using sum_range_reflect f (n+1)
  have ht := hr (fun j => (v j)^2)
  simp only [add_sq,sum_add_distrib,card_range,Nat.cast_add,Nat.cast_one,hr v,ht,
    mul_assoc,← mul_sum] at h
  unfold conv
  linarith only [h]

end A239428.Scale

namespace A239428.Scale
open Edge Lag Finset

def moving (h x : ℕ) : ℤ := ∑ i ∈ range h, delay i Q x

theorem moving_left (h n : ℕ) (f : ℕ → ℤ) :
    conv (moving h) f n = ∑ i ∈ range h, conv (delay i Q) f n := by
  simp only [conv,moving,sum_mul]
  rw [sum_comm]

theorem moving_square {h n : ℕ} (hn : 2*h ≤ n) :
    conv (moving h) (moving h) n =
    ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ) := by
  rw [moving_left]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [conv_comm,moving_left]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hq : Q 0 = 0 := by decide
  rw [← count_conv,← conv_delay hq Q i,show n-i-j+i=n-j by omega,conv_comm (delay i Q) Q,
    ← conv_delay hq (delay i Q) j,show n-j+j=n by omega]

theorem moving_bound {h n : ℕ} (hn : 2*h ≤ n) :
    2*(∑ j ∈ range (n+1), moving h j)^2 ≤
    ((n:ℤ)+1)*((∑ j ∈ range (n+1), (moving h j)^2) +
      ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ)) := by
  rw [← moving_square hn]
  exact reflection_bound _ _

end A239428.Scale
