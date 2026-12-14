import Arare
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def shortPrimes (R n : ℕ) := n.primeFactors.filter (· ≤ Z R)
def smallExp (R : ℕ) := 6*R*J R
def baseCap (R : ℕ) := 40*R*smallExp R
def upperCap (R : ℕ) := 2 + 3*baseCap R + 800*R^2 + J R

lemma small_prime_count {n a : ℕ} (hn : 0 < n) (ha : n ≤ 2^a) :
    n.primeFactors.card ≤ a := by
  have hh : 2^n.primeFactors.card ≤ n := calc
    _ = ∏ _ ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod' (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ _ := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  exact le_of_not_gt fun he => (Nat.pow_lt_pow_right (by decide : 1 < 2) he).not_ge (hh.trans ha)

lemma short_mono {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) (R : ℕ) :
    shortPrimes R m ⊆ shortPrimes R n :=
  filter_subset_filter _ (Nat.primeFactors_mono h hn)

lemma large_support {R Y A B C r n : ℕ} (hr : 1 ≤ r) (hy : r ≤ Y)
    (hz : Z R ^ J R ≤ r) (he : (A*r+B) ≡ C [MOD n])
    (hc : J R ≤ ((shortPrimes R n).filter (fun p => ¬p ∣ A)).card) :
    r ∈ rareLine Y (J R) A B C := by
  obtain ⟨s,hs,hc'⟩ := exists_subset_card_eq hc
  let f := fun t : Finset ℕ => ∏ p ∈ t, p
  have hm {t : Finset ℕ} (ht : t ∈ s.powerset) : t ⊆ n.primeFactors :=
    fun _ h => (mem_filter.mp (mem_filter.mp (hs (mem_powerset.mp ht h))).1).1
  have hi : Set.InjOn f ↑s.powerset := by
    intro t ht u hu he'
    unfold f at he'
    rw [← Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hm ht hp)),
      ← Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hm hu hp)),he']
  have hsub : s.powerset.image f ⊆ (Icc 1 Y).filter (goodD A B C r) := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    have htd := mem_powerset.mp ht
    have hd0 : 0 < f t := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (hm ht hp)).pos)
    have hd : f t ≤ r := calc
      _ ≤ (Z R)^t.card := prod_le_pow_card t id _ fun p hp =>
        (mem_filter.mp (mem_filter.mp (hs (htd hp))).1).2
      _ ≤ (Z R)^J R := Nat.pow_le_pow_right (by unfold Z; positivity)
        ((card_le_card htd).trans_eq hc')
      _ ≤ _ := hz
    have hdiv : f t ∣ n :=
      (prod_dvd_prod_of_subset _ _ id (hm ht)).trans (Nat.prod_primeFactors_dvd n)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0,hd.trans hy⟩,hd,?_,he.of_dvd hdiv⟩
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (hm ht hp)).coprime_iff_not_dvd.mpr
      (mem_filter.mp (hs (htd hp))).2
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hi,card_powerset,hc'] at hcard
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,hy⟩,hcard⟩

lemma rare_mem {R Y k u r g h : ℕ} {A B C : ℕ → ℕ → ℕ → ℕ}
    (hk : 0 < k) (hy : k ≤ Y) (hu : 0 < u) (hg : g ∈ Icc 1 (capG R))
    (hh : h ∈ Icc 1 (capG R)) (hd : u*r ∣ k)
    (hr : r ∈ rareLine Y (J R) (A u g h) (B u g h) (C u g h)) :
    k ∈ rareCase R Y A B C := by
  have hux := (Nat.le_of_dvd hk ((dvd_mul_right u r).trans hd)).trans hy
  refine mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨h,hh,mem_biUnion.mpr ⟨u,mem_Icc.mpr
    ⟨hu,hux⟩,mem_biUnion.mpr ⟨r,hr,?_⟩⟩⟩⟩
  exact mem_image.mpr ⟨k-1,mem_filter.mpr ⟨mem_range.mpr (by omega),
    by rwa [Nat.sub_add_cancel hk]⟩,by omega⟩

lemma pred_support {R Y k r : ℕ} (hR : 1 ≤ R) (hk : 0 < k) (hy : k ≤ Y)
    (hb : k ∉ badSimple R Y) (hp : Nat.Prime r) (hd : r ∣ k) :
    (shortPrimes R (r-1)).card ≤ smallExp R := by
  have hr := hp.one_lt
  by_cases hz : Z R ^ J R ≤ r
  · have h1 : J R ≤ smallExp R :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 6*R)
    by_contra! hc
    have he : (1*r+0) ≡ 1 [MOD (r-1)] := by
      rw [one_mul,add_zero]
      exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' hr.le).mpr (dvd_refl _))
    have h2 : 1 ∈ Icc 1 (capG R) := mem_Icc.mpr ⟨le_rfl,by exact Nat.one_le_pow _ _ (by decide)⟩
    apply hb
    refine rare_mem hk hy (by decide : 0 < 1) h2 h2 (by simpa using hd : 1*r ∣ k) ?_
    refine large_support hr.le ((Nat.le_of_dvd hk hd).trans hy) hz he ?_
    have hf : (shortPrimes R (r-1)).filter (fun p => ¬p ∣ 1) = shortPrimes R (r-1) :=
      filter_eq_self.mpr (fun _ h => (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).not_dvd_one)
    rw [hf]
    omega
  · have he : Z R ^ J R = 2^smallExp R := by rw [Z,← pow_mul]; rfl
    rw [he] at hz
    exact (card_filter_le ..).trans (small_prime_count (by omega) (by omega))

#print axioms pred_support

lemma short_mul {R a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (shortPrimes R (a*b)).card ≤ (shortPrimes R a).card + (shortPrimes R b).card := by
  unfold shortPrimes
  rw [Nat.primeFactors_mul ha.ne' hb.ne',filter_union]
  exact card_union_le ..

lemma short_prod {R H : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ s, 0 < f p ∧ (shortPrimes R (f p)).card ≤ H) :
    (shortPrimes R (s.prod f)).card ≤ s.card * H := by
  induction s using Finset.induction_on with
  | empty => simp [shortPrimes]
  | @insert p s hp ih =>
    have h' := fun q hq => h q (mem_insert_of_mem hq)
    obtain ⟨ha,hb⟩ := h p (mem_insert_self ..)
    rw [prod_insert hp,card_insert_of_notMem hp,add_mul,one_mul,add_comm]
    exact (short_mul ha (prod_pos fun q hq => (h' q hq).1)).trans (Nat.add_le_add hb (ih h'))

structure Ordinary (R Y k : ℕ) : Prop where
  hr : 1 ≤ R
  hs : Squarefree k
  ho : Odd k
  hy : k ≤ Y
  hc : k.primeFactors.card ≤ 40*R
  hov : k ∉ overlap Y (threshold R)
  h1 : k ∉ badSimple R Y
  h2 : k ∉ badSlope R Y

lemma Ordinary.lam_support {R Y k m : ℕ} (h : Ordinary R Y k) (hd : m ∣ k) :
    (shortPrimes R (carmichael m)).card ≤ baseCap R := by
  have hp : ∀ q ∈ m.primeFactors, 0 < carmichael q ∧
      (shortPrimes R (carmichael q)).card ≤ smallExp R := by
    intro q hq
    have hdq := (Nat.dvd_of_mem_primeFactors hq).trans hd
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      have ho := Nat.odd_iff.mp h.ho
      rintro rfl; omega
    refine ⟨lam_pos hq'.pos,?_⟩
    rw [lam_prime hq' hq2]
    exact pred_support h.hr (Nat.pos_of_ne_zero h.hs.ne_zero) h.hy h.h1 hq' hdq
  have hs := h.hs.squarefree_of_dvd hd
  rw [sqfree_lcm hs]
  refine (card_le_card (short_mono (lcm_dvd_prod ..)
    (prod_pos (fun q hq => (hp q hq).1)).ne' R)).trans ?_
  exact (short_prod hp).trans (Nat.mul_le_mul_right _
    ((card_le_card (Nat.primeFactors_mono hd h.hs.ne_zero)).trans h.hc))

#print axioms Ordinary.lam_support
