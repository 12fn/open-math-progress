import Bfee
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

lemma feeCost_pos : 0 < feeCost := by unfold feeCost; positivity

lemma High.trimmed {R L b E : ℕ} (hr : High R)
    (hl : smallMods R ⊆ L.primeFactors) (hL : L ∣ E) (hb : b ∣ E)
    (he : 0 < E) (hu : ratio E ≤ sharpW R) :
    trimmed b L ≤ feeCost := by
  let A := b.primeFactors.filter (fun p => ¬p ∣ L)
  have hd : Disjoint A (smallMods R) :=
    disjoint_left.mpr fun _ hp h => (mem_filter.mp hp).2 (Nat.dvd_of_mem_primeFactors (hl h))
  have hs : A ∪ smallMods R ⊆ E.primeFactors :=
    union_subset ((filter_subset _ _).trans (Nat.primeFactors_mono hb he.ne'))
      (hl.trans (Nat.primeFactors_mono hL he.ne'))
  apply le_of_mul_le_mul_right _ (fee_pos (small_prime R))
  have hm := fee_mono hs (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [OMA.A277312.fee,prod_union hd] at hm
  exact hm.trans (hu.trans hr.fee)

lemma Ordinary.trim_bound {R k X m g : ℕ} (hr : High R) (hX : 2 ≤ X) (hm : 2 < m)
    (hd : g ∈ divs X m) (hgcap : g ≤ capG R) (ho : Ordinary R X k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR R) (hs : smallMods R ⊆ (carmichael m).primeFactors) :
    trimmed (g*m-carmichael m) (carmichael m) ≤ feeCost := by
  obtain ⟨hgd,hmg⟩ := mem_filter.mp hd
  have hg := Nat.pos_of_mem_divisors hgd
  have hL := lam_pos (show 0 < m by omega)
  have hl := lam_lt (show 1 < m by omega)
  let b := g*m - carmichael m
  have hb : 0 < b := by have := Nat.le_mul_of_pos_left m hg; omega
  have hE : 2*g*b*carmichael m ≤ X^5 := by
    have hg' := (Nat.le_mul_of_pos_left g (show 0 < m by omega)).trans hmg
    have hm' := (Nat.le_mul_of_pos_right m hg).trans hmg
    have hb' : b ≤ X := (Nat.sub_le _ _).trans ((mul_comm g m).le.trans hmg)
    calc
      _ ≤ X*X*X*X := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hX hg') hb') (hl.le.trans hm')
      _ = X^4 := by ring
      _ ≤ X^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsg := ho.total_support hdm hm (mem_Icc.mpr ⟨hg,hgcap⟩) (Nat.dvd_of_mem_divisors hgd)
  have hp : 0 < 2*g*b*carmichael m := by positivity
  exact hr.trimmed hs (dvd_mul_left ..) (dvd_mul_of_dvd_left (dvd_mul_left ..) _) hp
    (sharp_ratio hp (hE.trans (Nat.pow_le_pow_left hsize _)) hsg hr.hu)

lemma coprime_witness {p k : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) : k.Coprime (carmichael k) := by
  obtain ⟨hlt,ho,hs,hn⟩ := witness_shape hp (by omega) hk he
  apply Nat.coprime_of_dvd
  intro q hq hqk hd
  have hqp := witness_factor_lt hp hp2 hk he (Nat.mem_primeFactors.mpr ⟨hq,hqk,hs.ne_zero⟩)
  have hq' : q ∣ p := he ▸ Nat.dvd_sub hqk hd
  exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq')

lemma cofactor_mods {R m q : ℕ} (hr : 4 ≤ R) (ho : Odd m) (hq : q.Prime)
    (hm : ∀ l ∈ smallMods R, R ≤ l * cnt l (m*q)) :
    smallMods R ⊆ (carmichael m).primeFactors := by
  have hm0 : 0 < m := by have := Nat.odd_iff.mp ho; omega
  intro l hl
  obtain ⟨hp,hs,_⟩ := small_mem.mp hl
  have hlR : l < R := by
    have h1 : 2 ≤ R.sqrt := Nat.le_sqrt.mpr hr
    have h2 := Nat.sqrt_le R
    nlinarith
  refine Nat.mem_primeFactors.mpr ⟨hp,divides_lam ho hp ?_,(lam_pos hm0).ne'⟩
  have hs' : ((m*q).primeFactors.filter (fun p => p%l=1)) ⊆
      insert q (m.primeFactors.filter (fun p => p%l=1)) := by
    intro p h
    obtain ⟨h',he⟩ := mem_filter.mp h
    have hpr := Nat.prime_of_mem_primeFactors h'
    rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors h') with hpm|hpq
    · exact mem_insert_of_mem (mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpr,hpm,hm0.ne'⟩,he⟩)
    exact mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hpr hq).mp hpq))
  have hcnt : cnt l (m*q) ≤ cnt l m + 1 := (card_le_card hs').trans (card_insert_le ..)
  by_contra! hz
  have h1 := (hm l hl).trans (Nat.mul_le_mul_left l hcnt)
  rw [show cnt l m = 0 by omega,zero_add,mul_one] at h1
  omega

#print axioms Ordinary.trim_bound
#print axioms cofactor_mods
#print axioms coprime_witness
