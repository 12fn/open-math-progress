import Runs
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

lemma early_cost {B : ℕ} (hB : 3 ≤ B) (N : ℕ) :
    ∃ C, ∀ Y ≥ C, ∀ i ≤ N, ∀ q : ℕ, Shared q i → ¬ClearTo B q Y := by
  obtain ⟨C,hC⟩ := uniform_dirichlet 0 (L N).sum
  refine ⟨C,?_⟩
  rintro Y hY i hi q ⟨hi2,hq,hd,_⟩ hc
  obtain ⟨ho,hge⟩ := a_odd_and_ge_35 hi2
  have hle := List.le_sum_of_mem ((mem_L_iff_exists_a N (a i)).mpr ⟨i,by omega,by omega,rfl⟩)
  have hl := (Nat.le_of_dvd (by omega) hd).trans hle
  obtain ⟨p,hp,_,hdq,h3,hpc⟩ := hC q hl (ho.of_dvd_nat hd)
  exact hc p hp hdq (hpc.trans hY) ⟨3,Nat.prime_three,hB,h3⟩


lemma last_low (h : ¬Perm) {B : ℕ} (hB : 3 ≤ B) (N : ℕ) :
    ∃ C, ∀ Y ≥ C, ∃ n q r : ℕ, N ≤ n ∧ Shared q n ∧ Shared r (n+1) ∧
      ¬ClearTo B q Y ∧ ClearTo B r Y ∧ ¬ q ∣ a (n+1+1) ∧
      ∀ j > n, ∀ t, Shared t j → ClearTo B t Y := by
  obtain ⟨C,hC⟩ := early_cost hB (N+2)
  refine ⟨C,?_⟩
  intro Y hY
  let S : Set ℕ := {i | ∃ q, Shared q i ∧ ¬ClearTo B q Y}
  obtain ⟨s,hs⟩ := has_shared (N+2) (by omega)
  have hmem : N+2 ∈ S := ⟨s,hs,hC Y hY _ le_rfl s hs⟩
  have hb : BddAbove S := by
    obtain ⟨i,_,ht⟩ := tail h Y
    refine ⟨i,?_⟩
    rintro j ⟨r,hr,hno⟩
    by_contra! hgt
    apply hno
    intro p hp hd hle
    have hl := Nat.le_of_dvd (by omega) hd
    have hg := (ht j hgt.le).trans_le (Nat.minFac_le_of_dvd hr.2.1.two_le hr.2.2.1)
    omega
  let n := sSup S
  obtain ⟨q,hq,hcq⟩ := Nat.sSup_mem (show S.Nonempty from ⟨_,hmem⟩) hb
  have hn : N+2 ≤ n := le_csSup hb hmem
  obtain ⟨r,hr⟩ := has_shared (n+1) (by omega)
  have hnot : n+1 ∉ S :=
    fun hm => (Nat.lt_succ_self n).not_ge (le_csSup hb hm)
  refine ⟨n,q,r,by omega,hq,hr,hcq,?_,?_,?_⟩
  · exact of_not_not (fun hn => hnot ⟨r,hr,hn⟩)
  · exact fun hd => hnot ⟨q,⟨hr.1,hq.2.1,hq.2.2.2,hd⟩,hcq⟩

  · intro j hj t ht
    exact of_not_not (fun hn => hj.not_ge (le_csSup hb (show j ∈ S from ⟨t,ht,hn⟩)))

theorem separated_edges (h : ¬Perm) {B : ℕ} (hB : 3 ≤ B) (D : ℕ) :
    ∃ C, ∀ Y ≥ C, ∃ q r : ℕ, D < q ∧ D < r ∧ Edge B q r ∧
      ¬ClearTo B q Y ∧ ClearTo B r Y := by
  obtain ⟨M,hm⟩ := small_factor_bound h B
  obtain ⟨N,_,hN⟩ := tail h (max D M)
  obtain ⟨C,hC⟩ := last_low h hB N
  refine ⟨C,?_⟩
  intro Y hY
  obtain ⟨n,q,r,hn,hq,hr,hnq,hcr,hno,_⟩ := hC Y hY
  have hlow := hN (n+1) (by omega)
  have hqg := hlow.trans_le (Nat.minFac_le_of_dvd hq.2.1.two_le hq.2.2.2)
  have hrg := hlow.trans_le (Nat.minFac_le_of_dvd hr.2.1.two_le hr.2.2.1)
  refine ⟨q,r,by omega,by omega,?_,hnq,hcr⟩
  obtain ⟨hi,hqp,hd,hd'⟩ := hq
  obtain ⟨hi',hrp,hrd,hrd'⟩ := hr
  have hne : q ≠ r := by rintro rfl; exact hno hrd'
  have hqr := ((Nat.coprime_primes hqp hrp).mpr hne).mul_dvd_of_dvd_of_dvd hd' hrd
  obtain ⟨p,hp,he⟩ := a_prime_sub_32 (by omega : 1 ≤ n+1)
  obtain ⟨s,hs,he'⟩ := a_prime_sub_32 (by omega : 1 ≤ n+1+1)
  have ho := (a_odd_and_ge_35 hi').1
  refine ⟨hqp,hrp,ho.of_dvd_nat hd',ho.of_dvd_nat hrd,hne,p,s,hp,hs,?_⟩
  rw [← he, ← he']
  exact ⟨hqr,hrd',hno,clear_departure hm hi hqp hd (by omega),
    clear_departure hm hi' hqp hd' (by omega),clear_departure hm hi' hrp hrd (by omega)⟩

lemma ClearTo.mono {B q m n : ℕ} (h : ClearTo B q n) (hm : m ≤ n) : ClearTo B q m :=
  fun p hp hd hle => h p hp hd (hle.trans hm)

theorem mutual_obstruction (h : ¬Perm) {B : ℕ} (hB : 3 ≤ B) (D : ℕ) :
    ∃ C, ∀ Y ≥ C, ∃ q r p : ℕ, D < q ∧ D < r ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
      p.Prime ∧ q*r ∣ p+32 ∧ p+32 < Y ∧ ClearTo B q (p+32) ∧
      ¬ClearTo B q Y ∧ ClearTo B r Y := by
  obtain ⟨C,hC⟩ := separated_edges h hB D
  refine ⟨C,?_⟩
  intro Y hY
  obtain ⟨q,r,hq,hr,⟨hqp,hrp,_,_,hne,p,_,hp,_,hd,_,_,hc,_⟩,hnq,hcr⟩ := hC Y hY
  exact ⟨q,r,p,hq,hr,hqp,hrp,hne,hp,hd,
    lt_of_not_ge (fun hle => hnq (hc.mono hle)),hc,hnq,hcr⟩

theorem perm_of_no_mutual {B D : ℕ} (hB : 3 ≤ B)
    (hc : ∀ q r p : ℕ, D < q → D < r → q.Prime → r.Prime → q ≠ r →
      p.Prime → q*r ∣ p+32 → ClearTo B q (p+32) → ¬ClearTo B r (p+32)) :
    Perm := by
  by_contra h
  obtain ⟨C,hC⟩ := mutual_obstruction h hB D
  obtain ⟨q,r,p,hq,hr,hqp,hrp,hne,hp,hd,hlt,hc1,_,hc2⟩ := hC C le_rfl
  exact hc q r p hq hr hqp hrp hne hp hd hc1 (hc2.mono hlt.le)

theorem perm_of_separation {B D : ℕ} (hB : 3 ≤ B)
    (hc : ∀ C : ℕ, ∃ Y ≥ C, ∀ q r : ℕ, D < q → D < r → Edge B q r →
      ClearTo B r Y → ClearTo B q Y) : Perm := by
  by_contra h
  obtain ⟨C,hC⟩ := separated_edges h hB D
  obtain ⟨Y,hY,hc'⟩ := hc C
  obtain ⟨q,r,hq,hr,he,hnq,hcr⟩ := hC Y hY
  exact hnq (hc' q r hq hr he hcr)
