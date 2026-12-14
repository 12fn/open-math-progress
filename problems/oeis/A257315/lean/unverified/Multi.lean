import Contact
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Link (B q r : ℕ) : Prop :=
  q.Prime ∧ r.Prime ∧ Odd q ∧ Odd r ∧ q ≠ r ∧
  ∃ p : ℕ, p.Prime ∧ q*r ∣ p+32 ∧ ClearTo B q (p+32) ∧
    ∀ d : ℕ, d.Prime → d ∣ p+32 → Odd d ∧ ClearTo B d r

lemma links (h : ¬Perm) (B D : ℕ) :
    ∃ Q : ℕ → ℕ, Function.Injective Q ∧ ∀ i, D < Q i ∧ Link B (Q i) (Q (i+1)) := by
  obtain ⟨Q,T,ht,hf,hs⟩ := final_path h
  obtain ⟨M,hm⟩ := small_factor_bound h B
  obtain ⟨N,_,hN⟩ := tail h (max D M)
  refine ⟨fun i => Q (N+i),?_,?_⟩
  · intro i j he
    apply Nat.add_left_cancel (n := N)
    apply ht.injective
    change Q (N+i) = Q (N+j) at he
    exact le_antisymm ((hf _).2 _ (he ▸ (hf (N+i)).1))
      ((hf _).2 _ (he.symm ▸ (hf (N+j)).1))
  intro i
  let k := N+i
  change D < Q k ∧ Link B (Q k) (Q (k+1))
  obtain ⟨⟨hi,hq,hd,hd'⟩,hlast⟩ := hf k
  obtain ⟨hi',hr,hrd,hrd'⟩ := hs k
  have hnk : N ≤ T k := le_trans (Nat.le_add_right _ _) (ht.id_le k)
  have hbig := hN (T k+1) (by omega)
  have hqg := hbig.trans_le (Nat.minFac_le_of_dvd hq.two_le hd')
  have hne : Q k ≠ Q (k+1) := by
    intro he
    exact (Nat.lt_succ_self _).not_ge (hlast _ ⟨hi',hq,hd',he.symm ▸ hrd'⟩)
  have hqr := ((Nat.coprime_primes hq hr).mpr hne).mul_dvd_of_dvd_of_dvd hd' hrd
  have ho := (a_odd_and_ge_35 hi').1
  obtain ⟨p,hp,he⟩ := a_prime_sub_32 (by omega : 1 ≤ T k+1)
  refine ⟨by omega,hq,hr,ho.of_dvd_nat hd',ho.of_dvd_nat hrd,hne,p,hp,?_⟩
  rw [← he]
  refine ⟨hqr,clear_departure hm hi hq hd (by omega),?_⟩
  intro d hdp hdd
  have hdg := hbig.trans_le (Nat.minFac_le_of_dvd hdp.two_le hdd)
  have hg := (a_odd_and_ge_35 (by omega : 2 ≤ T k+1+1)).2
  exact ⟨ho.of_dvd_nat hdd,(clear_departure hm hi' hdp hdd (by omega)).mono
    (Nat.le_of_dvd (by omega) hrd')⟩

lemma last_small {Q : ℕ → ℕ} (hQ : Function.Injective Q) {X : ℕ} (hX : Q 0 ≤ X) :
    ∃ i, Q i ≤ X ∧ ∀ j > i, X < Q j := by
  let S := Q ⁻¹' Set.Iic X
  have hfin : S.Finite := (Set.finite_Iic X).preimage hQ.injOn
  have hn : S.Nonempty := ⟨0,hX⟩
  refine ⟨sSup S,Nat.sSup_mem hn hfin.bddAbove,?_⟩
  intro j hj
  exact lt_of_not_ge (fun hle => hj.not_ge (le_csSup hfin.bddAbove (show j ∈ S from hle)))

lemma link_crossing (h : ¬Perm) (B D : ℕ) :
    ∃ Y, ∀ X ≥ Y, ∃ q r s : ℕ, D < q ∧ q ≤ X ∧ X < r ∧ X < s ∧
      Link B q r ∧ Link B r s := by
  obtain ⟨Q,hQ,hf⟩ := links h B D
  refine ⟨Q 0,?_⟩
  intro X hX
  obtain ⟨i,hi,hl⟩ := last_small hQ hX
  exact ⟨Q i,Q (i+1),Q (i+1+1),(hf i).1,hi,hl _ (by omega),hl _ (by omega),
    (hf i).2,(hf (i+1)).2⟩

lemma product_bound {q r d y : ℕ} (hq : 0 < q) (hqr : q < r)
    (hm : q*r*d ≤ y) (hy : y^5 ≤ q^12) (hd : r^5 ≤ d^12) : False := by
  have hb : q^10*d^5 ≤ q^10*q^2 := by
    calc
      q^10*d^5 = (q*q*d)^5 := by ring
      _ ≤ y^5 := Nat.pow_le_pow_left
        ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqr.le)).trans hm) _
      _ ≤ q^12 := hy
      _ = q^10*q^2 := by ring
  have hdq := Nat.le_of_mul_le_mul_left hb (by positivity : 0 < q^10)
  have hc : q^25 < q^24 := by
    calc
      q^25 = (q^5)^5 := by ring
      _ < (r^5)^5 := Nat.pow_lt_pow_left (Nat.pow_lt_pow_left hqr (by decide)) (by decide)
      _ ≤ (d^12)^5 := Nat.pow_le_pow_left hd _
      _ = (d^5)^12 := by ring
      _ ≤ (q^2)^12 := Nat.pow_le_pow_left hdq _
      _ = q^24 := by ring
  exact hc.not_ge (Nat.pow_le_pow_right hq (by decide))

def Bound12 (B A : ℕ) : Prop :=
  ∀ d y : ℕ, d.Prime → Odd d → A < y → ClearTo B d y → y^5 ≤ d^12

lemma exact_product {B A q r : ℕ} (hb : Bound12 B A) (ha : A < r)
    (hl : Link B q r) (hqr : q < r) :
    (q*r - 32).Prime ∧ ClearTo B q (q*r) := by
  obtain ⟨hq,_,ho,_,_,p,hp,hd,hc,hall⟩ := hl
  have hy := (Nat.le_of_dvd (by omega) (dvd_of_mul_left_dvd hd))
  have hbq := hb q (p+32) hq ho (ha.trans_le hy) hc
  obtain ⟨k,hk⟩ := hd
  have hk1 : k = 1 := by
    by_contra hne
    have hkp := Nat.minFac_prime hne
    have hdiv : q*r*k.minFac ∣ p+32 := hk.symm ▸ Nat.mul_dvd_mul_left (q*r) (Nat.minFac_dvd k)
    obtain ⟨hod,hcd⟩ := hall _ hkp (dvd_of_mul_left_dvd hdiv)
    exact product_bound hq.pos hqr (Nat.le_of_dvd (by omega) hdiv)
      hbq (hb _ _ hkp hod ha hcd)
  rw [hk1,mul_one] at hk
  rw [← hk,Nat.add_sub_cancel]
  exact ⟨hp,hc⟩

theorem semiprime_obstruction (h : ¬Perm) {B A : ℕ} (hb : Bound12 B A) (D : ℕ) :
    ∃ Y, ∀ X ≥ Y, ∃ q r : ℕ, D < q ∧ q ≤ X ∧ X < r ∧ q.Prime ∧ r.Prime ∧
      (q*r-32).Prime ∧ ClearTo B q (q*r) ∧ ClearTo B r (r*X) := by
  obtain ⟨Y,hY⟩ := link_crossing h B (max D A)
  refine ⟨Y,?_⟩
  intro X hX
  obtain ⟨q,r,s,hq,hqx,hr,hs,hl,hl'⟩ := hY X hX
  obtain ⟨hp,hc⟩ := exact_product hb (by omega) hl (by omega)
  obtain ⟨_,_,_,_,_,p,_,hd,hc',_⟩ := hl'
  exact ⟨q,r,by omega,hqx,hr,hl.1,hl.2.1,hp,hc,
    hc'.mono ((Nat.mul_le_mul_left r hs.le).trans (Nat.le_of_dvd (by omega) hd))⟩

theorem perm_of_no_semiprimes {B A D : ℕ} (hb : Bound12 B A)
    (hc : ∀ q r : ℕ, D < q → q < r → q.Prime → r.Prime →
      (q*r-32).Prime → ClearTo B q (q*r) → ¬ClearTo B r (q*r)) : Perm := by
  by_contra h
  obtain ⟨Y,hY⟩ := semiprime_obstruction h hb D
  obtain ⟨q,r,hq,hqx,hr,hqp,hrp,hp,hc1,hc2⟩ := hY Y le_rfl
  refine hc q r hq (hqx.trans_lt hr) hqp hrp hp hc1 (hc2.mono ?_)
  rw [Nat.mul_comm q r]
  exact Nat.mul_le_mul_left _ hqx

