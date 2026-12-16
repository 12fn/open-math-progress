import general
namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k m g d e C X M L D p q : ℕ}

def Cleared (n X : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ X → (¬ ∃ j : ℕ, n = 2^j) →
    ∀ k, Related n k → ¬ p^(2^n-n).factorization p ∣ 2^k-k

structure Portion (n L M X : ℕ) : Prop where
  mid : shift n ≤ 2*M
  up : M ≤ n
  size : 2^M ≤ 2*X
  dvd : X ∣ 2^n-n
  odd : Nat.Coprime 2 X
  clean : Cleared n X
  near : ∀ D, 4*L*(16*D+L+1) ≤ n → Gap D X (2^M)

theorem Large.fifth (h : Large n L) : L^5 < n := by
  have := h.lower (by decide : 5 ≤ 63)
  have := h.parts.1
  omega

theorem Large.precision (h : Large n L) (hd : 4*L*(16*D+L+1) ≤ n) :
    2*L*(16*D+L+1) ≤ shift n := by
  have := h.first
  have := h.parts.2.2.1
  nlinarith only [h.first,h.parts.2.2.1,hd]

theorem Large.simple (h : Large n L) (he : ¬∃ k, Related n k ∧ ¬∃ j : ℕ, n = 2^j) :
    Portion n L (shift n) (2^shift n-rest n) := by
  have hn := h.parts.1
  have hu := h.parts.2.2.1
  have hr := h.parts.2.2.2.2
  have hl := h.lo
  have hh := h.first
  refine ⟨by omega,h.parts.2.2.2.1,?_,?_,rest_coprime hn,?_,?_⟩
  · have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L+1 ≤ shift n)
    rw [pow_succ] at ha; omega
  · rw [split_sub hn]; exact dvd_mul_left _ _
  · intro p hp hpx hnp k hk _
    exact he ⟨k,hk,hnp⟩
  intro D hd
  have hc := h.precision hd
  have h1 : 16*D+L ≤ shift n := (Nat.le_succ _).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*L)).trans hc)
  constructor
  · rw [Nat.sub_eq_zero_of_le (Nat.sub_le _ _),mul_zero]; exact Nat.zero_le _
  · rw [Nat.sub_sub_self (rest_lt hn).le]
    exact (Nat.mul_le_mul_left _ hr).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h1)

theorem clear_factor (h : Large n L) (hr : Related n k)
    (hc : d.Coprime e) (h1 : shift n = g*d) (h2 : shift k = g*e)
    (h3 : rest n = C^d) (h4 : rest k = C^e) (h5 : C < 2^g)
    (hX : 2^shift n-rest n = (2^g-C)*X) (ho : Nat.Coprime 2 X) : Cleared n X := by
  intro p hp hpx hpow j hj hd
  have hn := h.parts.1
  obtain ⟨q,hq,hq2,hqn⟩ := odd_witness hn hpow
  have hl := h.lo
  have hjk := related_eq hj hr hq hq2 hqn h.up (by omega) h.fifth
  subst j
  have hk : 0 < k := by have := hr.1; omega
  let v := (2^n-n).factorization p
  have hp' := (ho.of_dvd_right hpx).symm.pow_left v
  have hn' : p^v ∣ 2^n-n := Nat.ordProj_dvd (2^n-n) p
  rw [split_sub hn] at hn'
  rw [split_sub hk] at hd
  have hn'' := (hp'.pow_right _).dvd_of_dvd_mul_left hn'
  have hk'' := (hp'.pow_right _).dvd_of_dvd_mul_left hd
  rw [h1,h3,pow_mul] at hn''
  rw [h2,h4,pow_mul] at hk''
  have hdv := common_divisor (hp'.symm.pow_left g) h5.le hc hn'' hk''
  have hdv' : p^(v+1) ∣ 2^n-n := by
    rw [pow_succ,split_sub hn,hX]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hdv hpx) _
  have ha := (hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hdv'
  exact (Nat.not_succ_le_self v) ha

theorem Large.portion (h : Large n L) : ∃ M X : ℕ, Portion n L M X := by
  by_cases hh : ∃ k, Related n k ∧ ¬∃ j : ℕ, n = 2^j
  case neg => exact ⟨_,_,h.simple hh⟩
  obtain ⟨k,hr,hpow⟩ := hh
  obtain ⟨t,l,a,ht,htl,hl,_,he,hp⟩ := normalized_relation hr hpow h.up
  have hn := h.parts.1
  obtain ⟨hu,hv⟩ := reduced hn he hp
  obtain ⟨g,C,d,e,he',hed,hd,hc,h1,h2,h3,h4⟩ := common_base ht htl hl hu hv
  have h5 : C < 2^g := by
    have ha := rest_lt hn
    rw [h1,h3,pow_mul] at ha
    exact lt_of_not_ge fun hh => ha.not_ge (Nat.pow_le_pow_left hh _)
  have hdv : 2^g-C ∣ 2^shift n-rest n := by rw [h1,h3,pow_mul]; exact Nat.sub_dvd_pow_sub_pow _ _ _
  obtain ⟨X,hX⟩ := hdv
  let M := shift n-g
  have h6 : 2*g ≤ shift n := by rw [h1,mul_comm 2]; exact Nat.mul_le_mul_left g (by omega)
  have h7 : g+M = shift n := Nat.add_sub_of_le (by omega)
  have ho := (rest_coprime hn).of_dvd_right (show X ∣ 2^shift n-rest n by rw [hX]; exact dvd_mul_left _ _)
  have hgap (D : ℕ) (hb : 16*D+L+1 ≤ g) :
      Gap D X (2^M) ∧ 2^M ≤ 2*X := by
    have hE := h.parts.2.2.2.2
    have hC := (Nat.le_self_pow (by omega : d ≠ 0) C).trans (h3.symm.trans_le hE)
    exact quotient_gap hC hE hb (by rw [h7,hX])
  refine ⟨M,X,by omega,(Nat.sub_le _ _).trans h.parts.2.2.2.1,
    (hgap _ (h.g_bound hd h1)).2,?_,ho,clear_factor h hr hc h1 h2 h3 h4 h5 hX ho,?_⟩
  · rw [split_sub hn,hX]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  intro D hD
  apply (hgap D _).1
  apply Nat.le_of_mul_le_mul_left _ (by have := h.lo; omega : 0 < 2*L)
  exact (h.precision hD).trans (by rw [h1,mul_comm g]; exact Nat.mul_le_mul_right _ (by omega))

theorem Portion.pos (h : Portion n L M X) : 0 < X :=
  Nat.pos_of_dvd_of_pos h.dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self)

theorem Portion.limit (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hd : p ∣ X) : p ≤ 2^(2*L*rootWidth n L) := by
  have hd' := hd.trans hh.dvd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd'
  obtain ⟨hD,hT,ht,_⟩ := root_params h
  by_contra! hl
  have hhi : 2^(L*rootWidth n L)*n^(rootWidth n L) < p := by
    apply lt_of_le_of_lt _ hl
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.up _)).trans
    rw [← pow_mul,← pow_add]; exact le_of_eq (by congr 1; ring)
  obtain ⟨hnp,hr,hu⟩ := large_prime_structure hk hkn hpk hd' hT hD hp ht hhi
  exact hh.clean p hp hd hnp k hr (hu _ (Nat.ordProj_dvd _ _))

theorem Portion.dominant (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hx : p ∣ X)
    (he : ∀ a : ℕ, p^X.factorization p ≤ 2^a → n ≤ 8*a) :
    p ≤ 2^(5120*L) := by
  have hd := hx.trans hh.dvd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd
  let v := (2^n-n).factorization p
  have hv : 0 < v := (hp.dvd_iff_one_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hd
  have hle : X.factorization p ≤ v := (hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp ((Nat.ordProj_dvd _ _).trans hh.dvd)
  have hu (a : ℕ) (ha : p^v ≤ 2^a) := he a ((Nat.pow_le_pow_right hp.pos hle).trans ha)
  by_contra! hl
  rcases lifted_power_bound h.up hk hkn hp hv (by decide : 0 < 64)
    (by omega : n ≤ 64*(n/64+1)) hl hpk (Nat.ordProj_dvd _ _) with ⟨hr,htr⟩|hlo
  · have hnk := hu k ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) htr).trans
      (Nat.sub_le _ _))
    apply hh.clean p hp hx _ k hr htr
    apply no_power_two_ratio (D := 0) hr _ hnk hpk hd
    rw [pow_zero,one_mul]
    exact (Nat.pow_le_pow_left h.up 8).trans_lt (by
      rw [← pow_mul]; exact (Nat.pow_le_pow_right (by decide) (by omega : L*8 ≤ 5120*L)).trans_lt hl)
  have := hu _ hlo
  have := h.first
  have := h.lo
  omega

def cofactor (X p : ℕ) := X / p^X.factorization p

theorem small_cost (h : Large n L) {b : ℕ} (hb : L^26*b ≤ n) :
    4*L*(16*cost (5120*L) b L+L+1) ≤ n := by
  have hl := h.lo
  have h1 := cost_upper hl b
  have h2 := Nat.mul_le_mul_right (L^25*b) (by omega : 16 ≤ L)
  have h3 := h.lower (by decide : 2 ≤ 63)
  have h4 : L ≤ L^2 := Nat.le_self_pow (by decide) _
  unfold cost at *
  nlinarith only [Nat.mul_le_mul_left L h1,h2,h3,h4,hb]

theorem Portion.excess (h : Large n L) (hh : Portion n L M X)
    (hbad : ¬∃ p, Prim n p) (hp : p.Prime) :
    n < L^26*(Nat.log 2 (cofactor X p)+1) := by
  let v := X.factorization p
  let Q := cofactor X p
  let b := max 3 (Nat.log 2 Q+1)
  have hX : p^v*Q = X := Nat.ordProj_mul_ordCompl_eq_self X p
  have hQ : 0 < Q := Nat.pos_of_mul_pos_left (hX.trans_gt hh.pos)
  have hb : 3 ≤ b := le_max_left _ _
  have hQ' : Q ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide) _).le.trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  by_contra! hsmall
  have hl := h.lo
  have h1 := h.lower (by decide : 26 ≤ 63)
  have hb' : L^26*b ≤ n := by
    unfold b
    rcases le_total 3 (Nat.log 2 Q+1) with hhq|hhq
    · rw [max_eq_right hhq]; exact hsmall
    rw [max_eq_left hhq]; omega
  have hn := h.parts.2.2.1
  have hmid := hh.mid
  have hs := hh.size
  have h2 := h.first
  have h3 : 1024*b ≤ n := (Nat.mul_le_mul_right b
    (hl.trans (Nat.le_self_pow (by decide : 26 ≠ 0) L))).trans hb'
  have he (a : ℕ) (ha : p^v ≤ 2^a) : M ≤ 1+a+b := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply hs.trans
    rw [← hX,pow_add,pow_add,pow_one,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hQ')
  have hu (a : ℕ) (ha : p^v ≤ 2^a) : n ≤ 8*a := by have := he a ha; omega
  have hv : 0 < v := by
    by_contra! hv0
    have := hu 0 (by rw [show v = 0 by omega]; simp)
    omega
  have hx := (hp.dvd_iff_one_le_factorization hh.pos.ne').mpr hv
  have hp2 : p ≠ 2 := fun he => Nat.prime_two.coprime_iff_not_dvd.mp hh.odd (he ▸ hx)
  have hP := hh.dominant h hbad hp hx hu
  have h4 : p^v ≤ 2^(5120*L*v) := by rw [pow_mul]; exact Nat.pow_le_pow_left hP _
  have h5 := he _ h4
  have h6 := hu _ h4
  have h7 := small_cost h hb'
  have h8 : cost (5120*L) b L ≤ M := by
    have ha := h.precision h7
    have hz := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*L)).trans ha
    omega
  have hu' : M ≤ 4*(5120*L)*v := by nlinarith only [h5,h6,h3,hb]
  have hv' := (factor_bit hp ((Nat.ordProj_dvd X p |>.trans hh.dvd
    |> Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).trans (Nat.sub_le _ _))).1
  obtain ⟨q,w,hq,hq2,hpq,hq',hw,heq⟩ : ∃ q w : ℕ, 1 < q ∧ Nat.Coprime 2 q ∧
      Nat.Coprime p q ∧ q ≤ 2^b ∧ w ≤ 1 ∧ q^w = Q := by
    by_cases hq : Q = 1
    · obtain ⟨q,hq',hne,hpq,hq3⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p ≠ q ∧ q ≤ 2^3 := by
        by_cases h : p = 3
        · exact ⟨5,by decide,by decide,by omega,by decide⟩
        exact ⟨3,by decide,by decide,h,by decide⟩
      exact ⟨q,0,hq'.one_lt,prime_odd hq' hne,(Nat.coprime_primes hp hq').mpr hpq,
        hq3.trans (Nat.pow_le_pow_right (by decide) hb),by decide,by simp [hq]⟩
    exact ⟨Q,1,by omega,hh.odd.of_dvd_right (hX ▸ dvd_mul_left Q (p^v)),
      Nat.coprime_ordCompl hp hh.pos.ne',hQ',le_rfl,pow_one _⟩
  apply pair_gap_general (w := w) hp hq hp2 hq2 hpq (by positivity : 0 < 5120*L) (by omega)
    hq' hv (by omega) (hh.up.trans h.up) (hv'.trans h.up) hu'
    (by nlinarith only [h3,h6,Nat.mul_le_mul_left b hw]) h8
  rw [heq,hX]
  exact hh.near _ h7

#print axioms Portion.excess
end PrimeCollision.PairGrid
