import Gather
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Desert (e q : ℕ) : Prop :=
  ∀ c ≥ 2, c^e ≤ q → ¬(q*c-32).Prime

structure Adjacent (b e q r : ℕ) : Prop where
  first : q.Prime
  second : r.Prime
  ne : q ≠ r
  contact : ∃ p s : ℕ, p.Prime ∧ s.Prime ∧ p ≠ s ∧ q*r ∣ p+32 ∧ q ∣ s+32 ∧
    (∀ d : ℕ, d.Prime → d ∣ p+32 → max (p+32) (s+32) ≤ d^e) ∧
    ClearTo b r (p+32) ∧ ClearTo b r (s+32) ∧ ClearTo b q (s+32)
  missing : ∀ c : ℕ, c^e ≤ max q r → ClearTo b q (q*c) ∧ ClearTo b r (r*c)

def Configuration (b D e k : ℕ) : Prop :=
  (∃ q > D, ∃ r > D, Adjacent b e q r ∧ Desert e q ∧ Desert e r) ∨
    ∃ r > D, ∃ S : Finset ℕ, k ≤ S.card ∧
      ∀ q ∈ S, D < q ∧ Adjacent b e q r ∧ Desert e q

variable {M b A V e q r k : ℕ}

lemma companion_adjacent (hm : ∀ i ≥ 1, ∀ d : ℕ, d.Prime → d ≤ b → d ∣ a i → a i ≤ M)
    (he : 0 < e) (hma : M ≤ A) (hav : A ≤ V) (h : Companions V (A^e) q r) :
    Adjacent b e q r := by
  have hmq := hma.trans_lt (hav.trans_lt h.qlarge)
  have hmr := hma.trans_lt (hav.trans_lt h.rlarge)
  refine ⟨h.prime,h.prime',h.ne,?_,?_⟩
  · obtain ⟨x,hx,hd,hd',hmx,hux,hrough⟩ := h.hook
    have hx2 := hx.1
    obtain ⟨p,hp,hep⟩ := a_prime_sub_32 (by omega : 1 ≤ x+1)
    obtain ⟨s,hs,hes⟩ := a_prime_sub_32 (by omega : 1 ≤ x+2)
    have hne : p ≠ s := by
      intro heq
      exact a_ne_of_lt (by omega : 1 ≤ x+1) (by omega : x+1 < x+2)
        (hep.trans (heq.symm ▸ hes.symm))
    refine ⟨p,s,hp,hs,hne,?_⟩
    rw [← hep,← hes]
    refine ⟨((Nat.coprime_primes h.prime h.prime').mpr h.ne).mul_dvd_of_dvd_of_dvd
      hd hx.2.2.2,hd',?_,clear_departure hm hx.1 h.prime' hx.2.2.1 hmr,
      clear_departure hm (by omega : 2 ≤ x+1) h.prime' hx.2.2.2 hmr,
      clear_departure hm (by omega : 2 ≤ x+1) h.prime hd hmq⟩
    intro d hp' hdd
    have hdv : V < d := lt_of_not_ge fun hle => hrough ⟨d,hp',hle,hdd⟩
    exact (max_le hmx hux).trans (Nat.pow_le_pow_left (hav.trans hdv.le) _)
  · intro c hc
    have hc' : c ≤ V := by
      by_contra! hgt
      exact (Nat.pow_lt_pow_left (hav.trans_lt hgt) he.ne').not_ge
        (hc.trans (max_le h.small.1 h.small.2))
    obtain ⟨i,hi,hb⟩ := h.start
    obtain ⟨j,hj,hb'⟩ := h.start'
    exact ⟨(clear_departure hm hi.1 h.prime hi.2.2.1 hmq).mono
      ((Nat.mul_le_mul_left _ hc').trans hb.le),
      (clear_departure hm hj.1 h.prime' hj.2.2.1 hmr).mono
      ((Nat.mul_le_mul_left _ hc').trans hb'.le)⟩

lemma desert_of_no_hit (he : 0 < e) (hb : q ≤ A^e) (h : ¬Hit A q) : Desert e q := by
  intro c hc hce hpr
  have hca : c ≤ A :=
    le_of_not_gt fun hlt => (Nat.pow_lt_pow_left hlt he.ne').not_ge (hce.trans hb)
  have hge := hpr.two_le
  exact h ⟨c,hca,hc,q*c-32,hpr,by omega⟩


theorem desert_clusters (hk : 1 ≤ k) :
    ∃ e : ℕ, 0 < e ∧ (¬Perm → ∀ b D : ℕ, Configuration b D e k) := by
  obtain ⟨e,he,h⟩ := frequent_clusters hk
  refine ⟨e,he,?_⟩
  intro hn b D
  obtain ⟨M,hM⟩ := small_factor_bound hn b
  obtain ⟨A,ha,V,hv,hc⟩ := h hn (max M D)
  have hdv : D ≤ V := by omega
  have hadj {q r : ℕ} (hcomp : Companions V (A^e) q r) :=
    companion_adjacent hM he (by omega : M ≤ A) hv hcomp
  rcases hc with ⟨q,r,hc,hq,hr⟩ | ⟨r,S,_,hs,hs'⟩
  · exact Or.inl ⟨q,hdv.trans_lt hc.qlarge,r,hdv.trans_lt hc.rlarge,hadj hc,
      desert_of_no_hit he hc.small.1 hq,desert_of_no_hit he hc.small.2 hr⟩
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (hk.trans hs)
  refine Or.inr ⟨r,hdv.trans_lt (hs' q hq).1.rlarge,S,hs,?_⟩
  intro p hp
  obtain ⟨hc,hno⟩ := hs' p hp
  exact ⟨hdv.trans_lt hc.qlarge,hadj hc,desert_of_no_hit he hc.small.1 hno⟩

theorem perm_of_no_clusters (hk : 1 ≤ k)
    (h : ∀ e : ℕ, 0 < e → ∃ b D, ¬Configuration b D e k) : Perm := by
  obtain ⟨e,he,hc⟩ := desert_clusters hk
  obtain ⟨b,D,hno⟩ := h e he
  exact of_not_not fun hn => hno (hc hn b D)

#print axioms desert_clusters
#print axioms perm_of_no_clusters

