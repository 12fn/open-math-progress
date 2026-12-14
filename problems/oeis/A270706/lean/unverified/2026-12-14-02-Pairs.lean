import Sieve

namespace A270706

open OMA.S_oeis_a270706 Finset

lemma split_mul {r s : ℕ} (hr : Split r) (hs : Split s) : Split (r*s) := by
  unfold Split at *
  rw [Nat.mul_mod]
  rcases hr with h1|h1 <;> rcases hs with h2|h2 <;> rw [h1,h2] <;> decide

lemma split_of_primes {m : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → Split p) : Split m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = 1
    · exact Or.inl (by rw [he])
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    have sp := h p hp hd
    obtain ⟨k,hk⟩ := hd
    have hk0 : 0 < k := by by_contra! hle; rw [show k = 0 by omega, mul_zero] at hk; omega
    have hlt : k < m := by rw [hk]; exact lt_mul_of_one_lt_left hk0 hp.one_lt
    rw [hk]
    exact split_mul sp (ih k hlt hk0 (fun q hq hd =>
      h q hq (hd.trans ⟨p,hk.trans (mul_comm ..)⟩)))

def Inert (p : ℕ) : Prop := p.Prime ∧ (p%8 = 5 ∨ p%8 = 7)

lemma inert_of_dvd {p m : ℕ} (hm : m%8 = 1) (hp : p.Prime) (hd : p ∣ m)
    (hs : ¬Split p) : Inert p := by
  have ho : p%2 ≠ 0 := by
    intro e
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero e).trans hd)
    omega
  unfold Split at hs
  exact ⟨hp,by omega⟩


lemma inert_pair {m : ℕ} (hm : m%8 = 1) (hn : ¬ ∃ u : ℕ, m = u^2)
    (hf : ¬PositiveNorm m) :
    ∃ p q, Inert p ∧ Inert q ∧ p ≠ q ∧ p*q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm1 : 1 < m := by
      have : m ≠ 1 := fun h => hn ⟨1,h⟩
      omega
    have ht : ¬ Pass m := fun ht => hf (sifted_norm hm1 (Or.inl hm) ht)
    unfold Pass at ht
    push Not at ht
    obtain ⟨p,hp,hd,_,hs⟩ := ht
    have ip := inert_of_dvd hm hp hd hs
    obtain ⟨k,hk⟩ := hd
    by_cases hpk : p ∣ k
    · obtain ⟨r,hr⟩ := hpk
      have em : m = p^2*r := by rw [hk,hr]; ring
      have hr0 : 0 < r := by
        by_contra! he
        rw [show r = 0 by omega, mul_zero] at em
        omega
      have hlt : r < m := by
        rw [em]; exact lt_mul_of_one_lt_left hr0 (one_lt_pow₀ hp.one_lt (by decide))
      have ns : ¬ ∃ u : ℕ, r = u^2 := by
        rintro ⟨u,hu⟩
        exact hn ⟨p*u,by rw [em,hu,mul_pow]⟩
      have nf : ¬ PositiveNorm r := fun h => hf (em.symm ▸ scale_norm hp.pos h)
      obtain ⟨a,b,ha,hb,ne,hd⟩ := ih r hlt (core_mod hm em) ns nf
      exact ⟨a,b,ha,hb,ne,hd.trans ⟨p^2,em.trans (mul_comm ..)⟩⟩
    · have hk0 : 0 < k := by
        by_contra! he
        rw [show k = 0 by omega,mul_zero] at hk
        omega
      have ht : ¬ ∀ q : ℕ, q.Prime → q ∣ k → Split q := by
        intro h
        apply hs
        exact split_cancel (r := k) (by rw [mul_comm,←hk]; exact Or.inl hm)
          (split_of_primes hk0 h)
      push Not at ht
      obtain ⟨q,hq,hd,hsq⟩ := ht
      exact ⟨p,q,ip,inert_of_dvd hm hq (hd.trans ⟨p,hk.trans (mul_comm ..)⟩) hsq,
        fun h => hpk (h.symm ▸ hd),by rw [hk]; exact mul_dvd_mul_left p hd⟩

lemma choose_progression (n : ℕ) : ∃ a : ℕ, ∀ i : ℕ, i ≡ a [MOD 5] →
    let z := (shift n (i+1) : ZMod 5)
    z ≠ 0 ∧ ∀ u : ZMod 5, z ≠ u^2 := by
  have tab : ∀ v : ZMod 5, ∃ a : ZMod 5,
      let z := 8*v+1-4*(a+1)^3*(a+1+1)
      z ≠ 0 ∧ ∀ u : ZMod 5, z ≠ u^2 := by decide
  obtain ⟨a,ha⟩ := tab n
  refine ⟨a.val,fun i hi => ?_⟩
  have e := (ZMod.natCast_eq_natCast_iff i a.val 5).mpr hi
  rw [ZMod.natCast_zmod_val] at e
  dsimp only [shift]
  push_cast
  rw [e]
  exact ha


lemma positive_window {n X i : ℕ} (hX : X^4 < n) (hi : i < X) :
    1 < shift n (i+1) := by
  have h : ((i:ℤ)+1)^4 < n := by
    exact_mod_cast (Nat.pow_le_pow_left hi 4).trans_lt hX
  have h' : ((i:ℤ)+1)^3 * i ≥ 0 := by positivity
  unfold shift
  nlinarith

def DoubleRep (n : ℕ) : Prop := ∃ t v, Represents n t ∧ Represents n v ∧ t ≠ v

def PairAt (n B i : ℕ) : Prop :=
  ∃ p q, Inert p ∧ Inert q ∧ B < p ∧ B < q ∧ p ≠ q ∧
    ((p:ℤ)*q) ∣ shift n (i+1)

def small (B : ℕ) : Finset ℕ :=
  (range (B+1)).filter fun p => p.Prime ∧ (p%8=5 ∨ p%8=7) ∧ 5 < p

lemma small_spec {p B : ℕ} : p ∈ small B ↔ p ≤ B ∧ Inert p ∧ 5 < p := by
  simp [small,Inert,and_assoc]

lemma outside {B n i : ℕ} (ha : Avoids n (small B) i)
    (hz : (shift n (i+1) : ZMod 5) ≠ 0)
    {p : ℕ} (hi : Inert p) (hd : (p:ℤ) ∣ shift n (i+1)) : B < p := by
  have hp : 5 ≤ p := by obtain ⟨_,h⟩ := hi; omega
  have ne : p ≠ 5 := by
    intro h
    subst p
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
  exact lt_of_not_ge (fun h => ha p (small_spec.mpr ⟨h,hi,by omega⟩) hd)

lemma pair_or_rep {n B i : ℕ} (hm : 1 < shift n (i+1)) (ha : Avoids n (small B) i)
    (hz : (shift n (i+1) : ZMod 5) ≠ 0)
    (hns : ∀ u : ZMod 5, (shift n (i+1) : ZMod 5) ≠ u^2) :
    PairAt n B i ∨ ∃ t, Represents n t ∧ t.1 = i+1 := by
  let m := (shift n (i+1)).toNat
  have em : shift n (i+1) = m := by dsimp [m]; omega
  by_cases hf : PositiveNorm m
  · exact Or.inr (from_norm (by omega) em hf)
  have hn : ¬ ∃ u : ℕ, m = u^2 := by
    rintro ⟨u,hu⟩
    apply hns u
    rw [em,hu]; push_cast; rfl
  have h8 := shift_mod n (i+1)
  obtain ⟨p,q,hp,hq,ne,hd⟩ := inert_pair (m := m) (by omega) hn hf
  have hd' : ((p:ℤ)*q) ∣ shift n (i+1) := by rw [em]; exact_mod_cast hd
  exact Or.inl ⟨p,q,hp,hq,outside ha hz hp (dvd_of_mul_right_dvd hd'),
    outside ha hz hq (dvd_of_mul_left_dvd hd'),ne,hd'⟩


open scoped Classical in
noncomputable def pairIndices (n B X : ℕ) := (range X).filter (PairAt n B)

lemma small_admissible (B : ℕ) : admissible (small B) := by
  intro p hp
  obtain ⟨_,h,hp⟩ := small_spec.mp hp
  exact ⟨h.1,hp.le⟩

theorem failure_lower_bound {n X : ℕ} (B : ℕ) (hX : X^4 < n) (hf : ¬DoubleRep n) :
    (X : ℝ)/5 * density n (small B) - 5^(small B).card - 1 ≤
      (pairIndices n B X).card := by
  classical
  obtain ⟨a,ha⟩ := choose_progression n
  have hcop : ∀ p ∈ small B, Nat.Coprime 5 p := by
    intro p hp
    obtain ⟨_,h,h5⟩ := small_spec.mp hp
    exact (Nat.coprime_primes (by decide) h.1).mpr h5.ne
  have he := sieve_estimate n X _ (small_admissible B) 5 a (by decide) hcop
  let S := survivors n X (small B) 5 a
  let T := S.filter (fun i => ¬PairAt n B i)
  have good (i : ℕ) (hi : i ∈ T) : ∃ t, Represents n t ∧ t.1 = i+1 := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hi
    obtain ⟨h1,h2,h3⟩ := mem_survivors.mp hs
    obtain ⟨hz,hu⟩ := ha i h2
    exact (pair_or_rep (positive_window hX h1) h3 hz hu).resolve_left hn
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu,eu⟩ := good i hi
    obtain ⟨v,hv,ev⟩ := good j hj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  have hc : S.card ≤ (pairIndices n B X).card + 1 := by
    rw [← card_filter_add_card_filter_not (s := S) (PairAt n B)]
    refine Nat.add_le_add (card_le_card ?_) ht
    intro i hi
    obtain ⟨hs,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (mem_survivors.mp hs).1,hp⟩
  have hc' : (S.card : ℝ) ≤ (pairIndices n B X).card + (1:ℝ) := by exact_mod_cast hc
  norm_num only [Nat.cast_ofNat] at he
  dsimp [S] at hc'
  linarith [(abs_le.mp he).1]

end A270706
