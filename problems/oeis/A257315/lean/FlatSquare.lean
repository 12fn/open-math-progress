import PeakFamily
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma FullSource.small_return (h : FullSource l H p) (hr : Regime l B)
    (ha : B^(2*l) ≤ A) (h3 : a 3 ≤ A) (hp : A < p)
    (hW : p ≤ A^W) (hno : ¬AvoidSmall (2*l*W) p p) :
    Owes (lg A) p := by
  unfold AvoidSmall at hno
  push Not at hno
  obtain ⟨v,hv,hvp,hpr,s,hs,hd,hpow⟩ := hno
  have hl := hr.1
  have hB := hr.2.1
  have hba := (Nat.le_self_pow (by omega : 2*l ≠ 0) B).trans ha
  have hw : W ≠ 0 := by
    intro hw
    rw [hw,pow_zero] at hW
    omega
  have hsA := (Nat.pow_le_pow_iff_left hw).mp
    (show (s^(2*l))^W ≤ A^W by rw [← pow_mul]; exact hpow.trans hW)
  have hsp : s < p := lt_of_lt_of_le (by
    simpa using Nat.pow_lt_pow_right hs.one_lt (show 1 < 2*l by omega)) (hsA.trans hp.le)
  have hlt : v < p := lt_of_le_of_ne hvp (fun he =>
    hsp.ne ((Nat.prime_dvd_prime_iff_eq hs h.prime).mp (he ▸ hd)))
  obtain ⟨i,hi,hpd,hhi⟩ := h.reach
  have hge := hpr.two_le
  have he : p*v-32+32 = p*v := by omega
  obtain ⟨k,hk,_,hke⟩ := saturated hi h.prime hpd hpr
    (by rw [he]; exact dvd_mul_right _ _) (by
      rw [he]; exact lt_of_lt_of_le
        (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hlt h.prime.pos) hhi)
  rw [he] at hke
  have hle := hp.trans_le (Nat.le_mul_of_pos_right p (by omega : 0 < v))
  have hk4 : 4 ≤ k := by
    by_contra! hle'
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
    · have : a 1 = 34 := rfl
      omega
    · have : a 2 = 35 := rfl
      omega
    omega
  have hmn : ¬(a k).Prime := by rw [hke]; exact Nat.not_prime_mul h.prime.ne_one (by omega)
  have hnext := hr.at_divisor (by omega : 2 ≤ k) hs.two_le
    (by rw [hke]; exact hd.trans (dvd_mul_left _ _))
  have hh : capped (k+1) ≤ A := by
    apply (capped_bounds (by omega : 3 ≤ k+1)).2.trans
    apply (Nat.pow_le_pow_left hnext _).trans
    rw [← pow_mul,mul_comm l]
    rcases le_total B s with hbs|hbs
    · rwa [max_eq_right hbs]
    rwa [max_eq_left hbs]
  refine ⟨h.prime,k,⟨hk4,?_,lg_le (capped_pos (by omega)) hh⟩,?_,?_⟩
  · rw [capped_eq hmn,hke]; exact lg_lt (by omega) hle
  · rw [hke]; exact dvd_mul_right _ _
  rw [hke,pow_two]
  exact Nat.mul_lt_mul_of_pos_left hlt h.prime.pos


def InSquare (l b n K p : ℕ) : Prop :=
  SquareReach l b p ∧ (paidFaults b n p).card ≤ K ∧ ∃ H, FullSource l H p

lemma full_in_interval (hnp : ¬Perm) (hr : Regime l B) (hn : l ≤ n)
    (hs : Sealed b D) (h3 : a 3 ≤ D) (hBD : B^(2*l) ≤ D)
    (h4 : capped 4 ≤ D) (hX : D ≤ X) (hcap : ∀ J, capCount J ≤ C) :
    ∃ p > X, p ≤ X^(2*l) ∧ InSquare l b n (divisions l n*C + 1) p := by
  have hl := hr.1
  have hb := (Nat.le_self_pow (by omega : 2*l ≠ 0) B).trans hBD
  have hd : 2*l*lg D ≤ 2*l*lg X :=
    mul_le_mul_of_nonneg_left (lg_le (by have := hs.1; omega) hX) (by positivity)
  have ht := sealed_height hr hs hBD h4 hd
  obtain ⟨S,hS,hs'⟩ := cap_up_set hnp ht.start
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hp := (hs' i hi).square_source hr ht
  have htop : lg (X^(2*l)) = 2*l*lg X := by rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨_,hp.large hl le_rfl,?_,(hs' i hi).square_reach hr ht hs hb hd,
    hp.mesh_cap hnp hr ht.positive hn hs hBD hd h3 (fun J _ => hcap J),_,hp⟩
  apply le_of_lg (pow_pos (by have := hs.1; omega) _)
  rw [htop]
  linarith [hp.hi,ht.positive]

lemma adjacent_squares (hl : 2 ≤ l) (_ha : 1 ≤ A) (f : ℕ → Prop)
    (hf : ∀ X ≥ A, ∃ p > X, p ≤ X^(2*l) ∧ f p) (m : ℕ) :
    ∃ S : Finset ℕ, S.card = m ∧ ∀ p ∈ S, A < p ∧ p ≤ A^((2*l)^m) ∧ f p := by
  classical
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨S,hS,hs⟩ := ih
    let X := A^((2*l)^m)
    have hX : A ≤ X := Nat.le_self_pow (by positivity) _
    obtain ⟨p,hp,hpo,hpf⟩ := hf X hX
    have hnot : p ∉ S := fun hm => hp.not_ge (hs p hm).2.1
    rw [pow_succ (2*l),pow_mul]
    refine ⟨insert p S,by rw [Finset.card_insert_of_notMem hnot,hS],fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact ⟨hX.trans_lt hp,hpo,hpf⟩
    obtain ⟨hq,hq',hff⟩ := hs q h
    exact ⟨hq,hq'.trans (Nat.le_self_pow (by omega) _),hff⟩


def FlatPatterns (l C : ℕ) : Prop :=
  ∀ n ≥ l, ∀ b : ℕ, ∃ D, ∀ A ≥ D, ∃ p > A, p ≤ A^((2*l)^(C+1)) ∧
    FullPattern l b n (2*l*((2*l)^(C+1))) (divisions l n*C+1) p

lemma flat_patterns (hnp : ¬Perm) (hr : Regime l B)
    (hcap : ∀ J, capCount J ≤ C) : FlatPatterns l C := by
  intro n hn b
  obtain ⟨D,hs,h3,hBD,h4⟩ := raise_seal hnp hr b
  refine ⟨D,fun A hA => ?_⟩
  have ha := hs.1.trans hA
  obtain ⟨S,hS,hT⟩ := adjacent_squares hr.1 (by omega : 1 ≤ A)
    (InSquare l b n (divisions l n*C+1))
    (fun X hX => full_in_interval hnp hr hn hs h3 hBD h4 (hA.trans hX) hcap) (C+1)
  by_contra! hno
  have ho (p : ℕ) (hp : p ∈ S) : Owes (lg A) p := by
    obtain ⟨hh,hp',hr',hcnt,H,hfull⟩ := hT p hp
    exact hfull.small_return hr (hBD.trans hA) (h3.trans hA) hh hp'
      (fun he => hno p hh hp' ⟨hr',he,hcnt⟩)
  have := (owes_count hnp S ho).trans (hcap (lg A))
  omega

theorem peak_alternatives (hnp : ¬Perm) :
    ∃ l ≥ 2, PackedPeaks l ∨ ∃ C, FlatPatterns l C := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  refine ⟨l,hr.1,?_⟩
  by_cases h : IncreasingPeaks
  · exact Or.inl (h.packed hnp hr)
  unfold IncreasingPeaks at h
  push Not at h
  obtain ⟨C,hC⟩ := h
  exact Or.inr ⟨C,flat_patterns hnp hr hC⟩

#print axioms peak_alternatives
