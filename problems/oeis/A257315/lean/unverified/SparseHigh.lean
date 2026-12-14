import ProbeAmount
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def allThrough (p Y : ℕ) := (Finset.Icc 2 Y).filter
  fun c => p*c ≤ Y ∧ (p*c-32).Prime

lemma mem_allThrough (hp : p.Prime) :
    c ∈ allThrough p Y ↔ 2 ≤ c ∧ p*c ≤ Y ∧ (p*c-32).Prime := by
  rw [allThrough,Finset.mem_filter,Finset.mem_Icc]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left c hp.pos).trans h.2.1⟩,h.2⟩⟩

lemma HighWitness.through (h : HighWitness l n p Y)
    (hp : X < p) (hY : Y ≤ X^W) : (allThrough p Y).card ≤ (termSet W X).card := by
  classical
  have hex (c : ℕ) (hc : c ∈ allThrough p Y) :
      ∃ i ∈ termSet W X, a i = p*c := by
    obtain ⟨h2,hle,hpr⟩ := (mem_allThrough h.prime).mp hc
    have he : p*c-32+32 = p*c := by have := hpr.two_le; omega
    obtain ⟨i,_,hi⟩ := h.used_value hpr (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
    rw [he] at hi
    refine ⟨i,mem_termSet.mpr ?_,hi⟩
    rw [hi]
    exact ⟨hp.trans_le (Nat.le_mul_of_pos_right _ (by omega)),hle.trans hY⟩
  choose! f hf using hex
  apply Finset.card_le_card_of_injOn f (fun c hc => (hf c hc).1)
  intro c hc d hd he
  apply Nat.eq_of_mul_eq_mul_left h.prime.pos
  rw [← (hf c hc).2,← (hf d hd).2,he]

structure ExcessGap (b k X p Y : ℕ) : Prop where
  prime : p.Prime
  large : X < p
  dvd : p ∣ Y
  hit : (Y-32).Prime
  height : ∃ n ≥ 1, n^k < X ∧ p^(2*n+1) < Y^n
  few : (allThrough p Y).card^k < X
  clear : ClearTo b p Y

lemma HighWitness.excess (h : HighWitness l n p Y) (hs : Sealed b D)
    (hd : D ≤ X) (hp : X < p) (hY : Y ≤ X^W) (hn : 1 ≤ n)
    (hn' : n^k < X) (hc : (termSet W X).card^k < X) : ExcessGap b k X p Y := by
  refine ⟨h.prime,hp,h.dvd,h.shift,⟨n,hn,hn',?_⟩,
    (Nat.pow_le_pow_left (h.through hp hY) k).trans_lt hc,?_⟩
  · have hy := h.shift.two_le
    apply lt_of_lg (pow_pos (by omega) _)
    rw [lg_pow,lg_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    exact h.high
  obtain ⟨i,hi,hdi,hyi⟩ := h.used
  have ha := (a_odd_and_ge_35 hi).2
  have hlt := hd.trans_lt (hp.trans_le (Nat.le_of_dvd (by omega) hdi))
  exact fun z hz hdz hle => hs.2 _ hi hlt p h.prime hdi z hz hdz (hle.trans hyi)


def AllExcess (W : ℕ) : Prop :=
  ∀ k ≥ 1, ∀ b : ℕ, ∃ T, ∀ X ≥ T, ∃ p Y, Y ≤ X^W ∧ ExcessGap b k X p Y

lemma excess_all (hnp : ¬Perm) (hr : Regime l B)
    (h : ∀ W : ℕ, SparseIntervals W) : AllExcess (4*l^2) := by
  intro k hk b
  obtain ⟨D,hs⟩ := seal_exists hnp b
  obtain ⟨U,hU⟩ := depth_few (h (4*l)) k hk
  obtain ⟨V,hV⟩ := term_count_few (h (4*l^2)) k hk
  let T := max (max U V) (max D (max (capped 4) (B^(2*l))))
  refine ⟨T,fun X hX => ?_⟩
  unfold T at hX
  have hA := hs.1
  have hB := hr.2.1
  have hbase : B^(2*l) ≤ X := by omega
  have hx : 1 < X := by omega
  have ht : HighEnough l B (lg X) := by
    refine ⟨lg_pos hx,lg_le (capped_pos (by decide)) (by omega),?_⟩
    have hh := lg_le (pow_pos (by omega : 0 < B) _) hbase
    rwa [lg_pow,Nat.cast_mul,Nat.cast_ofNat] at hh
  obtain ⟨p,hp,Y,hY,hy⟩ := high_by_terms hnp hr hx ht
  exact ⟨p,Y,hY,hy.excess hs (by omega) hp hY
    (by unfold probeDepth; omega) (hU _ (by omega)) (hV _ (by omega))⟩

def PowerDeserts (l : ℕ) : Prop :=
  ∃ k ≥ 1, ∀ T, ∃ X ≥ T, X ≤ (desertCount l X)^k

theorem excess_dichotomy (hnp : ¬Perm) :
    ∃ l ≥ 2, PowerDeserts l ∨ ((∀ W : ℕ, SparseIntervals W) ∧ AllExcess (4*l^2)) := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  refine ⟨l,hr.1,?_⟩
  by_cases hd : Few (desertCount l)
  · have hs := sparse_powers hr hd
    exact Or.inr ⟨hs,excess_all hnp hr hs⟩
  unfold Few at hd
  push Not at hd
  exact Or.inl hd

theorem perm_of_progression_counts
    (h : ∀ l ≥ 2, Few (desertCount l) ∧ ¬AllExcess (4*l^2)) : Perm := by
  by_contra hn
  obtain ⟨l,B,hr⟩ := exists_regime hn
  exact (h l hr.1).2 (excess_all hn hr (sparse_powers hr (h l hr.1).1))

#print axioms excess_dichotomy
#print axioms perm_of_progression_counts
