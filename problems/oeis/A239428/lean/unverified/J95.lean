import J94
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

theorem tidy {K Y N : ℕ} {U V : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hy' : Y ≤ N) (hs : 1 ≤ U.card) (hd : 2*U.card ≤ K)
    (hc : ∀ D ⊆ primes K Y, D ⊆ divisors U → 1/2 ≤ ∏ p ∈ D, Triple.unitFactor p)
    (hx : (Y^U.card)^40 ≤ 8*N) (hv : V ⊆ Ioc N (3*N))
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (base 8 * log Y)^U.card ≤
      32*N * (8*(1+10*log K))^U.card := by
  let P := primes K Y \ divisors U
  have hp : P ⊆ primes K Y := sdiff_subset
  have hc' : 1/2 ≤ ∏ p ∈ primes K Y \ P, Triple.unitFactor p := by
    have hs' : primes K Y \ P ⊆ divisors U := by
      intro i hi
      obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
      by_contra hn
      exact h' (mem_sdiff.mpr ⟨hi,hn⟩)
    exact hc _ sdiff_subset hs'
  have hl : V ⊆ range (8*N) := by
    intro t ht
    have := mem_Ioc.mp (hv ht)
    exact mem_range.mpr (by omega)
  have hh := general_bound hk hy hs hd hp hc' hx hl
    (fun p h' => classes hk hy' (hp h') (mem_sdiff.mp h').2 h)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc (4:ℝ) 8,show (4:ℝ)*8=32 by norm_num] at hh
  exact hh

def blocked (Y : ℕ) :=
  Collision.bad (Collision.cutoff (rank (order Y))) (Translates.scale (order Y)) Y (rank (order Y))

def tax (Y D M : ℕ) := 128*(order Y)^2*(M+rank (order Y)*D)

def factor (Y : ℕ) := 2^40*order Y*rank (order Y)*rank (rank (order Y))

theorem gather (hy : 0 < Y)
    (he : Y ≤ 8*(order Y)^2*(enters Y).card)
    (hc : Chosen A Y d) (hd : 0 < D) (hsp : sparse A (blocked Y) D) (ha : tax Y D M < A.card) :
    ∃ U ⊆ A, U.card = rank (order Y) ∧ Collision.clean (blocked Y) U ∧ ∃ V ⊆ Asymmetric.hits Y d M,
      (∀ t ∈ V, U ⊆ witnesses A Y t) ∧
      (enters Y).card^(rank (order Y)+1) ≤
        4*(8*(Asymmetric.hits Y d M).card)^rank (order Y)*V.card := by
  have hb : 0 < (enters Y).card := Nat.pos_of_mul_pos_left (hy.trans_le he)
  have hs := retained hy hc M
  have ht : (Asymmetric.hits Y d M).card ≤ 2*Y :=
    (card_le_card (show Asymmetric.hits Y d M ⊆ Ioc Y (3*Y) from filter_subset ..)).trans
      (by rw [Nat.card_Ioc];omega)
  have hm : A.card*(enters Y).card ≤ 2*∑ t ∈ Asymmetric.hits Y d M, (witnesses A Y t).card := by
    unfold tax at ha
    linarith only [hs,Nat.mul_le_mul_right (enters Y).card ha.le,Nat.mul_le_mul_right M he,
      Nat.zero_le (Y*M),Nat.zero_le ((order Y)^2*rank (order Y)*D*(enters Y).card)]
  have hh : 8*(Asymmetric.hits Y d M).card*(rank (order Y)*D) ≤ A.card*(enters Y).card := by
    unfold tax at ha
    linarith only [Nat.mul_le_mul_right (enters Y).card ha.le,
      Nat.mul_le_mul_right (rank (order Y)*D) ht,Nat.mul_le_mul_right (rank (order Y)*D) he,
      Nat.zero_le ((order Y)^2*M*(enters Y).card)]
  have hp : 0 < A.card := by omega
  obtain ⟨L,hl,hc',hr⟩ := prune_rect (E:=A) (fun _ _ => filter_subset ..) hm hh hp hb
  have hh' : rank (order Y)*D ≤ A.card := by
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨h,_,h'⟩ := hr t ht
    have := card_le_card h
    omega
  have hzero : 0 ∉ blocked Y := by simp [blocked,Collision.bad]
  obtain ⟨U,hu,h₀,h₁,V,hv,h₂,h₃⟩ := proceed hr hh' hp hzero hd hsp _ le_rfl
  refine ⟨U,hu,h₀,h₁,V,hv.trans hl,h₂,?_⟩
  rw [pow_succ]
  linarith only [h₃,Nat.mul_le_mul_left ((enters Y).card^rank (order Y)) hc']


end
end A239428.Thin
