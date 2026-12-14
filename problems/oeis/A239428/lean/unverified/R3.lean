import R2
namespace A239428.Triple
open A239428.Sift A239428.Residues
open Nat hiding log
open Finset
open Real (log)

theorem support_three {A : Finset ℕ} {p a b c : ℕ}
    (ha : a < p) (hb : b < p) (hc : c < p) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x ∈ A, x%p ≠ a ∧ x%p ≠ b ∧ x%p ≠ c) :
    (support A p).card + 3 ≤ p := by
  have he : a ∉ support A p ∧ b ∉ support A p ∧ c ∉ support A p := by
    simp only [support,mem_image,not_exists,not_and]
    exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2.1,fun x hx => (h x hx).2.2⟩
  have hh : insert a (insert b (insert c (support A p))) ⊆ range p := by
    intro i hi
    simp only [mem_insert,support,mem_image] at hi
    rcases hi with rfl|rfl|rfl|⟨x,_,rfl⟩
    · exact mem_range.mpr ha
    · exact mem_range.mpr hb
    · exact mem_range.mpr hc
    · exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have ht := card_le_card hh
  rw [card_insert_of_notMem (by simp [hab,hac,he.1]),
    card_insert_of_notMem (by simp [hbc,he.2.1]),card_insert_of_notMem he.2.2,card_range] at ht
  exact ht

def moduli (K Y t j : ℕ) := pairPrimes K Y t ∩ pairPrimes K Y (t+j)

theorem moduli_sub (K Y t j : ℕ) : moduli K Y t j ⊆ primes K Y :=
  inter_subset_left.trans (filter_subset ..)

theorem few_removed {K Y t j : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t) :
    (primes K Y \ moduli K Y t j).card ≤
      Nat.log 2 (discriminant t) + Nat.log 2 (discriminant (t+j)) := by
  have h : primes K Y \ moduli K Y t j ⊆
      (discriminant t).primeFactors ∪ (discriminant (t+j)).primeFactors := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    by_cases hv : p ∈ pairPrimes K Y t
    · exact mem_union_right _ (omitted_subset hk (by omega : 2 ≤ t+j)
        (mem_sdiff.mpr ⟨hp,fun h => hn (mem_inter.mpr ⟨hv,h⟩)⟩))
    · exact mem_union_left _ (omitted_subset hk ht (mem_sdiff.mpr ⟨hp,hv⟩))
  exact (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add (primes_card_log (discr_pos ht))
      (primes_card_log (discr_pos (by omega : 2 ≤ t+j)))))

def candidates (Y t j : ℕ) (a b c : Bool) :=
  (Sift.pairs Y t a c).filter (gateAt j b)

theorem roots {K Y t j p : ℕ} (hk : 8 ≤ K) (hj : 0 < j)
    (hK : 2*j+1 ≤ K) (hp : p ∈ moduli K Y t j) (a b c : Bool) :
    (support (candidates Y t j a b c) p).card + 3 ≤ p := by
  obtain ⟨hpp,hl,hu⟩ := prime_info.mp (moduli_sub _ _ _ _ hp)
  obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
  have ht := (mem_filter.mp hp₁).2
  have ht' := (mem_filter.mp hp₂).2
  have h₀ := Nat.mod_lt t hpp.pos
  have h₁ := rootAt_lt (by omega : 2 < p) a
  have h₂ := rootAt_lt (by omega : 2 < p) b
  have h₃ := rootAt_lt (by omega : 2 < p) c
  let v := back p (rootAt p b) j
  let w := back p (t%p) (rootAt p c)
  have hv : v < p := Nat.mod_lt _ hpp.pos
  have hw : w < p := Nat.mod_lt _ hpp.pos
  have hv' : j+v ≡ rootAt p b [MOD p] :=
    (back_add h₂ (by omega : j < p)).trans (Nat.mod_eq_of_lt h₂).symm
  have hw' : rootAt p c + w ≡ t [MOD p] := back_add h₀ h₃
  apply support_three h₁ hv hw
  · intro he
    rw [← he] at hv'
    have h : j + rootAt p a < p := by unfold rootAt;split <;> omega
    have hx := hv'.eq_of_lt_of_lt h h₂
    unfold rootAt at hx
    split_ifs at hx <;> omega
  · intro he
    apply ht a c
    rw [he,add_comm]
    exact hw'.symm
  · intro he
    apply ht' b c
    have h := hw'.symm.add (Nat.ModEq.refl j)
    rw [← he,show rootAt p c + v + j = j + v + rootAt p c by omega] at h
    exact h.trans (hv'.add (Nat.ModEq.refl _))
  intro x hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx,hxl,hyl,ha,hc⟩ := mem_filter.mp hx
  have he := mem_range.mp hx
  refine ⟨rootAt_avoid hpp (by omega) (by omega) ha,?_,?_⟩
  · intro h
    apply rootAt_avoid (b := b) hpp (by omega) (by omega : p < x+j)
      (show gateAt 0 b (x+j) from hb)
    rw [add_comm,Nat.add_mod, Nat.mod_eq_of_lt (by omega : j < p),h]
    exact back_add h₂ (by omega)
  · intro h
    have hh : rootAt p c + x%p ≡ t-x + x%p [MOD p] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_mod (t-x),Nat.sub_add_cancel (by omega),h]
      exact hw'
    have hg := Nat.ModEq.add_right_cancel' _ hh
    exact rootAt_avoid hpp (by omega) (by omega) hc
      ((show (t-x)%p = rootAt p c % p from hg.symm).trans (Nat.mod_eq_of_lt h₃))
end A239428.Triple
