
lemma nonexceptional {m : ℕ} (hm : 0 < m) (hs : Squarefree m) (h7 : m%8 ≠ 7) :
    Good m := by
  have h4 : ¬4 ∣ m := fun h => (by decide : ¬IsUnit (2:ℕ)) (hs (x:=2) h)
  obtain ⟨a,b,c,he⟩ := ThreeSquares.sum_three_sq_of_good (m:ℤ)
    (by positivity) (by omega) (by omega)
  apply good_of_three hm (a:=a.natAbs) (b:=b.natAbs) (c:=c.natAbs)
  zify
  simpa only [Int.natCast_natAbs, sq_abs] using he.symm

theorem squarefree_reduction :
    (∀ n : ℕ, 0 < n → Good n) ↔
      ∀ m : ℕ, Squarefree m → m%8 = 7 → DivisorCover m := by
  constructor
  · exact fun h m _ h7 => (divisor_criterion h7).mp (h m (by omega))
  intro h n hn
  obtain ⟨m,k,hm,hk,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  rw [← he]
  apply Good.scale _ hk
  by_cases h7 : m%8 = 7
  · exact (divisor_criterion h7).mpr (h m hs h7)
  · exact nonexceptional hm hs h7

end FourSquares13

#print axioms FourSquares13.squarefree_reduction
#print axioms FourSquares13.exact_large_factor_examples
#print axioms FourSquares13.strict_local_gap
#print axioms FourSquares13.prime_obstruction
