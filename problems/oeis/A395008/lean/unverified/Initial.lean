
namespace ThreeSquareSpread
open OMA.S_oeis_a395008
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/proofs/oeis-a395008.R1.H1.lean (via LTS Wiki)
theorem mem_F_iff {k b : ℕ} (hkb : k ≤ b) : k ∈ (F b).2 ↔ k ∈ (F k).2 := by
  induction b, hkb using Nat.le_induction with
  | base => rfl
  | succ b hkb ih =>
    rw [F_succ, ← ih]
    constructor
    · intro h
      rcases mem_stp h with h | h
      · exact h
      · omega
    · exact mem_stp_of_mem

theorem chunk1 :
    (List.range' 1 80).foldl stp (0, #[]) =
    (8, #[1, 4, 10, 16, 37, 58, 64]) := by
  decide +kernel

theorem chunk2 :
    (List.range' 81 60).foldl stp (8, #[1, 4, 10, 16, 37, 58, 64]) =
    (9, #[1, 4, 10, 16, 37, 58, 64, 130]) := by
  decide +kernel

theorem chunk3 :
    (List.range' 141 50).foldl stp (9, #[1, 4, 10, 16, 37, 58, 64, 130]) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) := by
  decide +kernel

theorem chunk4 :
    (List.range' 191 40).foldl stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) := by
  decide +kernel

theorem chunk5 :
    (List.range' 231 35).foldl stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk6 :
    (List.range' 266 30).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk7 :
    (List.range' 296 30).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk8 :
    (List.range' 326 25).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk9 :
    (List.range' 351 25).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk10 :
    (List.range' 376 20).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk11 :
    (List.range' 396 20).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk12 :
    (List.range' 416 15).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) := by
  decide +kernel

theorem chunk13 :
    (List.range' 431 15).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (17, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445]) := by
  decide +kernel

theorem range_split : List.range' 1 445 = List.range' 1 80 ++
    (List.range' 81 60 ++
    (List.range' 141 50 ++
    (List.range' 191 40 ++
    (List.range' 231 35 ++
    (List.range' 266 30 ++
    (List.range' 296 30 ++
    (List.range' 326 25 ++
    (List.range' 351 25 ++
    (List.range' 376 20 ++
    (List.range' 396 20 ++
    (List.range' 416 15 ++
    (List.range' 431 15)))))))))))) := by
  decide +kernel

theorem F_445 : F 445 = (17, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445]) := by
  unfold F
  rw [range_split]
  simp only [List.foldl_append]
  rw [chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13]


theorem initial_record_set (k : ℕ) (hk : k ≤ 445) :
    k ∈ recordsThrough k ↔ k ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ) := by
  rw [records_eq, ← mem_F_iff hk, F_445]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.lean (via LTS Wiki)
private theorem count_initial {k : ℕ} (hk : k ≤ 446) :
    Nat.count (fun j => j ∈ recordsThrough j) k =
    Nat.count (fun j => j ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ)) k := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun hj => initial_record_set j (by omega))

private theorem initial_entry {i k : ℕ} (hk : k ≤ 445)
    (hm : k ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ))
    (hc : Nat.count (fun j => j ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ)) k=i) :
    a (i+1)=k := by
  have ht := Nat.nth_count (p := fun j => j ∈ recordsThrough j) ((initial_record_set k hk).mpr hm)
  rw [count_initial (by omega : k ≤ 446),hc] at ht
  simpa only [a,Nat.add_sub_cancel] using ht

theorem initial_terms : (List.range 12).map (fun i => a (i+1)) =
    [1,4,10,16,37,58,64,130,148,232,256,445] := by
  change [a (0+1),a (1+1),a (2+1),a (3+1),a (4+1),a (5+1),
    a (6+1),a (7+1),a (8+1),a (9+1),a (10+1),a (11+1)] = _
  simp only [List.cons.injEq,and_true]
  repeat' apply And.intro
  all_goals apply initial_entry <;> decide +kernel

end ThreeSquareSpread
