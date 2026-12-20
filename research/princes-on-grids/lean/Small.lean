import Check

namespace Princes

-- Each triple lists the label first, followed by its row and column.
-- Except where indicated, these are the middle-row pattern with the
-- corner offsets of the repair table.
set_option maxHeartbeats 2000000

-- Explicit exceptional labelling.
private theorem board_3_2 : Solvable 3 2 := by
  apply checked [
    (1,0,1), (2,1,2), (3,0,0)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_5_2 : Solvable 5 2 := by
  apply checked [
    (1,0,1), (2,1,2), (3,0,4), (4,0,0)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_3_3 : Solvable 3 3 := by
  apply checked [
    (1,1,1), (2,2,0), (3,1,0), (4,0,2)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_4_3 : Solvable 4 3 := by
  apply checked [
    (1,0,1), (2,1,2), (3,2,0), (4,0,0), (5,0,3)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_5_3 : Solvable 5 3 := by
  apply checked [
    (1,0,2), (2,1,2), (3,0,3), (4,2,0), (5,2,1), (6,0,4)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_6_3 : Solvable 6 3 := by
  apply checked [
    (1,1,2), (2,0,3), (3,0,1), (4,2,1), (5,0,4), (6,0,0),
    (7,2,5)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_7_3 : Solvable 7 3 := by
  apply checked [
    (1,1,3), (2,1,5), (3,2,4), (4,0,2), (5,1,6), (6,2,5),
    (7,0,0), (8,2,6)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_4_4 : Solvable 4 4 := by
  apply checked [
    (1,1,1), (2,2,0), (3,1,2), (4,1,0), (5,3,0), (6,0,3)]
  decide +kernel

private theorem board_5_4 : Solvable 5 4 := by
  apply checked [
    (1,1,2), (2,2,3), (3,2,0), (4,1,3), (5,2,4), (6,0,0),
    (7,3,0)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_6_4 : Solvable 6 4 := by
  apply checked [
    (1,1,2), (2,2,3), (3,0,3), (4,0,1), (5,2,5), (6,3,1),
    (7,3,5), (8,0,0)]
  decide +kernel

private theorem board_7_4 : Solvable 7 4 := by
  apply checked [
    (1,1,3), (2,2,4), (3,2,1), (4,1,4), (5,2,5), (6,1,0),
    (7,1,5), (8,2,6), (9,3,0)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_5_5 : Solvable 5 5 := by
  apply checked [
    (1,1,1), (2,2,2), (3,1,4), (4,2,1), (5,0,0), (6,2,4),
    (7,0,4), (8,4,0)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_6_5 : Solvable 6 5 := by
  apply checked [
    (1,2,2), (2,1,3), (3,3,2), (4,2,3), (5,1,1), (6,4,1),
    (7,0,5), (9,4,5)]
  decide +kernel

private theorem board_7_5 : Solvable 7 5 := by
  apply checked [
    (1,2,3), (2,3,4), (3,3,1), (4,2,4), (5,3,5), (6,2,0),
    (7,2,5), (8,3,6), (9,4,0)]
  decide +kernel

private theorem board_8_5 : Solvable 8 5 := by
  apply checked [
    (1,2,3), (2,3,4), (3,3,1), (4,2,4), (5,3,5), (6,2,0),
    (7,2,5), (8,3,6), (9,4,0), (11,0,0)]
  decide +kernel

private theorem board_9_5 : Solvable 9 5 := by
  apply checked [
    (1,2,4), (2,3,5), (3,3,2), (4,2,5), (5,3,6), (6,2,1),
    (7,2,6), (8,3,7), (9,3,0), (11,3,8)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_6_6 : Solvable 6 6 := by
  apply checked [
    (1,2,2), (2,1,2), (3,2,3), (4,0,4), (5,0,2), (6,4,0),
    (7,1,4), (8,5,2), (9,0,0), (10,0,5)]
  decide +kernel

private theorem board_7_6 : Solvable 7 6 := by
  apply checked [
    (1,2,3), (2,3,4), (3,3,1), (4,2,4), (5,3,5), (6,2,0),
    (7,2,5), (8,3,6), (10,5,0), (11,0,0)]
  decide +kernel

private theorem board_8_6 : Solvable 8 6 := by
  apply checked [
    (1,2,3), (2,3,4), (3,3,1), (4,2,4), (5,3,5), (6,2,0),
    (7,2,5), (8,3,6), (9,5,1), (10,0,1), (12,0,0)]
  decide +kernel

private theorem board_9_6 : Solvable 9 6 := by
  apply checked [
    (1,2,4), (2,3,5), (3,3,2), (4,2,5), (5,3,6), (6,2,1),
    (7,2,6), (8,3,7), (9,3,0), (10,2,7), (11,3,8), (13,0,0)]
  decide +kernel

private theorem board_7_7 : Solvable 7 7 := by
  apply checked [
    (1,3,3), (2,4,4), (3,4,1), (4,3,4), (5,4,5), (6,3,0),
    (7,3,5), (8,4,6), (10,6,0), (11,6,5), (12,0,0)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_8_7 : Solvable 8 7 := by
  apply checked [
    (1,1,3), (2,4,5), (3,2,4), (4,2,2), (5,3,5), (6,6,6),
    (7,0,3), (8,5,7), (9,3,7), (10,2,0), (11,6,7)]
  decide +kernel

private theorem board_9_7 : Solvable 9 7 := by
  apply checked [
    (1,3,4), (2,4,5), (3,4,2), (4,3,5), (5,4,6), (6,3,1),
    (7,3,6), (8,4,7), (9,4,0), (10,3,7), (11,4,8), (13,6,1),
    (14,0,0)]
  decide +kernel

private theorem board_10_7 : Solvable 10 7 := by
  apply checked [
    (1,3,4), (2,4,5), (3,4,2), (4,3,5), (5,4,6), (6,3,1),
    (7,3,6), (8,4,7), (9,4,0), (10,3,7), (11,4,8), (13,6,1),
    (14,0,0), (15,6,0)]
  decide +kernel

private theorem board_11_7 : Solvable 11 7 := by
  apply checked [
    (1,3,5), (2,4,6), (3,4,3), (4,3,6), (5,4,7), (6,3,2),
    (7,3,7), (8,4,8), (9,4,1), (10,3,8), (11,4,9), (12,3,0),
    (14,4,10), (16,6,0)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_8_8 : Solvable 8 8 := by
  apply checked [
    (1,1,2), (2,3,5), (3,3,3), (4,3,6), (5,3,4), (6,7,6),
    (7,6,1), (8,0,6), (9,0,4), (10,0,1), (11,7,0), (12,1,7),
    (13,7,7)]
  decide +kernel

private theorem board_9_8 : Solvable 9 8 := by
  apply checked [
    (1,3,4), (2,4,5), (3,4,2), (4,3,5), (5,4,6), (6,3,1),
    (7,3,6), (8,4,7), (9,4,0), (10,3,7), (11,4,8), (14,0,0),
    (15,7,0)]
  decide +kernel

private theorem board_10_8 : Solvable 10 8 := by
  apply checked [
    (1,3,4), (2,4,5), (3,4,2), (4,3,5), (5,4,6), (6,3,1),
    (7,3,6), (8,4,7), (9,4,0), (10,3,7), (11,4,8), (13,0,1),
    (14,7,1), (16,7,0)]
  decide +kernel

private theorem board_11_8 : Solvable 11 8 := by
  apply checked [
    (1,3,5), (2,4,6), (3,4,3), (4,3,6), (5,4,7), (6,3,2),
    (7,3,7), (8,4,8), (9,4,1), (10,3,8), (11,4,9), (12,3,0),
    (13,3,9), (14,4,10), (17,7,0)]
  decide +kernel

private theorem board_9_9 : Solvable 9 9 := by
  apply checked [
    (1,4,4), (2,5,5), (3,5,2), (4,4,5), (5,5,6), (6,4,1),
    (7,4,6), (8,5,7), (9,5,0), (10,4,7), (11,5,8), (13,8,2),
    (14,0,1), (15,8,1), (16,8,8)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_10_9 : Solvable 10 9 := by
  apply checked [
    (1,3,4), (2,6,5), (3,2,3), (4,4,4), (5,3,6), (6,5,4),
    (7,1,2), (8,6,9), (9,7,1), (10,7,3), (11,0,0), (12,8,9),
    (13,6,0), (14,1,1), (15,8,8), (16,0,8), (17,8,0)]
  decide +kernel

private theorem board_11_9 : Solvable 11 9 := by
  apply checked [
    (1,4,5), (2,5,6), (3,5,3), (4,4,6), (5,5,7), (6,4,2),
    (7,4,7), (8,5,8), (9,5,1), (10,4,8), (11,5,9), (12,4,0),
    (13,4,9), (14,5,10), (17,8,0)]
  decide +kernel

private theorem board_12_9 : Solvable 12 9 := by
  apply checked [
    (1,4,5), (2,5,6), (3,5,3), (4,4,6), (5,5,7), (6,4,2),
    (7,4,7), (8,5,8), (9,5,1), (10,4,8), (11,5,9), (12,4,0),
    (13,4,9), (14,5,10), (17,8,0), (19,0,0)]
  decide +kernel

private theorem board_13_9 : Solvable 13 9 := by
  apply checked [
    (1,4,6), (2,5,7), (3,5,4), (4,4,7), (5,5,8), (6,4,3),
    (7,4,8), (8,5,9), (9,5,2), (10,4,9), (11,5,10), (12,4,1),
    (13,4,10), (14,5,11), (15,5,0), (17,5,12)]
  decide +kernel

-- Explicit exceptional labelling.
private theorem board_10_10 : Solvable 10 10 := by
  apply checked [
    (1,2,4), (2,3,3), (3,7,5), (4,9,5), (5,7,4), (6,3,5),
    (7,6,4), (8,4,0), (9,1,9), (10,2,9), (11,8,0), (12,0,7),
    (13,8,1), (14,0,8), (15,9,1), (16,0,9), (17,9,8), (18,9,0)]
  decide +kernel

private theorem board_11_10 : Solvable 11 10 := by
  apply checked [
    (1,4,5), (2,5,6), (3,5,3), (4,4,6), (5,5,7), (6,4,2),
    (7,4,7), (8,5,8), (9,5,1), (10,4,8), (11,5,9), (12,4,0),
    (13,4,9), (14,5,10), (18,9,0), (19,0,0)]
  decide +kernel

private theorem board_12_10 : Solvable 12 10 := by
  apply checked [
    (1,4,5), (2,5,6), (3,5,3), (4,4,6), (5,5,7), (6,4,2),
    (7,4,7), (8,5,8), (9,5,1), (10,4,8), (11,5,9), (12,4,0),
    (13,4,9), (14,5,10), (17,9,1), (18,0,1), (20,0,0)]
  decide +kernel

private theorem board_13_10 : Solvable 13 10 := by
  apply checked [
    (1,4,6), (2,5,7), (3,5,4), (4,4,7), (5,5,8), (6,4,3),
    (7,4,8), (8,5,9), (9,5,2), (10,4,9), (11,5,10), (12,4,1),
    (13,4,10), (14,5,11), (15,5,0), (16,4,11), (17,5,12), (21,0,0)]
  decide +kernel

private theorem board_11_11 : Solvable 11 11 := by
  apply checked [
    (1,5,5), (2,6,6), (3,6,3), (4,5,6), (5,6,7), (6,5,2),
    (7,5,7), (8,6,8), (9,6,1), (10,5,8), (11,6,9), (12,5,0),
    (13,5,9), (14,6,10), (18,10,0), (19,10,9), (20,0,0)]
  decide +kernel

private theorem board_12_11 : Solvable 12 11 := by
  apply checked [
    (1,5,5), (2,6,6), (3,6,3), (4,5,6), (5,6,7), (6,5,2),
    (7,5,7), (8,6,8), (9,6,1), (10,5,8), (11,6,9), (12,5,0),
    (13,5,9), (14,6,10), (16,10,2), (17,6,11), (19,0,1), (20,10,1),
    (21,0,0)]
  decide +kernel

private theorem board_13_11 : Solvable 13 11 := by
  apply checked [
    (1,5,6), (2,6,7), (3,6,4), (4,5,7), (5,6,8), (6,5,3),
    (7,5,8), (8,6,9), (9,6,2), (10,5,9), (11,6,10), (12,5,1),
    (13,5,10), (14,6,11), (15,6,0), (16,5,11), (17,6,12), (21,10,1),
    (22,0,0)]
  decide +kernel

private theorem board_14_11 : Solvable 14 11 := by
  apply checked [
    (1,5,6), (2,6,7), (3,6,4), (4,5,7), (5,6,8), (6,5,3),
    (7,5,8), (8,6,9), (9,6,2), (10,5,9), (11,6,10), (12,5,1),
    (13,5,10), (14,6,11), (15,6,0), (16,5,11), (17,6,12), (21,10,1),
    (22,0,0), (23,10,0)]
  decide +kernel

private theorem board_15_11 : Solvable 15 11 := by
  apply checked [
    (1,5,7), (2,6,8), (3,6,5), (4,5,8), (5,6,9), (6,5,4),
    (7,5,9), (8,6,10), (9,6,3), (10,5,10), (11,6,11), (12,5,2),
    (13,5,11), (14,6,12), (15,6,1), (16,5,12), (17,6,13), (18,5,0),
    (20,6,14), (24,10,0)]
  decide +kernel

private theorem board_12_12 : Solvable 12 12 := by
  apply checked [
    (1,5,5), (2,6,6), (3,6,3), (4,5,6), (5,6,7), (6,5,2),
    (7,5,7), (8,6,8), (9,6,1), (10,5,8), (11,6,9), (12,5,0),
    (13,5,9), (14,6,10), (16,5,10), (17,6,11), (18,11,1), (19,0,1),
    (21,0,0), (22,11,0)]
  decide +kernel

private theorem board_13_12 : Solvable 13 12 := by
  apply checked [
    (1,5,6), (2,6,7), (3,6,4), (4,5,7), (5,6,8), (6,5,3),
    (7,5,8), (8,6,9), (9,6,2), (10,5,9), (11,6,10), (12,5,1),
    (13,5,10), (14,6,11), (15,6,0), (16,5,11), (17,6,12), (22,0,0),
    (23,11,0)]
  decide +kernel

private theorem board_14_12 : Solvable 14 12 := by
  apply checked [
    (1,5,6), (2,6,7), (3,6,4), (4,5,7), (5,6,8), (6,5,3),
    (7,5,8), (8,6,9), (9,6,2), (10,5,9), (11,6,10), (12,5,1),
    (13,5,10), (14,6,11), (15,6,0), (16,5,11), (17,6,12), (21,0,1),
    (22,11,1), (24,11,0)]
  decide +kernel

private theorem board_15_12 : Solvable 15 12 := by
  apply checked [
    (1,5,7), (2,6,8), (3,6,5), (4,5,8), (5,6,9), (6,5,4),
    (7,5,9), (8,6,10), (9,6,3), (10,5,10), (11,6,11), (12,5,2),
    (13,5,11), (14,6,12), (15,6,1), (16,5,12), (17,6,13), (18,5,0),
    (19,5,13), (20,6,14), (25,11,0)]
  decide +kernel

private theorem board_13_13 : Solvable 13 13 := by
  apply checked [
    (1,6,6), (2,7,7), (3,7,4), (4,6,7), (5,7,8), (6,6,3),
    (7,6,8), (8,7,9), (9,7,2), (10,6,9), (11,7,10), (12,6,1),
    (13,6,10), (14,7,11), (15,7,0), (16,6,11), (17,7,12), (21,12,2),
    (22,0,1), (23,12,1), (24,12,12)]
  decide +kernel

private theorem board_14_13 : Solvable 14 13 := by
  apply checked [
    (1,6,6), (2,7,7), (3,7,4), (4,6,7), (5,7,8), (6,6,3),
    (7,6,8), (8,7,9), (9,7,2), (10,6,9), (11,7,10), (12,6,1),
    (13,6,10), (14,7,11), (15,7,0), (16,6,11), (17,7,12), (20,7,13),
    (22,12,1), (23,0,0), (24,12,0)]
  decide +kernel

private theorem board_15_13 : Solvable 15 13 := by
  apply checked [
    (1,6,7), (2,7,8), (3,7,5), (4,6,8), (5,7,9), (6,6,4),
    (7,6,9), (8,7,10), (9,7,3), (10,6,10), (11,7,11), (12,6,2),
    (13,6,11), (14,7,12), (15,7,1), (16,6,12), (17,7,13), (18,6,0),
    (19,6,13), (20,7,14), (25,12,0)]
  decide +kernel

private theorem board_16_13 : Solvable 16 13 := by
  apply checked [
    (1,6,7), (2,7,8), (3,7,5), (4,6,8), (5,7,9), (6,6,4),
    (7,6,9), (8,7,10), (9,7,3), (10,6,10), (11,7,11), (12,6,2),
    (13,6,11), (14,7,12), (15,7,1), (16,6,12), (17,7,13), (18,6,0),
    (19,6,13), (20,7,14), (25,12,0), (27,0,0)]
  decide +kernel

private theorem board_17_13 : Solvable 17 13 := by
  apply checked [
    (1,6,8), (2,7,9), (3,7,6), (4,6,9), (5,7,10), (6,6,5),
    (7,6,10), (8,7,11), (9,7,4), (10,6,11), (11,7,12), (12,6,3),
    (13,6,12), (14,7,13), (15,7,2), (16,6,13), (17,7,14), (18,6,1),
    (19,6,14), (20,7,15), (21,7,0), (23,7,16)]
  decide +kernel

private theorem board_14_14 : Solvable 14 14 := by
  apply checked [
    (1,6,6), (2,7,7), (3,7,4), (4,6,7), (5,7,8), (6,6,3),
    (7,6,8), (8,7,9), (9,7,2), (10,6,9), (11,7,10), (12,6,1),
    (13,6,10), (14,7,11), (15,7,0), (16,6,11), (17,7,12), (19,6,12),
    (20,7,13), (22,0,1), (23,13,1), (25,13,0), (26,0,0)]
  decide +kernel

private theorem board_15_14 : Solvable 15 14 := by
  apply checked [
    (1,6,7), (2,7,8), (3,7,5), (4,6,8), (5,7,9), (6,6,4),
    (7,6,9), (8,7,10), (9,7,3), (10,6,10), (11,7,11), (12,6,2),
    (13,6,11), (14,7,12), (15,7,1), (16,6,12), (17,7,13), (18,6,0),
    (19,6,13), (20,7,14), (26,13,0), (27,0,0)]
  decide +kernel

private theorem board_16_14 : Solvable 16 14 := by
  apply checked [
    (1,6,7), (2,7,8), (3,7,5), (4,6,8), (5,7,9), (6,6,4),
    (7,6,9), (8,7,10), (9,7,3), (10,6,10), (11,7,11), (12,6,2),
    (13,6,11), (14,7,12), (15,7,1), (16,6,12), (17,7,13), (18,6,0),
    (19,6,13), (20,7,14), (25,13,1), (26,0,1), (28,0,0)]
  decide +kernel

private theorem board_17_14 : Solvable 17 14 := by
  apply checked [
    (1,6,8), (2,7,9), (3,7,6), (4,6,9), (5,7,10), (6,6,5),
    (7,6,10), (8,7,11), (9,7,4), (10,6,11), (11,7,12), (12,6,3),
    (13,6,12), (14,7,13), (15,7,2), (16,6,13), (17,7,14), (18,6,1),
    (19,6,14), (20,7,15), (21,7,0), (22,6,15), (23,7,16), (29,0,0)]
  decide +kernel

/-- All narrow boards with at most fourteen rows, excluding the two obstructions. -/
theorem small {N n : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (hk : (n + 1) / 2 ≤ 7)
    (hd : N ≤ 2 * ((n + 1) / 2) + 3) (h₂ : ¬ (N = 2 ∧ n = 2)) (h₄ : ¬ (N = 4 ∧ n = 2)) :
    Solvable N n := by
  have rows : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
  rcases rows with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cols : N = 3 ∨ N = 5 := by omega
    rcases cols with rfl | rfl
    · exact board_3_2
    · exact board_5_2
  · have cols : N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 := by omega
    rcases cols with rfl | rfl | rfl | rfl | rfl
    · exact board_3_3
    · exact board_4_3
    · exact board_5_3
    · exact board_6_3
    · exact board_7_3
  · have cols : N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 := by omega
    rcases cols with rfl | rfl | rfl | rfl
    · exact board_4_4
    · exact board_5_4
    · exact board_6_4
    · exact board_7_4
  · have cols : N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 := by omega
    rcases cols with rfl | rfl | rfl | rfl | rfl
    · exact board_5_5
    · exact board_6_5
    · exact board_7_5
    · exact board_8_5
    · exact board_9_5
  · have cols : N = 6 ∨ N = 7 ∨ N = 8 ∨ N = 9 := by omega
    rcases cols with rfl | rfl | rfl | rfl
    · exact board_6_6
    · exact board_7_6
    · exact board_8_6
    · exact board_9_6
  · have cols : N = 7 ∨ N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 := by omega
    rcases cols with rfl | rfl | rfl | rfl | rfl
    · exact board_7_7
    · exact board_8_7
    · exact board_9_7
    · exact board_10_7
    · exact board_11_7
  · have cols : N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 := by omega
    rcases cols with rfl | rfl | rfl | rfl
    · exact board_8_8
    · exact board_9_8
    · exact board_10_8
    · exact board_11_8
  · have cols : N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 := by omega
    rcases cols with rfl | rfl | rfl | rfl | rfl
    · exact board_9_9
    · exact board_10_9
    · exact board_11_9
    · exact board_12_9
    · exact board_13_9
  · have cols : N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 := by omega
    rcases cols with rfl | rfl | rfl | rfl
    · exact board_10_10
    · exact board_11_10
    · exact board_12_10
    · exact board_13_10
  · have cols : N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 := by omega
    rcases cols with rfl | rfl | rfl | rfl | rfl
    · exact board_11_11
    · exact board_12_11
    · exact board_13_11
    · exact board_14_11
    · exact board_15_11
  · have cols : N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 := by omega
    rcases cols with rfl | rfl | rfl | rfl
    · exact board_12_12
    · exact board_13_12
    · exact board_14_12
    · exact board_15_12
  · have cols : N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 := by omega
    rcases cols with rfl | rfl | rfl | rfl | rfl
    · exact board_13_13
    · exact board_14_13
    · exact board_15_13
    · exact board_16_13
    · exact board_17_13
  · have cols : N = 14 ∨ N = 15 ∨ N = 16 ∨ N = 17 := by omega
    rcases cols with rfl | rfl | rfl | rfl
    · exact board_14_14
    · exact board_15_14
    · exact board_16_14
    · exact board_17_14

end Princes
