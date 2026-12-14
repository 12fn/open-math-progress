namespace OMA.A225552Work

def ranks3 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 3, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 3, 0, 0, 0, 0, 2, 3, 0, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 3, 0, 0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 3, 3, 0, 3, 0, 0, 0, 0, 0, 3, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 2, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 3, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def policies3 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 2, 0, 28, 0, 0, 0, 0, 0, 0, 8, 11, 0, 0, 0, 6, 0, 0, 0, 0, 12, 12, 0, 0, 1, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 8, 14, 0, 0, 0, 8, 0, 0, 33, 0, 0, 0, 0, 0, 8, 0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 2, 0, 0, 0, 0, 0, 0, 0, 0, 9, 15, 0, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0, 0, 0, 0, 0, 17, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 24, 0, 0, 0, 46, 0, 0, 46, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 24, 19, 0, 0, 0, 0, 0, 19, 0, 21, 26, 0, 0, 0, 0, 0, 14, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 52, 0, 0, 0, 0, 0, 24, 0, 0, 53, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 29, 0, 0, 0, 0, 0, 27, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 6, 0, 0, 0, 0, 0, 35, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 45, 0, 0, 0, 0, 0, 74, 0, 0, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 0, 0, 0, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, 0, 0, 46, 0, 0, 0, 0, 0, 51, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0, 56, 0, 0, 0, 0, 0, 28, 0, 0, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 66, 0, 0, 0, 0, 0, 54, 57, 0, 57, 0, 0, 0, 0, 0, 55, 56, 68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 0, 34, 0, 0, 34, 0, 0, 0, 56, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 68, 63, 0, 0, 0, 0, 0, 0, 66, 0, 66, 0, 0, 0, 0, 0, 0, 65, 66, 0, 0, 0, 0, 0, 0, 0, 0, 78, 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65, 62, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 72, 0, 0, 0, 0, 0, 47, 0, 0, 72, 0, 0, 0, 66, 72, 0, 0, 0, 0, 0, 0, 77, 0, 75, 0, 0, 0, 73, 0, 0, 68, 68, 0, 0, 0, 0, 74, 0, 0, 0, 69, 72, 0, 0, 0, 0, 0, 0, 52, 0, 78, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

end OMA.A225552Work

namespace OMA.A225552Work
open OMA.S_oeis_a225552

def codeSquare (n : ℕ) (s : ℤ × ℤ) : ℕ := s.2.toNat*n+s.1.toNat

def codePosition (n : ℕ) (p : Position) : ℕ :=
  (codeSquare n p.1*(n*n)+codeSquare n p.2.1)*(n*n)+codeSquare n p.2.2

def rank3 (p : Position) : ℕ := (ranks3[codePosition 3 p]?).getD 0

def decodeSquare3 (i : ℕ) : ℤ × ℤ := ((i%3 : ℕ),(i/3 : ℕ))

def policy3 (p : Position) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let c := (policies3[codePosition 3 p]?).getD 0
  (decodeSquare3 (c/9),decodeSquare3 (c%9))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_0_0 : ∀ b ∈ squares 3,
    Start 3 (0,0) (0,0) b →
    rankStep 3 rank3 policy3 ((0,0),(0,0),b) ∧
      rank3 ((0,0),(0,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_0_1 : ∀ b ∈ squares 3,
    Start 3 (0,0) (1,0) b →
    rankStep 3 rank3 policy3 ((0,0),(1,0),b) ∧
      rank3 ((0,0),(1,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_0_2 : ∀ b ∈ squares 3,
    Start 3 (0,0) (2,0) b →
    rankStep 3 rank3 policy3 ((0,0),(2,0),b) ∧
      rank3 ((0,0),(2,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_0_3 : ∀ b ∈ squares 3,
    Start 3 (0,0) (0,1) b →
    rankStep 3 rank3 policy3 ((0,0),(0,1),b) ∧
      rank3 ((0,0),(0,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_0_4 : ∀ b ∈ squares 3,
    Start 3 (0,0) (1,1) b →
    rankStep 3 rank3 policy3 ((0,0),(1,1),b) ∧
      rank3 ((0,0),(1,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_0_5 : ∀ b ∈ squares 3,
    Start 3 (0,0) (2,1) b →
    rankStep 3 rank3 policy3 ((0,0),(2,1),b) ∧
      rank3 ((0,0),(2,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_0_6 : ∀ b ∈ squares 3,
    Start 3 (0,0) (0,2) b →
    rankStep 3 rank3 policy3 ((0,0),(0,2),b) ∧
      rank3 ((0,0),(0,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_0_7 : ∀ b ∈ squares 3,
    Start 3 (0,0) (1,2) b →
    rankStep 3 rank3 policy3 ((0,0),(1,2),b) ∧
      rank3 ((0,0),(1,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_0_8 : ∀ b ∈ squares 3,
    Start 3 (0,0) (2,2) b →
    rankStep 3 rank3 policy3 ((0,0),(2,2),b) ∧
      rank3 ((0,0),(2,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_1_0 : ∀ b ∈ squares 3,
    Start 3 (1,0) (0,0) b →
    rankStep 3 rank3 policy3 ((1,0),(0,0),b) ∧
      rank3 ((1,0),(0,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_1_1 : ∀ b ∈ squares 3,
    Start 3 (1,0) (1,0) b →
    rankStep 3 rank3 policy3 ((1,0),(1,0),b) ∧
      rank3 ((1,0),(1,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_1_2 : ∀ b ∈ squares 3,
    Start 3 (1,0) (2,0) b →
    rankStep 3 rank3 policy3 ((1,0),(2,0),b) ∧
      rank3 ((1,0),(2,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_1_3 : ∀ b ∈ squares 3,
    Start 3 (1,0) (0,1) b →
    rankStep 3 rank3 policy3 ((1,0),(0,1),b) ∧
      rank3 ((1,0),(0,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_1_4 : ∀ b ∈ squares 3,
    Start 3 (1,0) (1,1) b →
    rankStep 3 rank3 policy3 ((1,0),(1,1),b) ∧
      rank3 ((1,0),(1,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_1_5 : ∀ b ∈ squares 3,
    Start 3 (1,0) (2,1) b →
    rankStep 3 rank3 policy3 ((1,0),(2,1),b) ∧
      rank3 ((1,0),(2,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_1_6 : ∀ b ∈ squares 3,
    Start 3 (1,0) (0,2) b →
    rankStep 3 rank3 policy3 ((1,0),(0,2),b) ∧
      rank3 ((1,0),(0,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_1_7 : ∀ b ∈ squares 3,
    Start 3 (1,0) (1,2) b →
    rankStep 3 rank3 policy3 ((1,0),(1,2),b) ∧
      rank3 ((1,0),(1,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_1_8 : ∀ b ∈ squares 3,
    Start 3 (1,0) (2,2) b →
    rankStep 3 rank3 policy3 ((1,0),(2,2),b) ∧
      rank3 ((1,0),(2,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_2_0 : ∀ b ∈ squares 3,
    Start 3 (2,0) (0,0) b →
    rankStep 3 rank3 policy3 ((2,0),(0,0),b) ∧
      rank3 ((2,0),(0,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_2_1 : ∀ b ∈ squares 3,
    Start 3 (2,0) (1,0) b →
    rankStep 3 rank3 policy3 ((2,0),(1,0),b) ∧
      rank3 ((2,0),(1,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_2_2 : ∀ b ∈ squares 3,
    Start 3 (2,0) (2,0) b →
    rankStep 3 rank3 policy3 ((2,0),(2,0),b) ∧
      rank3 ((2,0),(2,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_2_3 : ∀ b ∈ squares 3,
    Start 3 (2,0) (0,1) b →
    rankStep 3 rank3 policy3 ((2,0),(0,1),b) ∧
      rank3 ((2,0),(0,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_2_4 : ∀ b ∈ squares 3,
    Start 3 (2,0) (1,1) b →
    rankStep 3 rank3 policy3 ((2,0),(1,1),b) ∧
      rank3 ((2,0),(1,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_2_5 : ∀ b ∈ squares 3,
    Start 3 (2,0) (2,1) b →
    rankStep 3 rank3 policy3 ((2,0),(2,1),b) ∧
      rank3 ((2,0),(2,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_2_6 : ∀ b ∈ squares 3,
    Start 3 (2,0) (0,2) b →
    rankStep 3 rank3 policy3 ((2,0),(0,2),b) ∧
      rank3 ((2,0),(0,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_2_7 : ∀ b ∈ squares 3,
    Start 3 (2,0) (1,2) b →
    rankStep 3 rank3 policy3 ((2,0),(1,2),b) ∧
      rank3 ((2,0),(1,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_2_8 : ∀ b ∈ squares 3,
    Start 3 (2,0) (2,2) b →
    rankStep 3 rank3 policy3 ((2,0),(2,2),b) ∧
      rank3 ((2,0),(2,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_3_0 : ∀ b ∈ squares 3,
    Start 3 (0,1) (0,0) b →
    rankStep 3 rank3 policy3 ((0,1),(0,0),b) ∧
      rank3 ((0,1),(0,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_3_1 : ∀ b ∈ squares 3,
    Start 3 (0,1) (1,0) b →
    rankStep 3 rank3 policy3 ((0,1),(1,0),b) ∧
      rank3 ((0,1),(1,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_3_2 : ∀ b ∈ squares 3,
    Start 3 (0,1) (2,0) b →
    rankStep 3 rank3 policy3 ((0,1),(2,0),b) ∧
      rank3 ((0,1),(2,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_3_3 : ∀ b ∈ squares 3,
    Start 3 (0,1) (0,1) b →
    rankStep 3 rank3 policy3 ((0,1),(0,1),b) ∧
      rank3 ((0,1),(0,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_3_4 : ∀ b ∈ squares 3,
    Start 3 (0,1) (1,1) b →
    rankStep 3 rank3 policy3 ((0,1),(1,1),b) ∧
      rank3 ((0,1),(1,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_3_5 : ∀ b ∈ squares 3,
    Start 3 (0,1) (2,1) b →
    rankStep 3 rank3 policy3 ((0,1),(2,1),b) ∧
      rank3 ((0,1),(2,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_3_6 : ∀ b ∈ squares 3,
    Start 3 (0,1) (0,2) b →
    rankStep 3 rank3 policy3 ((0,1),(0,2),b) ∧
      rank3 ((0,1),(0,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_3_7 : ∀ b ∈ squares 3,
    Start 3 (0,1) (1,2) b →
    rankStep 3 rank3 policy3 ((0,1),(1,2),b) ∧
      rank3 ((0,1),(1,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_3_8 : ∀ b ∈ squares 3,
    Start 3 (0,1) (2,2) b →
    rankStep 3 rank3 policy3 ((0,1),(2,2),b) ∧
      rank3 ((0,1),(2,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_4_0 : ∀ b ∈ squares 3,
    Start 3 (1,1) (0,0) b →
    rankStep 3 rank3 policy3 ((1,1),(0,0),b) ∧
      rank3 ((1,1),(0,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_4_1 : ∀ b ∈ squares 3,
    Start 3 (1,1) (1,0) b →
    rankStep 3 rank3 policy3 ((1,1),(1,0),b) ∧
      rank3 ((1,1),(1,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_4_2 : ∀ b ∈ squares 3,
    Start 3 (1,1) (2,0) b →
    rankStep 3 rank3 policy3 ((1,1),(2,0),b) ∧
      rank3 ((1,1),(2,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_4_3 : ∀ b ∈ squares 3,
    Start 3 (1,1) (0,1) b →
    rankStep 3 rank3 policy3 ((1,1),(0,1),b) ∧
      rank3 ((1,1),(0,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_4_4 : ∀ b ∈ squares 3,
    Start 3 (1,1) (1,1) b →
    rankStep 3 rank3 policy3 ((1,1),(1,1),b) ∧
      rank3 ((1,1),(1,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_4_5 : ∀ b ∈ squares 3,
    Start 3 (1,1) (2,1) b →
    rankStep 3 rank3 policy3 ((1,1),(2,1),b) ∧
      rank3 ((1,1),(2,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_4_6 : ∀ b ∈ squares 3,
    Start 3 (1,1) (0,2) b →
    rankStep 3 rank3 policy3 ((1,1),(0,2),b) ∧
      rank3 ((1,1),(0,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_4_7 : ∀ b ∈ squares 3,
    Start 3 (1,1) (1,2) b →
    rankStep 3 rank3 policy3 ((1,1),(1,2),b) ∧
      rank3 ((1,1),(1,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_4_8 : ∀ b ∈ squares 3,
    Start 3 (1,1) (2,2) b →
    rankStep 3 rank3 policy3 ((1,1),(2,2),b) ∧
      rank3 ((1,1),(2,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_5_0 : ∀ b ∈ squares 3,
    Start 3 (2,1) (0,0) b →
    rankStep 3 rank3 policy3 ((2,1),(0,0),b) ∧
      rank3 ((2,1),(0,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_5_1 : ∀ b ∈ squares 3,
    Start 3 (2,1) (1,0) b →
    rankStep 3 rank3 policy3 ((2,1),(1,0),b) ∧
      rank3 ((2,1),(1,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_5_2 : ∀ b ∈ squares 3,
    Start 3 (2,1) (2,0) b →
    rankStep 3 rank3 policy3 ((2,1),(2,0),b) ∧
      rank3 ((2,1),(2,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_5_3 : ∀ b ∈ squares 3,
    Start 3 (2,1) (0,1) b →
    rankStep 3 rank3 policy3 ((2,1),(0,1),b) ∧
      rank3 ((2,1),(0,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_5_4 : ∀ b ∈ squares 3,
    Start 3 (2,1) (1,1) b →
    rankStep 3 rank3 policy3 ((2,1),(1,1),b) ∧
      rank3 ((2,1),(1,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_5_5 : ∀ b ∈ squares 3,
    Start 3 (2,1) (2,1) b →
    rankStep 3 rank3 policy3 ((2,1),(2,1),b) ∧
      rank3 ((2,1),(2,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_5_6 : ∀ b ∈ squares 3,
    Start 3 (2,1) (0,2) b →
    rankStep 3 rank3 policy3 ((2,1),(0,2),b) ∧
      rank3 ((2,1),(0,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_5_7 : ∀ b ∈ squares 3,
    Start 3 (2,1) (1,2) b →
    rankStep 3 rank3 policy3 ((2,1),(1,2),b) ∧
      rank3 ((2,1),(1,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_5_8 : ∀ b ∈ squares 3,
    Start 3 (2,1) (2,2) b →
    rankStep 3 rank3 policy3 ((2,1),(2,2),b) ∧
      rank3 ((2,1),(2,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_6_0 : ∀ b ∈ squares 3,
    Start 3 (0,2) (0,0) b →
    rankStep 3 rank3 policy3 ((0,2),(0,0),b) ∧
      rank3 ((0,2),(0,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_6_1 : ∀ b ∈ squares 3,
    Start 3 (0,2) (1,0) b →
    rankStep 3 rank3 policy3 ((0,2),(1,0),b) ∧
      rank3 ((0,2),(1,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_6_2 : ∀ b ∈ squares 3,
    Start 3 (0,2) (2,0) b →
    rankStep 3 rank3 policy3 ((0,2),(2,0),b) ∧
      rank3 ((0,2),(2,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_6_3 : ∀ b ∈ squares 3,
    Start 3 (0,2) (0,1) b →
    rankStep 3 rank3 policy3 ((0,2),(0,1),b) ∧
      rank3 ((0,2),(0,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_6_4 : ∀ b ∈ squares 3,
    Start 3 (0,2) (1,1) b →
    rankStep 3 rank3 policy3 ((0,2),(1,1),b) ∧
      rank3 ((0,2),(1,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_6_5 : ∀ b ∈ squares 3,
    Start 3 (0,2) (2,1) b →
    rankStep 3 rank3 policy3 ((0,2),(2,1),b) ∧
      rank3 ((0,2),(2,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_6_6 : ∀ b ∈ squares 3,
    Start 3 (0,2) (0,2) b →
    rankStep 3 rank3 policy3 ((0,2),(0,2),b) ∧
      rank3 ((0,2),(0,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_6_7 : ∀ b ∈ squares 3,
    Start 3 (0,2) (1,2) b →
    rankStep 3 rank3 policy3 ((0,2),(1,2),b) ∧
      rank3 ((0,2),(1,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_6_8 : ∀ b ∈ squares 3,
    Start 3 (0,2) (2,2) b →
    rankStep 3 rank3 policy3 ((0,2),(2,2),b) ∧
      rank3 ((0,2),(2,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_7_0 : ∀ b ∈ squares 3,
    Start 3 (1,2) (0,0) b →
    rankStep 3 rank3 policy3 ((1,2),(0,0),b) ∧
      rank3 ((1,2),(0,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_7_1 : ∀ b ∈ squares 3,
    Start 3 (1,2) (1,0) b →
    rankStep 3 rank3 policy3 ((1,2),(1,0),b) ∧
      rank3 ((1,2),(1,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_7_2 : ∀ b ∈ squares 3,
    Start 3 (1,2) (2,0) b →
    rankStep 3 rank3 policy3 ((1,2),(2,0),b) ∧
      rank3 ((1,2),(2,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_7_3 : ∀ b ∈ squares 3,
    Start 3 (1,2) (0,1) b →
    rankStep 3 rank3 policy3 ((1,2),(0,1),b) ∧
      rank3 ((1,2),(0,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_7_4 : ∀ b ∈ squares 3,
    Start 3 (1,2) (1,1) b →
    rankStep 3 rank3 policy3 ((1,2),(1,1),b) ∧
      rank3 ((1,2),(1,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_7_5 : ∀ b ∈ squares 3,
    Start 3 (1,2) (2,1) b →
    rankStep 3 rank3 policy3 ((1,2),(2,1),b) ∧
      rank3 ((1,2),(2,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_7_6 : ∀ b ∈ squares 3,
    Start 3 (1,2) (0,2) b →
    rankStep 3 rank3 policy3 ((1,2),(0,2),b) ∧
      rank3 ((1,2),(0,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_7_7 : ∀ b ∈ squares 3,
    Start 3 (1,2) (1,2) b →
    rankStep 3 rank3 policy3 ((1,2),(1,2),b) ∧
      rank3 ((1,2),(1,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_7_8 : ∀ b ∈ squares 3,
    Start 3 (1,2) (2,2) b →
    rankStep 3 rank3 policy3 ((1,2),(2,2),b) ∧
      rank3 ((1,2),(2,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_8_0 : ∀ b ∈ squares 3,
    Start 3 (2,2) (0,0) b →
    rankStep 3 rank3 policy3 ((2,2),(0,0),b) ∧
      rank3 ((2,2),(0,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_8_1 : ∀ b ∈ squares 3,
    Start 3 (2,2) (1,0) b →
    rankStep 3 rank3 policy3 ((2,2),(1,0),b) ∧
      rank3 ((2,2),(1,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_8_2 : ∀ b ∈ squares 3,
    Start 3 (2,2) (2,0) b →
    rankStep 3 rank3 policy3 ((2,2),(2,0),b) ∧
      rank3 ((2,2),(2,0),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_8_3 : ∀ b ∈ squares 3,
    Start 3 (2,2) (0,1) b →
    rankStep 3 rank3 policy3 ((2,2),(0,1),b) ∧
      rank3 ((2,2),(0,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_8_4 : ∀ b ∈ squares 3,
    Start 3 (2,2) (1,1) b →
    rankStep 3 rank3 policy3 ((2,2),(1,1),b) ∧
      rank3 ((2,2),(1,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_8_5 : ∀ b ∈ squares 3,
    Start 3 (2,2) (2,1) b →
    rankStep 3 rank3 policy3 ((2,2),(2,1),b) ∧
      rank3 ((2,2),(2,1),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_8_6 : ∀ b ∈ squares 3,
    Start 3 (2,2) (0,2) b →
    rankStep 3 rank3 policy3 ((2,2),(0,2),b) ∧
      rank3 ((2,2),(0,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_8_7 : ∀ b ∈ squares 3,
    Start 3 (2,2) (1,2) b →
    rankStep 3 rank3 policy3 ((2,2),(1,2),b) ∧
      rank3 ((2,2),(1,2),b) ≤ 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma cert3_8_8 : ∀ b ∈ squares 3,
    Start 3 (2,2) (2,2) b →
    rankStep 3 rank3 policy3 ((2,2),(2,2),b) ∧
      rank3 ((2,2),(2,2),b) ≤ 3 := by decide

set_option maxHeartbeats 2000000 in
lemma rank3_certificate : ∀ p ∈ positions 3, Start 3 p.1 p.2.1 p.2.2 →
    rankStep 3 rank3 policy3 p ∧ rank3 p ≤ 3 := by
  rintro ⟨⟨wx,wy⟩,⟨rx,ry⟩,b⟩ hp hs
  have hboard := (mem_positions _ _).mp hp
  have hb := (mem_squares _ _).mpr hboard.2.2
  obtain ⟨hwl,hwu,hvl,hvu⟩ := hboard.1
  obtain ⟨hrl,hru,hsl,hsu⟩ := hboard.2.1
  norm_num at hwu hvu hru hsu
  interval_cases wx <;> interval_cases wy <;> interval_cases rx <;> interval_cases ry
  · exact cert3_0_0 b hb hs
  · exact cert3_0_3 b hb hs
  · exact cert3_0_6 b hb hs
  · exact cert3_0_1 b hb hs
  · exact cert3_0_4 b hb hs
  · exact cert3_0_7 b hb hs
  · exact cert3_0_2 b hb hs
  · exact cert3_0_5 b hb hs
  · exact cert3_0_8 b hb hs
  · exact cert3_3_0 b hb hs
  · exact cert3_3_3 b hb hs
  · exact cert3_3_6 b hb hs
  · exact cert3_3_1 b hb hs
  · exact cert3_3_4 b hb hs
  · exact cert3_3_7 b hb hs
  · exact cert3_3_2 b hb hs
  · exact cert3_3_5 b hb hs
  · exact cert3_3_8 b hb hs
  · exact cert3_6_0 b hb hs
  · exact cert3_6_3 b hb hs
  · exact cert3_6_6 b hb hs
  · exact cert3_6_1 b hb hs
  · exact cert3_6_4 b hb hs
  · exact cert3_6_7 b hb hs
  · exact cert3_6_2 b hb hs
  · exact cert3_6_5 b hb hs
  · exact cert3_6_8 b hb hs
  · exact cert3_1_0 b hb hs
  · exact cert3_1_3 b hb hs
  · exact cert3_1_6 b hb hs
  · exact cert3_1_1 b hb hs
  · exact cert3_1_4 b hb hs
  · exact cert3_1_7 b hb hs
  · exact cert3_1_2 b hb hs
  · exact cert3_1_5 b hb hs
  · exact cert3_1_8 b hb hs
  · exact cert3_4_0 b hb hs
  · exact cert3_4_3 b hb hs
  · exact cert3_4_6 b hb hs
  · exact cert3_4_1 b hb hs
  · exact cert3_4_4 b hb hs
  · exact cert3_4_7 b hb hs
  · exact cert3_4_2 b hb hs
  · exact cert3_4_5 b hb hs
  · exact cert3_4_8 b hb hs
  · exact cert3_7_0 b hb hs
  · exact cert3_7_3 b hb hs
  · exact cert3_7_6 b hb hs
  · exact cert3_7_1 b hb hs
  · exact cert3_7_4 b hb hs
  · exact cert3_7_7 b hb hs
  · exact cert3_7_2 b hb hs
  · exact cert3_7_5 b hb hs
  · exact cert3_7_8 b hb hs
  · exact cert3_2_0 b hb hs
  · exact cert3_2_3 b hb hs
  · exact cert3_2_6 b hb hs
  · exact cert3_2_1 b hb hs
  · exact cert3_2_4 b hb hs
  · exact cert3_2_7 b hb hs
  · exact cert3_2_2 b hb hs
  · exact cert3_2_5 b hb hs
  · exact cert3_2_8 b hb hs
  · exact cert3_5_0 b hb hs
  · exact cert3_5_3 b hb hs
  · exact cert3_5_6 b hb hs
  · exact cert3_5_1 b hb hs
  · exact cert3_5_4 b hb hs
  · exact cert3_5_7 b hb hs
  · exact cert3_5_2 b hb hs
  · exact cert3_5_5 b hb hs
  · exact cert3_5_8 b hb hs
  · exact cert3_8_0 b hb hs
  · exact cert3_8_3 b hb hs
  · exact cert3_8_6 b hb hs
  · exact cert3_8_1 b hb hs
  · exact cert3_8_4 b hb hs
  · exact cert3_8_7 b hb hs
  · exact cert3_8_2 b hb hs
  · exact cert3_8_5 b hb hs
  · exact cert3_8_8 b hb hs


lemma a_three_le : a 3 ≤ 3 :=
  a_le_of_rank_certificate 3 3 rank3 policy3
    (fun p hp hs => (rank3_certificate p hp hs).1)
    (fun p hp hs => (rank3_certificate p hp hs).2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
lemma lower_three_check : winCheck 3 2 ((0,0),(1,0),(0,2)) = false := by decide

lemma lower_three_start : Start 3 (0,0) (1,0) (0,2) := by decide

lemma lower_three_not_win : ¬ Win 3 2 (0,0) (1,0) (0,2) := by
  intro h
  have hc := (winCheck_iff 3 2 ((0,0),(1,0),(0,2))).mpr h
  rw [lower_three_check] at hc
  contradiction


set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
lemma a_three : a 3 = 3 := by
  apply Nat.le_antisymm a_three_le
  have hw := win_of_rank_certificate 3 rank3 policy3
    (fun p hp hs => (rank3_certificate p hp hs).1)
    ((0,0),(1,0),(0,2)) lower_three_start
  have hr : rank3 ((0,0),(1,0),(0,2)) = 3 := by decide
  rw [hr] at hw
  exact least_length_le_a lower_three_start
    (least_of_win_not_prev hw lower_three_not_win)

end OMA.A225552Work
