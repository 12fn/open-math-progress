import PairCalc
open Finset OMA.S_oeis_a268298
namespace A268298


set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_16_4_2 : ∀ u : Fin 27,
    liftValue (3^6) (2+3*u.val) liftW16 16 % 3^6=0 →
      (2+3*u.val)=32 ∨ (2+3*u.val)=56 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_16_7_32 : ∀ u : Fin 27,
    liftValue (3^9) (32+81*u.val) liftW16 16 % 3^9=0 →
      (32+81*u.val)=275 ∨ (32+81*u.val)=704 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_16_7_56 : ∀ u : Fin 27,
    liftValue (3^9) (56+81*u.val) liftW16 16 % 3^9=0 →
      (56+81*u.val)=275 ∨ (56+81*u.val)=704 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_16_9_275 : ∀ u : Fin 9,
    liftValue (3^11) (275+2187*u.val) liftW16 16 % 3^11=0 →
      (275+2187*u.val)=275 ∨ (275+2187*u.val)=13826 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_16_9_704 : ∀ u : Fin 9,
    liftValue (3^11) (704+2187*u.val) liftW16 16 % 3^11=0 →
      (704+2187*u.val)=275 ∨ (704+2187*u.val)=13826 := by decide +kernel

theorem lift_residue_16 {p : ℕ} (hc : p ≡ 2 [MOD 3])
    (h : geoOddExact p liftW16 16 ≡ 0 [ZMOD (3:ℤ)^11]) :
    p%19683=275 ∨ p%19683=13826 := by
  have h1 : p%3=2 := hc
  have ht (d : ℕ) (hd : 0 < d) (hd' : 2+d ≤ 11) :=
    lift_test (j:=2) hc hd hd' (by decide) (by decide) (by decide)
      (fun i hi hu => lift_factor_16 ⟨i,hu⟩ hi) (by decide) h
  have h4 : p%81=32 ∨ p%81=56 := by
    have htest := ht 4 (by decide) (by decide)
    rcases h1 with hh
    · let u : Fin 27 := ⟨p%81/3,by omega⟩
      have hu : p%81=2+3*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_16_4_2 u (by rw [← hu];exact htest)
  have h7 : p%2187=275 ∨ p%2187=704 := by
    have htest := ht 7 (by decide) (by decide)
    rcases h4 with hh|hh
    · let u : Fin 27 := ⟨p%2187/81,by omega⟩
      have hu : p%2187=32+81*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_16_7_32 u (by rw [← hu];exact htest)
    · let u : Fin 27 := ⟨p%2187/81,by omega⟩
      have hu : p%2187=56+81*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_16_7_56 u (by rw [← hu];exact htest)
  have h9 : p%19683=275 ∨ p%19683=13826 := by
    have htest := ht 9 (by decide) (by decide)
    rcases h7 with hh|hh
    · let u : Fin 9 := ⟨p%19683/2187,by omega⟩
      have hu : p%19683=275+2187*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_16_9_275 u (by rw [← hu];exact htest)
    · let u : Fin 9 := ⟨p%19683/2187,by omega⟩
      have hu : p%19683=704+2187*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_16_9_704 u (by rw [← hu];exact htest)
  exact h9
#print axioms lift_residue_16

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_423_3_2 : ∀ u : Fin 9,
    liftValue (3^8) (2+3*u.val) liftW423 423 % 3^8=0 →
      (2+3*u.val)=8 ∨ (2+3*u.val)=20 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_423_5_8 : ∀ u : Fin 9,
    liftValue (3^10) (8+27*u.val) liftW423 423 % 3^10=0 →
      (8+27*u.val)=116 ∨ (8+27*u.val)=155 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_423_5_20 : ∀ u : Fin 9,
    liftValue (3^10) (20+27*u.val) liftW423 423 % 3^10=0 →
      (20+27*u.val)=116 ∨ (20+27*u.val)=155 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_423_6_116 : ∀ u : Fin 3,
    liftValue (3^11) (116+243*u.val) liftW423 423 % 3^11=0 →
      (116+243*u.val)=155 ∨ (116+243*u.val)=359 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_423_6_155 : ∀ u : Fin 3,
    liftValue (3^11) (155+243*u.val) liftW423 423 % 3^11=0 →
      (155+243*u.val)=155 ∨ (155+243*u.val)=359 := by decide +kernel

theorem lift_residue_423 {p : ℕ} (hc : p ≡ 2 [MOD 3])
    (h : geoOddExact p liftW423 423 ≡ 0 [ZMOD (3:ℤ)^11]) :
    p%729=155 ∨ p%729=359 := by
  have h1 : p%3=2 := hc
  have ht (d : ℕ) (hd : 0 < d) (hd' : 5+d ≤ 11) :=
    lift_test (j:=5) hc hd hd' (by decide) (by decide) (by decide)
      (fun i hi hu => lift_factor_423 ⟨i,hu⟩ hi) (by decide) h
  have h3 : p%27=8 ∨ p%27=20 := by
    have htest := ht 3 (by decide) (by decide)
    rcases h1 with hh
    · let u : Fin 9 := ⟨p%27/3,by omega⟩
      have hu : p%27=2+3*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_423_3_2 u (by rw [← hu];exact htest)
  have h5 : p%243=116 ∨ p%243=155 := by
    have htest := ht 5 (by decide) (by decide)
    rcases h3 with hh|hh
    · let u : Fin 9 := ⟨p%243/27,by omega⟩
      have hu : p%243=8+27*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_423_5_8 u (by rw [← hu];exact htest)
    · let u : Fin 9 := ⟨p%243/27,by omega⟩
      have hu : p%243=20+27*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_423_5_20 u (by rw [← hu];exact htest)
  have h6 : p%729=155 ∨ p%729=359 := by
    have htest := ht 6 (by decide) (by decide)
    rcases h5 with hh|hh
    · let u : Fin 3 := ⟨p%729/243,by omega⟩
      have hu : p%729=116+243*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_423_6_116 u (by rw [← hu];exact htest)
    · let u : Fin 3 := ⟨p%729/243,by omega⟩
      have hu : p%729=155+243*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_423_6_155 u (by rw [← hu];exact htest)
  exact h6
#print axioms lift_residue_423
