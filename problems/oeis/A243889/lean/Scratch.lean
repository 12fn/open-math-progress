import OMAStatements.S_oeis_a243889
import Mathlib.NumberTheory.LucasLehmer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open OMA.S_oeis_a243889

example : ¬ (2 ^ 2713 - 1).Prime := by
  intro h
  have ht := lucas_lehmer_necessity 2713 (by norm_num) h
  have hf : ¬ LucasLehmerTest 2713 := by norm_num
  exact hf ht

#print axioms lucas_lehmer_necessity
