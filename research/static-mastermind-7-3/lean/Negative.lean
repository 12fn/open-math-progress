import Upper
namespace MM

-- Words at zero-based offsets 3 and 4845 in the original tree, isolated
-- as one-child batches. The second equality in each test is a mutation.
example : batch [79,80] 78 1 0x6c = true ∧
    batch [79,80] 78 1 1 = false := by decide +kernel
example : batch [77,79,80] 68 1 0x24e18 = true ∧
    batch [77,79,80] 68 1 0x24e48 = false := by decide +kernel

-- With the fifth row replaced by a copy of the first, two different
-- legal inputs are mapped to the same transcript.
theorem repeated_fails : ¬Solves (five.take 4 ++ five.take 1) := by
  intro h
  have eq := h.2 [0,0,0,0,0,0,2] [0,0,0,0,1,0,0] rfl rfl (by decide +kernel)
  exact (by decide +kernel : ([0,0,0,0,0,0,2] : Word) ≠ [0,0,0,0,1,0,0]) eq
end MM
