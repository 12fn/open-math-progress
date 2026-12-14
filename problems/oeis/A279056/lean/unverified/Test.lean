import Mathlib
#check fun x y z : ℕ => IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ)
#eval fun y z : ℕ => (1^3 + 4 * y * z * (y - z) : ℤ) |>.sub 0
#eval (fun x y z : ℕ => (x ^ 3 + 4 * y * z * (y - z) : ℤ)) 0 1 2
