import Count

namespace UBP

theorem yes (g : List Nat) (a m s t u v : Nat)
    (b : m.testBit 0 = true) (hs : m >>> 1 = s) (ht : s &&& a = t)
    (cu : count g s = u) (cv : count g t = v) : count (a::g) m = u+v := by
  rw [step, b, hs, ht, cu, cv]
  rfl

theorem no (g : List Nat) (a m s u : Nat)
    (b : m.testBit 0 = false) (hs : m >>> 1 = s)
    (cu : count g s = u) : count (a::g) m = u := by
  simp [step, b, hs, cu]

theorem conclude (g : List Nat) (m u : Nat) (h : 2^g.length - 1 = m)
    (c : count g m = u) : (antichains g).card = u :=
  (enumerate g).trans ((congrArg (count g) h).trans c)

end UBP
