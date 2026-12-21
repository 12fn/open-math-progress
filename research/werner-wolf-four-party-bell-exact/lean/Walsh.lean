import Phases

namespace Bell
noncomputable section
-- Unsigned bit index 0 is the least significant bit.
def bit (n i : ℕ) := n / 2^i % 2

def term (n s r : ℕ) : ℤ :=
  if (bit n r + bit s 0 * bit r 0 + bit s 1 * bit r 1 +
      bit s 2 * bit r 2 + bit s 3 * bit r 3) % 2 = 0 then 1 else -1

-- 16 times Werner and Wolf's beta.
def table (n : ℕ) := (List.range 16).map fun s => ((List.range 16).map (term n s)).sum

def evaluate : List ℤ → Four
  | [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p] => fun u v w t =>
    (↑a + ↑b*u + ↑c*v + ↑d*u*v + ↑e*w + ↑f*u*w + ↑g*v*w + ↑h*u*v*w +
     t*(↑i + ↑j*u + ↑k*v + ↑l*u*v + ↑m*w + ↑n*u*w + ↑o*v*w + ↑p*u*v*w))/2
  | _ => fun _ _ _ _ => 0

def poly (n : ℕ) : Four := evaluate (table n)

set_option maxHeartbeats 2000000
theorem w22 : table 22 = [10,-2,-2,2,-2,2,2,6,-6,-2,-2,2,-2,2,2,6] := by decide +kernel
theorem w279 : table 279 = [6,-6,-6,-2,-6,-2,-2,2,-6,-2,-2,2,-2,2,2,6] := by decide +kernel
theorem w319 : table 319 = [2,-2,-6,-2,-6,-2,2,-2,-10,2,-2,2,-2,2,6,2] := by decide +kernel
theorem w360 : table 360 = [8,0,0,0,0,0,0,-8,-4,4,4,4,4,4,4,-4] := by decide +kernel
end
end Bell
