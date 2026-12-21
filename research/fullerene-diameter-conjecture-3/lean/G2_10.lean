import Portions
namespace Fullerene.G2_10

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem second : chunk (goldberg 2 10) g 620 620 = true := by decide +kernel
theorem third : chunk (goldberg 2 10) g 1240 620 = true := by decide +kernel
theorem fourth : chunk (goldberg 2 10) g 1860 620 = true := by decide +kernel

theorem geometry : same (goldberg 2 10) g = true := by
  have lo := join (a := 0) (b := 620) (c := 620) first second
  have hi := join (a := 1240) (b := 620) (c := 620) third fourth
  have all := join (a := 0) (b := 1240) (c := 1240) lo hi
  exact assemble (g := goldberg 2 10) (h := g) (n := 2480)
    (by decide +kernel) (by decide +kernel) all

theorem result : Diameter (goldberg 2 10) 63 := transfer geometry packed

end Fullerene.G2_10
#print axioms Fullerene.G2_10.result
