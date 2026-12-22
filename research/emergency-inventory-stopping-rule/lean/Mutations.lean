import Values
namespace Inventory

-- Break the gain and move all mass at zero off to one unit off.
example : testRows { b1_0 with g := b1_0.g + 1 } = false := by decide +kernel
example : flowTest p1 (((false,1),6228100000000)::w1.tail) = false := by decide +kernel
