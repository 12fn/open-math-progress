import Init
namespace Moran
abbrev Site := Fin 128
abbrev Table := Site → Site → Nat

structure Input where
  nb : Site → List Site
  coeff : Bool → Table

namespace Input
variable (d : Input)
def adj (i j : Site) := d.nb i |>.any fun k => k.val == j.val
def fac (i : Site) := 6 / (d.nb i).length
def wt (b : Bool) (i : Site) := if b then d.fac i else (d.nb i).length
def factor (b : Bool) (i j : Site) := if b then d.fac j else d.fac i
def rateSum (b : Bool) (i : Site) := ((d.nb i).map (d.factor b i)).sum
def income (b : Bool) (i j : Site) :=
  ((d.nb i).map fun k => d.factor b k i * d.coeff b k j).sum
def src (b : Bool) (i j : Site) :=
  if b then (if d.adj j i then d.wt b j * d.factor b j i else 0)
  else ((d.nb i).map fun k => if d.adj k j then d.factor b k i else 0).sum
def scale := 10000000000
def pair (b : Bool) (i j : Site) : Bool :=
  (d.coeff b i j == d.coeff b j i) &&
    ((i.val == j.val) ||
      decide ((d.rateSum b i + d.rateSum b j) * d.coeff b i j <
        scale * d.src b i j + d.income b i j + d.income b j i))

def sites := List.finRange 128
def row (b : Bool) (i : Site) :=
  (d.coeff b i i == 0) && sites.all (d.pair b i)
def check (b : Bool) := sites.all (d.row b)
def validAt (i : Site) :=
  (decide (d.nb i).Nodup) && (d.adj i i == false) &&
  (d.fac i * (d.nb i).length == 6) && sites.all (fun j => d.adj i j == d.adj j i)
def valid := sites.all d.validAt
def mass (b : Bool) := (sites.map fun i => (sites.map (d.coeff b i)).sum).sum
def weight (b : Bool) := (sites.map (d.wt b)).sum
end Input
end Moran
