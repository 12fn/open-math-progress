import PieceCount
namespace RieselBatch

theorem reach_spin {k n B l i} (hc : SpinChain k n B l i) :
    Reach k n (i*B) (scaled k n (atIndex l i)) :=
  ⟨scaled k n (atIndex l 0),hc⟩


end RieselBatch
#print axioms RieselBatch.reach_spin
