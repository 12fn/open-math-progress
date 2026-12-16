import J118
namespace A239428.Local
open OMA.S_oeis_a239428 Finset Frequency Filter
open Triple (order)
open A239428.Basis (defect)
open Sift hiding cost
open Cyclic (Pack)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem shift (hx : x+53 ≤ n) (hh : rest j n ≤ H)
    (h : ∀ i ≤ H, Pack b (x+i)) : defect n ≤ j*Spread.cost+b := by
  have he : defect 53 = 0 := (Basis.defect_zero le_rfl).mpr
    (Batch.through_pow23 le_rfl (by decide))
  apply shorten hx hh
  intro i hi
  have ht := Coarse.accumulate le_rfl (h i hi)
  rwa [he,zero_add,show 53+(x+i) = x+53+i by omega] at ht

theorem runs (hx : x+53 ≤ n) (hh : rest j n ≤ H)
    (h : ∀ i ≤ H, (intervalCount (x+i)).Prime) : defect n ≤ j*Spread.cost+1 :=
  shift hx hh (fun i hi => Cyclic.single_pack (h i hi))

theorem short_all (hn : 0 < N) (hx : 2*N+53 ≤ n) (hh : rest j n ≤ H)
    (hd : j*Spread.cost+1 < defect n) : enters N ⊆ short N H := by
  intro x h
  by_contra! hc
  have hg : x ∈ long N H := mem_sdiff.mpr ⟨h,hc⟩
  obtain ⟨_,hu,hp,_⟩ := enter_info hn h
  exact hd.not_ge (runs (x:=x) (by omega) hh fun i hi => by rwa [stays hn hg i hi])

def coeff (H : ℕ) : ℝ := 1/(2^22*(H:ℝ))

theorem coeff_pos (hp : 0 < H) : 0 < coeff H := by unfold coeff; positivity

end
end A239428.Local
