import DRows
open Filter Topology
namespace HeightSwitch.Repeat
noncomputable section

def pt (x : Circle) (n : ℕ) : Circle × Circle := (n • x, n^2 • x)

lemma joint_return (x : Circle) (N : ℕ) :
    (0 : Circle × Circle) ∈ closure {y | ∃ m : ℕ, N ≤ m ∧ pt x m = y} := by
  let S := {y | ∃ m : ℕ, N ≤ m ∧ pt x m = y}
  obtain ⟨f,hf,ht⟩ := circle_return x
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq (fun n => f n ^ 2 • x)
  have hf' := hf.comp hφ.tendsto_atTop
  have hy' : ((0,y) : Circle × Circle) ∈ closure S := by
    apply isClosed_closure.mem_of_tendsto ((ht.comp hφ.tendsto_atTop).prodMk_nhds hy)
    filter_upwards [hf'.eventually (eventually_ge_atTop N)] with i hi
    exact subset_closure ⟨f (φ i), hi, rfl⟩
  have hadd : Set.MapsTo (fun a => a + (0,y)) S (closure S) := by
    rintro _ ⟨m,hm,rfl⟩
    have hlim := (ht.comp hφ.tendsto_atTop).const_smul (2*m)
    have hsum := ((tendsto_const_nhds (x := m^2 • x)).add hlim).add hy
    rw [smul_zero, add_zero] at hsum
    have hfst := (tendsto_const_nhds (x := m • x)).add (ht.comp hφ.tendsto_atTop)
    apply isClosed_closure.mem_of_tendsto (hfst.prodMk_nhds hsum)
    refine Eventually.of_forall fun i => subset_closure ⟨m+f (φ i), by omega, ?_⟩
    dsimp [Function.comp,pt]
    rw [add_sq, add_smul,add_smul,add_smul,mul_smul (2*m)]
  have hadd' (a : Circle × Circle) (ha : a ∈ closure S) : a+(0,y) ∈ closure S := by
    simpa only [closure_closure, Pi.add_apply, id_eq] using map_mem_closure
      (continuous_id.add (continuous_const (y := ((0,y):Circle × Circle)))) ha hadd
  have hn (k : ℕ) : ((0,(k+1) • y) : Circle × Circle) ∈ closure S := by
    induction k with
    | zero => simpa using hy'
    | succ k ih => simpa [add_smul] using hadd' _ ih
  obtain ⟨g,hg,hg'⟩ := circle_return y
  apply isClosed_closure.mem_of_tendsto ((tendsto_const_nhds (x := (0:Circle))).prodMk_nhds hg')
  filter_upwards [hg.eventually (eventually_ge_atTop 1)] with i hi
  simpa only [Nat.sub_add_cancel hi] using hn (g i-1)

lemma joint_tiny (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z w : ℤ, |(m:ℝ)*α-z| < δ ∧ |(m:ℝ)^2*α-w| < δ := by
  obtain ⟨_,⟨m,hm,rfl⟩,h⟩ := Metric.mem_closure_iff.mp
    (joint_return (α : Circle) N) δ hd
  rw [Prod.dist_eq,max_lt_iff] at h
  simp only [pt,Prod.fst_zero,Prod.snd_zero,dist_zero_left, ← AddCircle.coe_nsmul,
    nsmul_eq_mul, AddCircle.norm_eq, Nat.cast_pow,inv_one, one_mul, mul_one] at h
  exact ⟨m,hm,_,_,h⟩

end
end HeightSwitch.Repeat
