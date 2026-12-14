import Criterion
namespace HeightSwitch.Periods
open Filter Topology
noncomputable section

def locus (x : Circle) (N d k : ℕ) : Set (Circle × Circle) :=
  {p | ∃ n : ℕ, N ≤ n ∧ ((d*n+k) • x,(d*n+k)^2 • x) = p}
def orbit (x : Circle) (N d k : ℕ) := closure (locus x N d k)
def vertical (x : Circle) (N : ℕ) := {y : Circle | (0,y) ∈ orbit x N 1 0}

variable {x u v y z : Circle} {N d k : ℕ}

lemma translate (m : ℕ) (h : (v,z) ∈ orbit x N 1 0) :
    (m • x + v,m^2 • x + z + (2*m) • v) ∈ orbit x N 1 0 := by
  let f : Circle × Circle → Circle × Circle :=
    fun p => (m • x + p.1,m^2 • x + p.2 + (2*m) • p.1)
  have ht : Set.MapsTo f (locus x N 1 0) (locus x N 1 0) := by
    rintro _ ⟨n,hn,rfl⟩
    refine ⟨m+n,by omega,?_⟩
    simp only [f,one_mul,add_zero,add_nsmul,add_sq,mul_smul (2*m)]
    abel_nf
  have he := map_mem_closure (show Continuous f by unfold f; fun_prop) h ht
  exact he

lemma compose (hu : (u,y) ∈ orbit x N d k) (hv : (v,z) ∈ orbit x N 1 0)
    (hd : d • v = 0) :
    (u+v,y+z+(2*k) • v) ∈ orbit x N 1 0 := by
  let f : Circle × Circle → Circle × Circle :=
    fun p => (p.1 + v,p.2 + z + (2*k) • v)
  have ht : Set.MapsTo f (locus x N d k) (orbit x N 1 0) := by
    rintro _ ⟨n,hn,rfl⟩
    have he := translate (d*n+k) hv
    rw [show 2*(d*n+k) = (2*n)*d + 2*k by ring,add_nsmul _ (2*n*d),mul_smul (2*n) d,hd,smul_zero,zero_add] at he
    exact he
  have he := map_mem_closure (show Continuous f by unfold f; fun_prop) hu ht
  unfold orbit at he
  rw [closure_closure] at he
  exact he

lemma vadd (hy : y ∈ vertical x N) (hz : z ∈ vertical x N) : y+z ∈ vertical x N := by
  have ht := compose (u := 0) (v := 0) (d := 1) (k := 0) hy hz (by simp)
  change ((0:Circle),y+z) ∈ orbit x N 1 0
  simpa only [zero_add,smul_zero,add_zero] using ht

lemma vsub (hy : y ∈ vertical x N) (hz : z ∈ vertical x N) : y-z ∈ vertical x N := by
  have hh (i : ℕ) : y+i • z ∈ vertical x N := by
    induction i with
    | zero => simpa using hy
    | succ i ih => rw [add_nsmul,one_smul,← add_assoc]; exact vadd ih hz
  have hc : IsClosed (vertical x N) :=
    isClosed_closure.preimage (show Continuous (fun a : Circle => ((0 : Circle),a)) by fun_prop)
  obtain ⟨f,hf,ht⟩ := circle_return z
  have he := (tendsto_const_nhds (x := y)).add (ht.sub (tendsto_const_nhds (x := z)))
  rw [zero_sub,← sub_eq_add_neg] at he
  apply hc.mem_of_tendsto he
  filter_upwards [hf.eventually (eventually_ge_atTop 1)] with i hi
  have heq : f i • z - z = (f i - 1) • z := by
    rw [sub_eq_iff_eq_add,← succ_nsmul,Nat.sub_add_cancel hi]
  simpa only [heq] using hh (f i - 1)

lemma relax (hd : 0 < d) (h : (u,y) ∈ orbit x N d k) : (u,y) ∈ orbit x N 1 0 := by
  refine closure_mono ?_ h
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨d*n+k, hn.trans ((Nat.le_mul_of_pos_left n hd).trans (by omega)),by simp⟩

lemma lift_orbit {α : ℝ} (hi : Irrational α) (N d k : ℕ) (hd : 0 < d) (r : ℝ) :
    ∃ y, ((r:Circle),y) ∈ orbit (α:Circle) N d k := by
  let T := orbit (α:Circle) N d k
  have hc : IsClosed (Prod.fst '' T) :=
    (IsClosed.isCompact (show IsClosed T from isClosed_closure) |>.image continuous_fst).isClosed
  suffices (r:Circle) ∈ closure (Prod.fst '' T) by
    rw [hc.closure_eq] at this
    obtain ⟨⟨_,y⟩,hy,rfl'⟩ := this
    exact ⟨y,rfl' ▸ hy⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m,hm,z,hz⟩ := irrational_squares (hi.natCast_mul hd.ne') (r-k*α) N (show 0 < min ε (|(1:ℝ)|/2) by positivity)
  let n := d*m^2+k
  have hnn : N ≤ m^2 := hm.trans (Nat.le_self_pow (by decide) m)
  refine ⟨n • (α:Circle),⟨(_,n^2 • (α:Circle)),subset_closure ⟨m^2,hnn,rfl⟩,rfl⟩,?_⟩
  have h0 : ((z:ℝ):Circle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨z,by simp⟩
  rw [dist_comm,dist_eq_norm,← AddCircle.coe_nsmul,← AddCircle.coe_sub]
  have h1 : n • α-r = ((m:ℝ)^2*(d*α)-z-(r-k*α))+z := by
    simp only [n,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    ring
  rw [h1,AddCircle.coe_add,h0,add_zero]
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (lt_min_iff.mp hz).2.le]
  exact (lt_min_iff.mp hz).1

theorem signed_fiber {α : ℝ} (hi : Irrational α) (N d : ℕ) (hd : 0 < d) :
    ((-(2:ℝ)/(d:ℝ):ℝ):Circle) ∈ vertical (α:Circle) N := by
  let r : ℝ := 1/d
  have hr : d • (r:Circle) = 0 := by
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,show (d:ℝ)*r = 1 by unfold r; field_simp]
    exact AddCircle.coe_period 1
  obtain ⟨y,hy⟩ := lift_orbit hi N d 0 hd r
  obtain ⟨z,hz⟩ := lift_orbit hi N d 1 hd (-r)
  rw [AddCircle.coe_neg] at hz
  have he := compose hy (relax hd hz) (by rw [smul_neg,hr,neg_zero])
  have hf := compose hz (relax hd hy) hr
  rw [add_neg_cancel,mul_zero,zero_smul,add_zero] at he
  rw [neg_add_cancel,mul_one,add_comm z y] at hf
  have hg := vsub (x := (α:Circle)) (N := N) (y := y+z) (z := y+z+2 • (r:Circle)) he hf
  rw [show y+z-(y+z+2 • (r:Circle)) = -(2 • (r:Circle)) by abel,
    ← AddCircle.coe_nsmul,← AddCircle.coe_neg,nsmul_eq_mul] at hg
  rw [show -(2:ℝ)/d = -((↑(2:ℕ):ℝ)*r) by unfold r; push_cast; ring]
  exact hg

theorem simultaneous (α : ℝ) (N : ℕ) {ε B : ℝ} (hε : 0 < ε) (hB : 1 ≤ B) :
    ∃ t ≥ N, ∃ a b : ℤ, -ε < (t:ℝ)^2*α-b ∧
      (t:ℝ)^2*α-b ≤ -(B*|(t:ℝ)*α-a|) := by
  by_cases hi : Irrational α
  · obtain ⟨d,hd⟩ := exists_nat_gt (3/ε)
    have hp : (0:ℝ) < d := lt_trans (by positivity) hd
    have hp' : 0 < d := by exact_mod_cast hp
    have he : 3/(d:ℝ) < ε := by
      rw [div_lt_iff₀ hp,mul_comm]
      exact (div_lt_iff₀ hε).mp hd
    have hb : 0 < B := by linarith
    let δ := 1/(d:ℝ)/B
    have hy := signed_fiber hi N d hp'
    change ((0:Circle),((-(2:ℝ)/d : ℝ):Circle)) ∈ closure (locus (α:Circle) N 1 0) at hy
    obtain ⟨_,⟨t,ht,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hy δ (by unfold δ; positivity)
    simp only [Prod.dist_eq,max_lt_iff,one_mul,add_zero] at hu
    obtain ⟨hu,hv⟩ := hu
    rw [dist_zero_left,← AddCircle.coe_nsmul,nsmul_eq_mul,AddCircle.norm_eq] at hu
    rw [dist_comm,dist_eq_norm,← AddCircle.coe_nsmul,← AddCircle.coe_sub,nsmul_eq_mul,
      Nat.cast_pow,AddCircle.norm_eq] at hv
    simp only [inv_one,one_mul,mul_one] at hu hv
    refine ⟨t,ht,round (t*α),round ((t:ℝ)^2*α- -2/d),?_⟩
    have hd' : δ ≤ 1/(d:ℝ) := div_le_self (by positivity) hB
    have hlin := (lt_div_iff₀ hb).mp hu
    rw [abs_lt,neg_div] at hv
    rw [neg_div]
    simp only [div_eq_mul_inv] at hv hlin hd' he ⊢
    constructor <;> linarith only [hv.1,hv.2,hlin,hd',he]
  · obtain ⟨y,hy⟩ := Classical.not_not.mp hi
    let t := y.den*N
    let a : ℤ := y.num*N
    have ha : (t:ℝ)*α = a := by
      have hq : α * (y.den:ℝ) = y.num := by
        rw [← hy, Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast y.den_pos.ne')]
      unfold t a
      push_cast
      linear_combination (N:ℝ)*hq
    refine ⟨t,Nat.le_mul_of_pos_left N y.den_pos,a,t*a,?_⟩
    rw [pow_two,mul_assoc,ha,Int.cast_mul (↑t:ℤ) a,Int.cast_natCast,sub_self,sub_self,abs_zero,
      mul_zero,neg_zero]
    exact ⟨neg_lt_zero.mpr hε,le_rfl⟩

end
end HeightSwitch.Periods
