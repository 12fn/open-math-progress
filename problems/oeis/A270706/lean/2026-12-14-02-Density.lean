import Size
namespace A270706
open Finset Filter
open scoped Topology
noncomputable section
open Classical in
def exceptions (N : ℕ) := (Icc 1 N).filter fun m => ¬ DoubleRep m

lemma exception_mem {N m : ℕ} : m ∈ exceptions N ↔ 1 ≤ m ∧ m ≤ N ∧ ¬ DoubleRep m := by
  simp [exceptions,and_assoc]

def origin (F N M k a : ℕ) := F*N+M*N*k+a

lemma grouping {F N M L t : ℕ} (hn : 0 < N) (hm : 0 < M)
    (ht : F*N+M < t) (ht' : t ≤ (F+M*L)*N) :
    ∃ k ∈ range L, ∃ a ∈ range M, ∃ j ∈ Icc 1 N, origin F N M k a + M*j = t := by
  let v := t-F*N-M
  have he : t = F*N+M+v := by unfold v; omega
  have h1 : v < M*(L*N) := by nlinarith
  have h2 : v/M < L*N := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm])
  refine ⟨(v/M)/N,mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr h2),
    v%M,mem_range.mpr (Nat.mod_lt _ hm),v/M%N+1,mem_Icc.mpr
      ⟨Nat.succ_pos _,Nat.mod_lt _ hn⟩,?_⟩
  unfold origin
  have h3 := Nat.div_add_mod v M
  have h4 := congrArg (M*·) (Nat.div_add_mod (v/M) N)
  nlinarith

lemma origin_bounds {F N M L k a : ℕ} (hn : 0 < N) (hk : k ∈ range L) (ha : a ∈ range M) :
    F*N ≤ origin F N M k a ∧ origin F N M k a ≤ (F+M*L)*N := by
  have hi := Nat.mul_le_mul_left (M*N) (mem_range.mp hk)
  have hj := mem_range.mp ha
  unfold origin
  constructor
  · omega
  · nlinarith [Nat.le_mul_of_pos_right M hn]


lemma cover_bound {F N M L : ℕ} {δ : ℝ} (hn : 0 < N) (hm : 0 < M)
    (h : ∀ n : ℕ, F*N ≤ n → n ≤ (F+M*L)*N →
      ∀ E : Finset ℕ, E ⊆ Icc 1 N → (∀ j ∈ E, ¬ DoubleRep (n+M*j)) →
        (E.card:ℝ) ≤ 3*(δ*N)) :
    ((exceptions ((F+M*L)*N)).card:ℝ) ≤ (F*N+M:ℕ) + (L:ℝ)*M*(3*(δ*N)) := by
  classical
  let E := fun n => (Icc 1 N).filter fun j => ¬ DoubleRep (n+M*j)
  let B := fun n => (E n).image fun j => n+M*j
  let C := fun k => (range M).biUnion fun a => B (origin F N M k a)
  have hs : exceptions ((F+M*L)*N) ⊆ Icc 1 (F*N+M) ∪ (range L).biUnion C := by
    intro t ht
    obtain ⟨ht0,ht1,hf⟩ := exception_mem.mp ht
    by_cases h2 : t ≤ F*N+M
    · exact mem_union_left _ (mem_Icc.mpr ⟨ht0,h2⟩)
    obtain ⟨k,hk,a,ha,j,hj,e⟩ := grouping hn hm (by omega : F*N+M < t) ht1
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨a,ha,
      mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,by rwa [e]⟩,e⟩⟩⟩)
  have hc (k) (hk : k ∈ range L) : ((C k).card:ℝ) ≤ (M:ℝ)*(3*(δ*N)) := by
    calc
      _ ≤ ∑ a ∈ range M, ((B (origin F N M k a)).card:ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range M) (t := fun a => B (origin F N M k a)))
      _ ≤ ∑ _a ∈ range M, 3*(δ*N) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hlo,hhi⟩ := origin_bounds (F := F) hn hk ha
        apply le_trans _ (h _ hlo hhi (E _) (filter_subset _ _) (fun j hj => (mem_filter.mp hj).2))
        exact_mod_cast card_image_le
      _ = _ := by simp
  have hc' : (((range L).biUnion C).card:ℝ) ≤ (L:ℝ)*M*(3*(δ*N)) := by
    calc
      _ ≤ ∑ k ∈ range L, ((C k).card:ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range L) (t := C))
      _ ≤ ∑ _k ∈ range L, (M:ℝ)*(3*(δ*N)) := sum_le_sum hc
      _ = _ := by simp [mul_assoc]
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at h1
  exact le_trans (by exact_mod_cast h1) (add_le_add_right hc' _)


lemma scaled_density {δ : ℝ} (hd : 0 < δ) :
    ∃ J t : ℕ, 0 < J ∧ ∀ N ≥ t,
      ((exceptions (J*N)).card:ℝ) ≤ 4*δ*(J*N:ℕ) := by
  obtain ⟨B,hB⟩ := rare_modulus hd
  let M := B.factorial
  let P := 8*M
  have hm : 0 < M := Nat.factorial_pos _
  have hp : 0 < P := by unfold P; positivity
  have hp4 : 4 ∣ P := dvd_mul_of_dvd_left (by decide : 4 ∣ 8) M
  obtain ⟨w,hw,hr⟩ := hB P hp hp4 (fun q hq hb =>
    dvd_mul_of_dvd_right (Nat.dvd_factorial hq hb) _)
  obtain ⟨S,hS⟩ := exists_nat_gt (6/(δ*w))
  have hs : 0 < S := by exact_mod_cast lt_trans (show 0 < 6/(δ*w) by positivity) hS
  have hs' : 6 ≤ δ*w*S := by rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp hS).le
  let F := 2*P*S
  obtain ⟨L,hL⟩ := exists_nat_gt (((F:ℝ)+M)/(δ*M))
  have hl : (F:ℝ)+M ≤ δ*M*L := by
    rw [mul_comm (δ*M)]
    exact ((div_lt_iff₀ (by positivity)).mp hL).le
  obtain ⟨t,ht⟩ := prog_threshold (M := M) (J := F+M*L) hp rfl hs rfl hd hw hs' hr
  refine ⟨F+M*L,t+1,by unfold F; positivity,fun N hn => ?_⟩
  apply (cover_bound (F := F) (by omega : 0 < N) hm (ht N (by omega))).trans
  push_cast
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h0 : 0 ≤ δ*F*N := by positivity
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) M)]


lemma exceptions_mono {N K : ℕ} (h : N ≤ K) :
    (exceptions N).card ≤ (exceptions K).card := by
  apply card_le_card
  intro m hm
  obtain ⟨ha,hb,hc⟩ := exception_mem.mp hm
  exact exception_mem.mpr ⟨ha,hb.trans h,hc⟩

theorem density_zero :
    Tendsto (fun n : ℕ => ((exceptions n).card:ℝ)/n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨J,t,hj,ht⟩ := scaled_density (show 0 < ε/16 by positivity)
  filter_upwards [eventually_ge_atTop (t*J+J)] with n hn
  have hn0 : 0 < n := by omega
  let N := n/J+1
  have hN : t ≤ N := le_trans ((Nat.le_div_iff_mul_le hj).mpr (by omega : t*J ≤ n))
    (Nat.le_succ _)
  have hhi : J*N ≤ 2*n := by
    unfold N
    rw [Nat.mul_add,Nat.mul_one]
    have hi := Nat.mul_div_le n J
    omega
  have hlo : n ≤ J*N := by
    rw [mul_comm]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self _))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  have hi : ((J*N:ℕ):ℝ) ≤ 2*n := by exact_mod_cast hhi
  calc
    _ ≤ ((exceptions (J*N)).card:ℝ) := by exact_mod_cast exceptions_mono hlo
    _ ≤ _ := ht N hN
    _ < ε*n := by nlinarith [mul_le_mul_of_nonneg_left hi he.le, show 0 < ε*n by positivity]

end
end A270706

#print axioms A270706.density_zero
