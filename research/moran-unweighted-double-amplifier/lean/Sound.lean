import Complete
noncomputable section
namespace Moran.Input
open Finset

def graph (d : Input) : Net Site := ⟨d.adj,d.fac,6⟩
variable {d : Input}
lemma sites_all (p : Site → Bool) : sites.all p = true ↔ ∀ i, p i = true := by
  simp [sites,List.all_eq_true,List.mem_finRange]

lemma adj_iff (i j : Site) : d.adj i j = true ↔ j ∈ d.nb i := by
  simp [adj, List.any_eq_true,Fin.val_inj]
lemma properties (hv : d.valid = true) (i : Site) : (d.nb i).Nodup ∧
    d.adj i i = false ∧ d.fac i * (d.nb i).length = 6 ∧
    ∀ j, d.adj i j = d.adj j i := by
  have e := (sites_all _).mp hv i
  simp only [validAt,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,sites_all] at e
  exact ⟨e.1.1.1,e.1.1.2,e.1.2,e.2⟩

lemma sum_nb (hv : d.valid = true) (i : Site) (f : Site → ℕ) :
    ((d.nb i).map f).sum = ∑ j, d.graph.edge i j * f j := by
  rw [← List.sum_toFinset _ (properties hv i).1]
  have t : (d.nb i).toFinset = univ.filter (fun j => d.adj i j = true) := by
    ext j; simp [adj_iff]
  rw [t,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  change (if d.adj i j then f j else 0) = (if d.adj i j then 1 else 0) * f j
  split <;> simp

lemma degree (hv : d.valid = true) (i : Site) : d.graph.deg i = (d.nb i).length := by
  have e := sum_nb hv i (fun _ => 1)
  rw [← List.sum_toFinset _ (properties hv i).1] at e
  simp [List.toFinset_card_of_nodup (properties hv i).1] at e
  exact e.symm
lemma valid_graph (hv : d.valid = true) : d.graph.Valid := by
  refine ⟨fun i => (properties hv i).2.2.2,fun i => (properties hv i).2.1,
    by change 0 < (6 : ℕ); decide,fun i => ?_⟩
  rw [degree hv]
  exact (properties hv i).2.2.1

variable (b : Bool)
def mat (d : Input) (b : Bool) (i j : Site) : ℝ := d.coeff b i j
lemma wt_eq (hv : d.valid = true) (i : Site) : d.wt b i = d.graph.wt b i := by
  rw [Net.wt,degree hv]; rfl
lemma out_eq (hv : d.valid = true) (i : Site) :
    (d.rateSum b i : ℝ) = out (d.graph.q b) i := by
  rw [rateSum,sum_nb hv,Nat.cast_sum]
  rfl
lemma income_eq (hv : d.valid = true) (i j : Site) :
    (d.income b i j : ℝ) = inc (d.graph.q b) (d.mat b) i j := by
  rw [income,sum_nb hv,Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : d.graph.edge i k = d.graph.edge k i := by
    rw [Net.edge,Net.edge,(valid_graph hv).sym]
  rw [e,← mul_assoc,Nat.cast_mul]
  rfl
lemma src_eq (hv : d.valid = true) (i j : Site) :
    d.src b i j = d.graph.A b i j := by
  cases b
  · simp only [src,Net.A,Bool.false_eq_true,if_false,sum_nb hv]
    refine sum_congr rfl fun k _ => ?_
    have e : d.graph.edge i k = d.graph.edge k i := by
      rw [Net.edge,Net.edge,(valid_graph hv).sym]
    rw [e,Net.Q,mul_assoc]
    congr 1
    simp only [factor,Net.edge,graph]
    split <;> simp_all
  · simp only [src,Net.A,if_true,wt_eq _ hv,Net.Q]
    simp only [factor,Net.edge,graph]
    split <;> simp_all

lemma certified (hv : d.valid = true) (hc : d.check b = true) :
    d.graph.Cert b scale (d.mat b) 1 := by
  have row_ok (i : Site) := (sites_all _).mp hc i
  simp only [row,Bool.and_eq_true,beq_iff_eq,sites_all,pair,Bool.or_eq_true,
    decide_eq_true_eq,Fin.val_inj] at row_ok
  refine ⟨valid_graph hv, by norm_num [scale],fun i => ?_,fun i j => ?_,fun i j ne => ?_⟩
  · simp [mat,(row_ok i).1]
  · unfold mat; rw [((row_ok i).2 j).1]
  · have ineq := (((row_ok i).2 j).2.resolve_left ne)
    have rr := (Nat.cast_lt (α := ℝ)).mpr ineq
    push_cast at rr
    rw [out_eq b hv,out_eq b hv,src_eq b hv,income_eq b hv,income_eq b hv] at rr
    rw [one_mul,E,sub_pos]
    exact rr

lemma sum_sites (f : Site → ℕ) : (sites.map f).sum = ∑ i, f i := by
  rw [sites,← List.sum_toFinset f (List.nodup_finRange _),List.toFinset_finRange]
lemma totals (d : Input) : (∑ i, ∑ j, d.mat b i j) = (d.mass b : ℝ) := by
  simp only [mass,sum_sites,Nat.cast_sum,mat]
lemma wt_total (hv : d.valid = true) :
    (∑ i, d.graph.w b scale i) = (scale : ℝ) * (d.weight b : ℝ) := by
  simp only [weight,sum_sites,wt_eq b hv,Nat.cast_sum,Net.w,mul_sum]
end Moran.Input
