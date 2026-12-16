import ManyCases
namespace A270706.Fourier
open Finset
open A270706.Moment (cycles avg)
noncomputable section

def base : Fr := ⟨1,0⟩
def pool (D : ℕ) := insert base (freqs 1 D)
@[simp] lemma zero_phase : phase 1 base = 0 := by simp [base,phase]
lemma outside (D : ℕ) : base ∉ freqs 1 D := by
  intro h
  exact (Nat.lt_irrefl 0) (freq_mem h).2.1.1

def band (D : ℕ) (f : ℕ → ℂ) := ∃ b : Fr → ℂ, ∀ n,
  f n = ∑ w ∈ pool D, b w * wave (phase 1 w * n)

lemma band_sum {α : Type*} {D : ℕ} (S : Finset α) (f : α → ℕ → ℂ)
    (h : ∀ i ∈ S, band D (f i)) :
    band D (fun n => ∑ i ∈ S, f i n) := by
  classical
  unfold band at h
  choose! b hb using h
  refine ⟨fun w => ∑ i ∈ S, b i w,fun n => ?_⟩
  simp only [sum_mul]
  rw [sum_comm (s := pool D)]
  exact sum_congr rfl fun i hi => hb i hi n

lemma mono_wave {D : ℕ} {w : Fr} (hw : w ∈ pool D) (c : ℂ) :
    band D (fun n => c * wave (phase 1 w * n)) := by
  refine ⟨fun v => if w = v then c else 0,fun n => ?_⟩
  simp [ite_mul,hw]

lemma reduce {D d a : ℕ} (hd : d ≤ D) (ha : a < d) :
    ∃ w ∈ pool D, phase 1 w = (a:ℝ)/d := by
  by_cases hz : a = 0
  · exact ⟨base,mem_insert_self ..,by simp [hz]⟩
  have hh : (⟨d,a⟩ : Fr) ∈ raw 1 D :=
    raw_mem.mpr ⟨⟨⟨by omega,hd⟩,Nat.coprime_one_right _⟩,by omega,ha⟩
  obtain ⟨⟨⟨q,b⟩,u⟩,hu,e⟩ := expand_surjective _ hh
  obtain ⟨_,⟨⟨_,hb⟩,_⟩,⟨hu0,_⟩,_⟩ := reduced_mem.mp hu
  have hd' : u*q = d := congrArg Sigma.fst e
  have ha' : u*b = a := congrArg (fun w : Fr => w.2) e
  refine ⟨⟨q,b⟩,mem_insert_of_mem (mem_sigma.mp hu).1,?_⟩
  simp only [phase,one_mul,Nat.mod_eq_of_lt hb,←ha',←hd',Nat.cast_mul]
  exact (mul_div_mul_left _ _ (by positivity : (u:ℝ) ≠ 0)).symm


lemma residue {q D : ℕ} (hq : 0 < q) (hd : q ≤ D) (j : ℕ) (c : ℂ) :
    band D (fun n => if n ≡ j [MOD q] then c else 0) := by
  have he : (fun n => if n ≡ j [MOD q] then c else (0:ℂ)) =
      fun n : ℕ => ∑ i ∈ range q, c / (q:ℂ) * wave (i * (((n:ℤ)-j:ℤ):ℝ) / q) := by
    funext n
    simp_rw [mul_div_assoc (↑_ : ℝ)]
    rw [←mul_sum,wave_sum hq]
    have h : ((q:ℤ) ∣ ((n:ℤ)-j)) ↔ n ≡ j [MOD q] :=
      Int.modEq_iff_dvd.symm.trans (Int.natCast_modEq_iff.trans Nat.ModEq.comm)
    simp only [h]
    split <;> simp [hq.ne']
  rw [he]
  apply band_sum (range q) (fun (i n : ℕ) => c / (q:ℂ) * wave (i * (((n:ℤ)-j:ℤ):ℝ) / q))
  intro i hi
  obtain ⟨w,hw,he⟩ := reduce hd (mem_range.mp hi)
  convert mono_wave hw (c / (q:ℂ) * wave (-((i:ℝ)/q*j))) using 1
  funext n
  push_cast
  rw [he,mul_assoc,←wave_add]
  congr 2
  ring

lemma periodic {q D : ℕ} (hq : 0 < q) (hd : q ≤ D) {f : ℕ → ℝ} (hf : cycles q f) :
    band D (fun n => (f n:ℂ)) := by
  have he : (fun n => (f n:ℂ)) =
      fun n => ∑ j ∈ range q, if n ≡ j [MOD q] then (f j:ℂ) else 0 := by
    funext n
    rw [sum_eq_single_of_mem (n%q) (mem_range.mpr (Nat.mod_lt _ hq))]
    · have h : n ≡ n%q [MOD q] := (Nat.mod_modEq _ _).symm
      rw [if_pos h,hf h]
    intro i hi hne
    rw [if_neg]
    intro he
    exact hne ((Nat.mod_eq_of_lt (mem_range.mp hi)).symm.trans he.symm)
  rw [he]
  exact band_sum _ (fun j n => if n ≡ j [MOD q] then (f j:ℂ) else 0)
    (fun j _ => residue hq hd j _)



lemma frequency_period {D m : ℕ} (hd : ∀ d ∈ Icc 1 D, d ∣ m)
    {w : Fr} (hw : w ∈ pool D) : wave ((m:ℝ) * phase 1 w) = 1 := by
  rcases mem_insert.mp hw with rfl|h
  · simp
  obtain ⟨hq,hle⟩ := (freq_mem h).1.1
  obtain ⟨k,hk⟩ := hd w.1 (mem_Icc.mpr ⟨hq,hle⟩)
  rw [hk,phase,wave_one_iff]
  generalize 1*w.2%w.1 = r
  refine ⟨↑(k * r : ℕ),?_⟩
  push_cast
  field_simp

lemma separated {D : ℕ} {u v : Fr} (hu : u ∈ pool D) (hv : v ∈ pool D) (h : u ≠ v) :
    wave (phase 1 u - phase 1 v) ≠ 1 := by
  have hp {w} (hw : w ∈ pool D) : 0 ≤ phase 1 w ∧ phase 1 w < 1 := by
    rcases mem_insert.mp hw with rfl|hh
    · simp
    exact ⟨(phase_bounds hh).1.le,(phase_bounds hh).2⟩
  intro he
  obtain ⟨z,hz⟩ := (wave_one_iff _).mp he
  have hz1 : (-1:ℤ) < z := by exact_mod_cast (by linarith [hp hu,hp hv] : (-1:ℝ) < z)
  have hz2 : z < 1 := by exact_mod_cast (by linarith [hp hu,hp hv] : (z:ℝ) < 1)
  rw [show z = 0 by omega,Int.cast_zero] at hz
  rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
  · exact h rfl
  · linarith [zero_phase,phase_bounds hv]
  · linarith [zero_phase,phase_bounds hu]
  have h1 := (phase_separated (le_refl (D^2)) hu hv h).1
  rw [hz,abs_zero] at h1
  have : 0 < D := (freq_mem hu).1.1.1.trans_le (freq_mem hu).1.1.2
  exact (not_lt_of_ge h1) (by positivity)


lemma ortho {D m : ℕ} (hd : ∀ d ∈ Icc 1 D, d ∣ m)
    {u v : Fr} (hu : u ∈ pool D) (hv : v ∈ pool D) :
    (∑ n ∈ range m, wave ((phase 1 u-phase 1 v)*n)) =
      if u = v then (m:ℂ) else 0 := by
  split
  · rename_i he
    simp [he]
  rename_i he
  have hh := separated hu hv he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hh)
  simp_rw [mul_comm (phase 1 u - phase 1 v),wave_nat_mul]
  rw [geom_sum_mul,←wave_nat_mul,mul_sub,zero_mul,sub_eq_zero]
  have ha := frequency_period hd hu
  have hb := frequency_period hd hv
  rw [←mul_one (wave (_-_)),←hb,←wave_add,sub_add_cancel,ha,hb]


open scoped ComplexConjugate

lemma gram {D m : ℕ} (hd : ∀ d ∈ Icc 1 D, d ∣ m) (b : Fr → ℂ) {u v : Fr}
    (hu : u ∈ pool D) (hv : v ∈ pool D) :
    (∑ n ∈ range m, (b u*wave (phase 1 u*n)) * conj (b v*wave (phase 1 v*n))) =
      if u = v then ((‖b u‖^2 : ℝ):ℂ)*m else 0 := by
  have h (n : ℕ) : (b u*wave (phase 1 u*n)) * conj (b v*wave (phase 1 v*n)) =
      (b u * conj (b v)) * wave ((phase 1 u-phase 1 v)*n) := by
    rw [map_mul,conj_wave,sub_mul,sub_eq_add_neg,wave_add]
    ring
  simp_rw [h]
  rw [←mul_sum,ortho hd hu hv]
  split
  · rename_i h
    rw [h,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · simp

lemma parseval {D m : ℕ} (hm : 0 < m) (hd : ∀ d ∈ Icc 1 D, d ∣ m)
    (f : ℕ → ℝ) {b : Fr → ℂ} (he : ∀ n : ℕ,
      (f n:ℂ) = ∑ w ∈ pool D, b w * wave (phase 1 w*n)) :
    avg m (fun n => f n ^ 2) = ∑ w ∈ pool D, ‖b w‖^2 := by
  rw [avg,div_eq_iff (by positivity : (m:ℝ) ≠ 0)]
  apply Complex.ofReal_injective
  have ha (n : ℕ) : ((f n ^ 2:ℝ):ℂ) = f n * conj (f n:ℂ) := by simp [sq]
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp_rw [ha,he,map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl (fun v hv => gram hd b hu hv)).trans ?_
  simp [hu]

end
end A270706.Fourier
