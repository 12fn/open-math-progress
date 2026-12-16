import Average
import Energy
namespace A270706
open Finset
noncomputable section

def ram (q : ℕ) (m : ℤ) : ℝ :=
  (if q=1 then 1 else 0) + ∑ i ∈ nums q, (wave (i*((m:ℝ)/q))).re

lemma to_raw (d : ℕ) {w : Fr} (hw : w ∈ d.divisors.sigma nums) :
    (⟨w,d/w.1⟩ : MF) ∈ multipleFreqs 1 d := by
  obtain ⟨q,a⟩ := w
  obtain ⟨h,h1⟩ := mem_sigma.mp hw
  have hq := Nat.pos_of_mem_divisors h
  have h0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2
  have hl := Nat.le_of_dvd h0 (Nat.mem_divisors.mp h).1
  exact reduced_mem.mpr ⟨⟨⟨hq,hl⟩,Nat.coprime_one_right _⟩,mem_num.mp h1,
    ⟨Nat.div_pos hl hq,le_rfl⟩,Nat.coprime_one_right _⟩

lemma clear_den (d : ℕ) {w : Fr} (hw : w ∈ d.divisors.sigma nums) :
    d/w.1*w.1 = d := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp hw).1).1

lemma ram_div {d : ℕ} (hd : 0 < d) (m : ℤ) :
    ∑ q ∈ d.divisors, ram q m = if (d:ℤ) ∣ m then (d:ℝ) else 0 := by
  have hw := congrArg Complex.re (wave_sum hd m)
  rw [show range d = insert 0 (Ico 1 d) by ext; simp; omega,sum_insert (by simp)] at hw
  simp only [Nat.cast_zero,zero_mul,wave_zero,Complex.add_re,Complex.one_re,Complex.re_sum,
    apply_ite Complex.re,Complex.natCast_re,Complex.zero_re] at hw
  unfold ram
  rw [sum_add_distrib,sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩),
    sum_sigma',←hw]
  congr 1
  apply sum_bij (fun w _ => d/w.1*w.2)
  · intro w h
    have he := (raw_mem.mp (expand_mem (to_raw d h))).2
    change 0 < d/w.1*w.2 ∧ d/w.1*w.2 < d/w.1*w.1 at he
    rw [clear_den d h] at he
    exact mem_Ico.mpr he
  · intro w h v g e
    have he : expandFrac ⟨w,d/w.1⟩ = expandFrac ⟨v,d/v.1⟩ := by
      simp only [expandFrac,clear_den d h,clear_den d g,e]
    exact congrArg Sigma.fst (expand_injective (to_raw d h) (to_raw d g) he)
  · intro i hi
    have h : (⟨d,i⟩ : Fr) ∈ raw 1 d :=
      raw_mem.mpr ⟨⟨⟨hd,le_rfl⟩,Nat.coprime_one_right _⟩,mem_Ico.mp hi⟩
    obtain ⟨⟨⟨q,a⟩,u⟩,hz,e⟩ := expand_surjective _ h
    have h1 : u*q = d := congrArg Sigma.fst e
    have h2 : u*a = i := congrArg (fun w : Fr => w.2) e
    have hq := (reduced_mem.mp hz).1.1.1
    refine ⟨⟨q,a⟩,mem_sigma.mpr ⟨Nat.mem_divisors.mpr
      ⟨⟨u,by rw [mul_comm,h1]⟩,hd.ne'⟩,mem_num.mpr (reduced_mem.mp hz).2.1⟩,?_⟩
    dsimp
    rw [←h1,Nat.mul_div_cancel _ hq,h2]
  · intro w h
    let u := d/w.1
    have hu : 0 < (u:ℝ) := by exact_mod_cast (mem_den.mp (mem_sigma.mp (to_raw d h)).2).1.1
    have he : (u:ℝ)*w.1 = d := by exact_mod_cast clear_den d h
    have hq : (0:ℝ) < w.1 := by exact_mod_cast Nat.pos_of_mem_divisors (mem_sigma.mp h).1
    change (wave _).re = (wave (((u*w.2:ℕ):ℝ)*((m:ℝ)/d))).re
    rw [Nat.cast_mul,←he]
    congr 2
    field_simp


def rwave (n q x : ℕ) := ram q (shift n (x+1))

lemma wave_congr {q : ℕ} (hq : 0 < q) {a b : ℤ} (h : a ≡ b [ZMOD (q:ℤ)]) :
    wave ((a:ℝ)/q) = wave ((b:ℝ)/q) := by
  have he := (wave_frac_iff hq (b-a)).mpr (Int.modEq_iff_dvd.mp h)
  calc
    _ = wave ((a:ℝ)/q)*wave (((b-a:ℤ):ℝ)/q) := by rw [he,mul_one]
    _ = _ := by rw [←wave_add]; congr 1; push_cast; ring

lemma rwave_period {q : ℕ} (hq : 0 < q) (n x : ℕ) : rwave n q (q+x) = rwave n q x := by
  have h : ((↑(q+x:ℕ):ℤ)+1) ≡ (x:ℤ)+1 [ZMOD (q:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1,by push_cast;ring⟩
  unfold rwave ram
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [wave_nat_mul,wave_nat_mul,wave_congr hq (shift_congr h)]

lemma periods {q : ℕ} (hq : 0 < q) (n k : ℕ) :
    ∑ x ∈ range (q*k), rwave n q x = (k:ℝ)*∑ x ∈ range q, rwave n q x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,add_comm,sum_range_add]
    simp_rw [rwave_period hq,ih]
    push_cast
    ring

lemma full_period {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ x ∈ range q, rwave n q x = (q:ℝ)*primitiveAF n q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have hs : ∑ d ∈ q.divisors, ∑ x ∈ range q, rwave n d x =
        ∑ d ∈ q.divisors, (q:ℝ)*primitiveAF n d := by
      rw [sum_comm,←mul_sum,prim_sum]
      simp_rw [rwave,ram_div hq]
      rw [rootsAt,card_filter,Nat.cast_sum,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp
    have hmem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hq.ne'⟩
    have he : ∑ d ∈ q.divisors.erase q, ∑ x ∈ range q, rwave n d x =
        ∑ d ∈ q.divisors.erase q, (q:ℝ)*primitiveAF n d := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hne,hd⟩ := mem_erase.mp hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hlt := lt_of_le_of_ne (Nat.le_of_dvd hq (Nat.mem_divisors.mp hd).1) hne
      have hl := ih d hlt hd0
      obtain ⟨k,hk⟩ := (Nat.mem_divisors.mp hd).1
      rw [hk,periods hd0,hl,Nat.cast_mul]
      ring
    rw [←add_sum_erase _ _ hmem,←add_sum_erase q.divisors (fun d => (q:ℝ)*primitiveAF n d) hmem,
      he] at hs
    exact add_right_cancel hs


lemma ram_abs {q : ℕ} (hq : 0 < q) (m : ℤ) : |ram q m| ≤ (q:ℝ) := by
  have hb : (nums q).card ≤ q-1 := by
    simpa [nums] using (card_filter_le (Ico 1 q) (fun i => i.Coprime q))
  unfold ram
  apply (abs_add_le ..).trans
  have h1 : |(if q=1 then 1 else (0:ℝ))| ≤ 1 := by split <;> norm_num
  apply le_trans (add_le_add h1 (abs_sum_le_sum_abs ..))
  calc
    _ ≤ 1 + ∑ _i ∈ nums q, (1:ℝ) := by
      gcongr with i
      exact (Complex.abs_re_le_norm _).trans_eq (Auxiliary.norm_e _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (by omega : 1+(nums q).card ≤ q)

lemma part_abs {q : ℕ} (hq : 0 < q) (n X : ℕ) :
    |∑ x ∈ range X, rwave n q x| ≤ (X:ℝ)*q := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa [nsmul_eq_mul,rwave] using (sum_le_sum (s := range X) (fun x _ =>
    ram_abs hq (shift n (x+1))))

lemma prim_abs {q : ℕ} (hq : 0 < q) (n : ℕ) : |primitiveAF n q| ≤ (q:ℝ) := by
  have h := part_abs hq n q
  rw [full_period hq,abs_mul,Nat.abs_cast] at h
  exact le_of_mul_le_mul_left h (by positivity)

lemma offset_period {q : ℕ} (hq : 0 < q) (n k x : ℕ) :
    rwave n q (q*k+x) = rwave n q x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,add_comm (q*k),add_assoc,rwave_period hq,ih]

lemma period_error {q : ℕ} (hq : 0 < q) (n X : ℕ) :
    |(∑ x ∈ range X, rwave n q x) - X*primitiveAF n q| ≤ 2*(q:ℝ)^2 := by
  have hX := Nat.div_add_mod X q
  conv_lhs =>
    arg 1
    lhs
    rw [←hX,sum_range_add,periods hq,full_period hq]
  simp_rw [offset_period hq]
  have he : (q:ℝ)*(X/q:ℕ)+(X%q:ℕ) = X := by exact_mod_cast hX
  rw [show (X/q:ℕ)*(q*primitiveAF n q)+(∑ x ∈ range (X%q), rwave n q x) -
      (X:ℝ)*primitiveAF n q = (∑ x ∈ range (X%q), rwave n q x) -
      (X%q:ℕ)*primitiveAF n q by linear_combination primitiveAF n q * he]
  apply (abs_sub ..).trans
  rw [abs_mul,Nat.abs_cast]
  have hlt : ((X%q:ℕ):ℝ) < q := by exact_mod_cast Nat.mod_lt X hq
  nlinarith [part_abs hq n (X%q),mul_le_mul_of_nonneg_left (prim_abs hq n)
    (Nat.cast_nonneg (α := ℝ) (X%q))]

def segment (n q X b : ℕ) : ℝ :=
  ∑ x ∈ range X, rwave n q (b*X+x)

lemma segment_error {q : ℕ} (hq : 0 < q) (n X b : ℕ) :
    |segment n q X b - X*primitiveAF n q| ≤ 4*(q:ℝ)^2 := by
  have h1 := period_error hq n (b*X+X)
  have h2 := period_error hq n (b*X)
  rw [sum_range_add,Nat.cast_add] at h1
  unfold segment
  rw [abs_le] at *
  constructor <;> linarith

end
end A270706

#print axioms A270706.segment_error
