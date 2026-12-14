import Exp
namespace A270706
open Finset
noncomputable section

def denoms (P D : ℕ) := (Icc 1 D).filter fun q => q.Coprime P
def nums (q : ℕ) := (Ico 1 q).filter fun a => a.Coprime q
def freqs (P D : ℕ) := (denoms P D).sigma nums
def multipleFreqs (P D : ℕ) :=
  (freqs P D).sigma (fun w => denoms P (D/w.1))
def raw (P D : ℕ) := (denoms P D).sigma (fun d => Ico 1 d)

abbrev Fr := (_q : ℕ) × ℕ
abbrev MF := (_w : Fr) × ℕ
def expandFrac (z : MF) : Fr := ⟨z.2*z.1.1,z.2*z.1.2⟩

lemma mem_den {q P D : ℕ} :
    q ∈ denoms P D ↔ (0 < q ∧ q ≤ D) ∧ q.Coprime P := by
  simp [denoms,Nat.succ_le_iff]
lemma mem_num {q a : ℕ} : a ∈ nums q ↔ (0 < a ∧ a < q) ∧ a.Coprime q := by
  simp [nums,Nat.succ_le_iff]

lemma reduced_mem {q a u P D : ℕ} :
    (⟨⟨q,a⟩,u⟩ : MF) ∈ multipleFreqs P D ↔
      ((0 < q ∧ q ≤ D) ∧ q.Coprime P) ∧
      ((0 < a ∧ a < q) ∧ a.Coprime q) ∧
      ((0 < u ∧ u ≤ D/q) ∧ u.Coprime P) := by
  simp [multipleFreqs,freqs,mem_den,mem_num,and_assoc]

lemma raw_mem {d a P D : ℕ} : (⟨d,a⟩ : Fr) ∈ raw P D ↔
    ((0 < d ∧ d ≤ D) ∧ d.Coprime P) ∧ (0 < a ∧ a < d) := by
  simp [raw,mem_den,Nat.succ_le_iff]

lemma expand_mem {P D : ℕ} {z : MF} (hz : z ∈ multipleFreqs P D) :
    expandFrac z ∈ raw P D := by
  obtain ⟨⟨q,a⟩,u⟩ := z
  obtain ⟨⟨⟨hq,_⟩,hqP⟩,⟨⟨ha,haq⟩,_⟩,⟨hu,huq⟩,huP⟩ := reduced_mem.mp hz
  exact raw_mem.mpr ⟨⟨⟨Nat.mul_pos hu hq,(Nat.le_div_iff_mul_le hq).mp huq⟩,
    Nat.coprime_mul_iff_left.mpr ⟨huP,hqP⟩⟩, Nat.mul_pos hu ha,
      Nat.mul_lt_mul_of_pos_left haq hu⟩

lemma expand_injective {P D : ℕ} :
    Set.InjOn expandFrac (↑(multipleFreqs P D) : Set MF) := by
  rintro ⟨⟨q,a⟩,u⟩ h ⟨⟨r,b⟩,v⟩ g e
  obtain ⟨_,⟨_,ha⟩,⟨hu,_⟩,_⟩ := reduced_mem.mp h
  obtain ⟨_,⟨_,hb⟩,⟨hv,_⟩,_⟩ := reduced_mem.mp g
  have e1 : u*q = v*r := congrArg Sigma.fst e
  have e2 : u*a = v*b := congrArg (fun w : Fr => w.2) e
  have h1 := congrArg₂ Nat.gcd e2 e1
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,ha.gcd_eq_one,hb.gcd_eq_one,mul_one,mul_one] at h1
  subst v
  rw [Nat.eq_of_mul_eq_mul_left hu e1,Nat.eq_of_mul_eq_mul_left hu e2]


lemma expand_surjective {P D : ℕ} :
    ∀ w ∈ raw P D, ∃ z ∈ multipleFreqs P D, expandFrac z = w := by
  rintro ⟨d,a⟩ hw
  obtain ⟨⟨⟨hd,hD⟩,hc⟩,ha,had⟩ := raw_mem.mp hw
  let u := Nat.gcd a d
  have hu : 0 < u := Nat.gcd_pos_of_pos_left _ ha
  have h1 : u ∣ a := Nat.gcd_dvd_left a d
  have h2 : u ∣ d := Nat.gcd_dvd_right a d
  have hp := Nat.div_pos (Nat.le_of_dvd hd h2) hu
  have hh : u.Coprime P ∧ (d/u).Coprime P := by
    rw [←Nat.coprime_mul_iff_left,Nat.mul_div_cancel' h2]
    exact hc
  refine ⟨⟨⟨d/u,a/u⟩,u⟩,reduced_mem.mpr ⟨⟨⟨hp,(Nat.div_le_self ..).trans hD⟩,hh.2⟩,
    ⟨⟨Nat.div_pos (Nat.le_of_dvd ha h1) hu,Nat.div_lt_div_of_lt_of_dvd h2 had⟩,
      Nat.coprime_div_gcd_div_gcd hu⟩,⟨hu,?_⟩,hh.1⟩,?_⟩
  · rw [Nat.le_div_iff_mul_le hp,Nat.mul_div_cancel' h2]; exact hD
  · simp only [expandFrac,Nat.mul_div_cancel' h2,Nat.mul_div_cancel' h1]

def mainWeight (P D : ℕ) : ℝ := ∑ u ∈ denoms P D, (chi u : ℝ)/u

def amp (P D q : ℕ) : ℝ := ((chi q : ℝ)/q) * mainWeight P (D/q)

def divisorWave (P D : ℕ) (m : ℤ) : ℤ :=
  ∑ d ∈ denoms P D, if (d:ℤ) ∣ m then chi d else 0

lemma transform_raw (P D : ℕ) (m : ℤ) :
    (divisorWave P D m : ℂ) = (mainWeight P D:ℂ) +
      ∑ w ∈ raw P D, (chi w.1:ℂ)/w.1*wave (w.2*((m:ℝ)/w.1)) := by
  unfold divisorWave mainWeight raw
  rw [Int.cast_sum,Complex.ofReal_sum,sum_sigma,←sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hp := (mem_den.mp hd).1.1
  have hw := wave_sum hp m
  rw [show range d = insert 0 (Ico 1 d) by ext i; simp; omega, sum_insert (by simp)] at hw
  simp only [Nat.cast_zero,zero_mul,wave_zero] at hw
  dsimp only
  rw [←mul_sum,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast,
    show ∀ w : ℂ, (chi d:ℂ)/d + (chi d:ℂ)/d*w = (chi d:ℂ)/d*(1+w) by intro; ring,hw]
  split <;> simp [*, hp.ne']


lemma transform (P D : ℕ) (m : ℤ) :
    (divisorWave P D m : ℂ) = (mainWeight P D:ℂ) +
      ∑ w ∈ freqs P D, (amp P D w.1:ℂ)*wave (w.2*((m:ℝ)/w.1)) := by
  rw [transform_raw]
  congr 1
  let f := fun w : Fr => (chi w.1:ℂ)/w.1 * wave (w.2*((m:ℝ)/w.1))
  have e : ∑ z ∈ multipleFreqs P D, f (expandFrac z) = ∑ w ∈ raw P D, f w := by
    apply sum_bij (fun z _ => expandFrac z) (fun z h => expand_mem h)
    · exact fun _ hx _ hy e => expand_injective hx hy e
    · intro b hb; obtain ⟨z,hz,he⟩ := expand_surjective b hb; exact ⟨z,hz,he⟩
    · exact fun _ _ => rfl
  rw [←e,multipleFreqs,sum_sigma]
  refine sum_congr rfl fun w hw => ?_
  unfold amp mainWeight
  rw [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun u hu => ?_
  dsimp only [f,expandFrac]
  rw [chi_mul]
  push_cast
  have hu0 := (mem_den.mp hu).1.1
  have hu' : (0:ℝ) < u := by exact_mod_cast hu0
  rw [show (u:ℝ)*w.2*((m:ℝ)/(u*w.1)) = w.2*((m:ℝ)/w.1) by
    rw [mul_comm (u:ℝ) (w.1:ℝ),←div_div,mul_comm (u:ℝ) (w.2:ℝ),mul_assoc,mul_div_cancel₀ _ hu'.ne']]
  ring


def phase (P : ℕ) (w : Fr) : ℝ :=
  (((P*w.2) % w.1 : ℕ):ℝ)/w.1

def term (P A Y j x : ℕ) : ℤ := Y + (P:ℤ)*j - G (A+P*x)

lemma split_wave {P A Y j x : ℕ} {w : Fr} (hq : 0 < w.1) :
    wave (w.2*((term P A Y j x:ℝ)/w.1)) =
      wave (w.2*((Y:ℝ)/w.1)) * wave (phase P w*j) *
        wave (w.2*(-(G (A+P*x):ℝ)/w.1)) := by
  have e : wave ((((P*w.2/w.1)*j:ℕ):ℝ)) = 1 :=
    (wave_one_iff _).mpr ⟨((P*w.2/w.1)*j:ℕ),by push_cast; rfl⟩
  have hq' : (0:ℝ) < w.1 := by positivity
  have he : (w.1:ℝ)*(P*w.2/w.1:ℕ)+((P*w.2)%w.1:ℕ) = (P:ℝ)*w.2 := by
    exact_mod_cast Nat.div_add_mod (P*w.2) w.1
  rw [←wave_add,←wave_add,←mul_one (wave (_+_ : ℝ)),←e,←wave_add]
  congr 1
  unfold phase term
  push_cast
  field_simp
  linear_combination -(j:ℝ) * he

def coeff (P D X A Y : ℕ) (w : Fr) : ℂ :=
  (amp P D w.1:ℂ)*wave (w.2*((Y:ℝ)/w.1))*quarticSum X A P w.1 w.2

lemma block_transform (P D X A Y j : ℕ) :
    (∑ x ∈ range X, (divisorWave P D (term P A Y j x) : ℂ)) =
      (X:ℂ)*mainWeight P D +
      ∑ w ∈ freqs P D, coeff P D X A Y w * wave (phase P w * j) := by
  simp_rw [transform]
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul,sum_comm]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  have hq := (mem_den.mp (mem_sigma.mp hw).1).1.1
  unfold coeff quarticSum
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [split_wave hq]
  ring

end
end A270706
