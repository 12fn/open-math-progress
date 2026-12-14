import SixSizes
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {m r t d x y c D R U b : ℕ} {l u v : List ℕ} {S : Finset ℕ}

def spot (b r t d x : ℕ) : Prop := place r t d x ∧ t.Coprime 10 ∧ x%20=b

instance (b r t d x : ℕ) : Decidable (spot b r t d x) := by unfold spot;infer_instance

def visits20 (b c D r t d : ℕ) := (Ico c (c+10*D)).filter (spot b r t d)

theorem spot_space (h : spot b r t d x) (hh : spot b r t d y) (hxy : x < y) :
    x + 20*(r.lcm t) ≤ y := by
  obtain ⟨⟨hx,h1,h2,_,hp⟩,ht,hb⟩ := h
  obtain ⟨⟨hy,h3,h4,_,_⟩,_,hb'⟩ := hh
  have hu := Nat.dvd_sub h4 h2
  rw [show y+10*d-10-(x+10*d-10)=y-x by omega] at hu
  have hg : Nat.lcm r t ∣ y-x := Nat.lcm_dvd (Nat.dvd_sub h3 h1) hu
  have hd : 20 ∣ y-x := (Nat.modEq_iff_dvd' hxy.le).mp (hb.trans hb'.symm)
  have hv := (hp.mul_left ht).of_dvd_left (Nat.lcm_dvd_mul _ _)
  have hc : Nat.Coprime 20 (r.lcm t) :=
    ((hv.mul_right hv).of_dvd_right (by decide : 20 ∣ 10*10)).symm
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (hc.mul_dvd_of_dvd_of_dvd hd hg)
  omega

theorem visits_scale (b c D r t d : ℕ) :
    2*((visits20 b c D r t d).card-1)*(r*t) ≤ D*r.gcd t := by
  let E := visits20 b c D r t d
  by_cases he : E.card = 0
  · change 2*(E.card-1)*(r*t) ≤ _
    rw [he];simp
  obtain ⟨x,hx,y,hy,_,hz⟩ :=
    spread id (S:=E) (R:=20*r.lcm t) (show E.card-1 < E.card by omega)
      (fun i hi j hj => spot_space (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h1 := mem_Ico.mp (mem_filter.mp hx).1
  have h2 := mem_Ico.mp (mem_filter.mp hy).1
  simp only [id_eq] at hz
  rw [mul_left_comm (E.card-1)] at hz
  have h4 : 2*(E.card-1)*r.lcm t ≤ D := by rw [mul_assoc];omega
  have hh := Nat.mul_le_mul_right (r.gcd t) h4
  rwa [mul_assoc _ (r.lcm t),Nat.lcm_mul_gcd] at hh

def credit20 (b : ℕ) (S : Finset ℕ) (m x : ℕ) :=
  ∑ r ∈ S, ∑ t ∈ S, ∑ d ∈ range m, if spot b r t d x then 2*t else 0

def budget20 (b : ℕ) (S : Finset ℕ) (m c D : ℕ) :=
  ∑ x ∈ Ico c (c+10*D), credit20 b S m x

theorem credit20_ge (hr : r ∈ S) (ht : t ∈ S) (hd : d < m) (hp : spot b r t d x) :
    2*t ≤ credit20 b S m x := by
  unfold credit20
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hr)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) ht)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hd))
  rw [if_pos hp]

theorem budget20_eq (b : ℕ) (S : Finset ℕ) (m c D : ℕ) :
    budget20 b S m c D = ∑ r ∈ S, ∑ t ∈ S, ∑ d ∈ range m, (visits20 b c D r t d).card*(2*t) := by
  unfold budget20 credit20
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter,sum_const,smul_eq_mul]
  rfl

theorem budget20_split (b : ℕ) (S : Finset ℕ) (m c d D : ℕ) :
    budget20 b S m c (d+D) = budget20 b S m c d + budget20 b S m (c+10*d) D := by
  unfold budget20
  rw [Nat.mul_add,← add_assoc]
  exact (sum_Ico_consecutive _ (by omega) (by omega)).symm


end ZeroSpacing.Word


