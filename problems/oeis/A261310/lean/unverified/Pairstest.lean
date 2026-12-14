import Width

open Finset
namespace ZeroSpacing.Word

def place (r t d x : ℕ) :=
  10 ≤ x ∧ r ∣ x ∧ t ∣ x+10*d-10 ∧ d ≠ 1 ∧ r.Coprime 10

instance (r t d x : ℕ) : Decidable (place r t d x) := by unfold place; infer_instance

variable {m r t d x y c D R U : ℕ} {l : List ℕ} {S : Finset ℕ}

theorem place_gap (h : place r t d x) (hh : place r t d y) (hxy : x < y) :
    x + r.lcm t ≤ y := by
  obtain ⟨hx,h1,h2,_⟩ := h
  obtain ⟨hy,h3,h4,_⟩ := hh
  have ht := Nat.dvd_sub h4 h2
  rw [show y+10*d-10-(x+10*d-10)=y-x by omega] at ht
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (Nat.lcm_dvd (Nat.dvd_sub h3 h1) ht)
  omega

theorem place_gcd (h : place r t d x) (hd : d < m) : r.gcd t ≤ m := by
  obtain ⟨hx,h1,h2,h3,h4⟩ := h
  have h5 := (Nat.gcd_dvd_left r t).trans h1
  have h6 := (Nat.gcd_dvd_right r t).trans h2
  have h7 := h4.of_dvd_left (Nat.gcd_dvd_left r t)
  by_cases h0 : d = 0
  · have hs := Nat.dvd_sub h5 h6
    rw [show x-(x+10*d-10)=10 by omega] at hs
    have hh := Nat.eq_one_of_dvd_one (by
      rw [← h7.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl _) hs : (r.gcd t) ∣ 1)
    omega
  · have hs := Nat.dvd_sub h6 h5
    rw [show x+10*d-10-x=10*(d-1) by omega] at hs
    have := Nat.le_of_dvd (show 0 < d-1 by omega) (h7.dvd_of_dvd_mul_left hs)
    omega

def hits (c D r t d : ℕ) := (Ico c (c+10*D)).filter (place r t d)

theorem hits_bound (c D : ℕ) (hd : d < m) :
    ((hits c D r t d).card-1)*(r*t) ≤ 10*D*m := by
  let E := hits c D r t d
  by_cases h : E.card = 0
  · change (E.card-1)*(r*t) ≤ _
    rw [h]; simp
  obtain ⟨x,hx,y,hy,hxy,hz⟩ :=
    spread id (S := E) (R := r.lcm t) (show E.card-1 < E.card by omega)
      (fun i hi j hj => place_gap (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h1 := mem_Ico.mp (mem_filter.mp hx).1
  have h2 := mem_Ico.mp (mem_filter.mp hy).1
  have h3 := place_gcd (mem_filter.mp hx).2 hd
  simp only [id_eq] at hz
  have h4 : (E.card-1)*r.lcm t ≤ 10*D := by omega
  have hh := Nat.mul_le_mul h4 h3
  rw [mul_assoc, Nat.lcm_mul_gcd] at hh
  exact hh


def income (S : Finset ℕ) (m x : ℕ) :=
  ∑ r ∈ S, ∑ t ∈ S, ∑ d ∈ range m, if place r t d x then 2*t else 0

def paid (S : Finset ℕ) (m c D : ℕ) :=
  ∑ x ∈ Ico c (c+10*D), income S m x

theorem income_ge (hr : r ∈ S) (ht : t ∈ S) (hd : d < m) (hp : place r t d x) :
    2*t ≤ income S m x := by
  unfold income
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hr)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) ht)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hd))
  rw [if_pos hp]

theorem paid_eq (S : Finset ℕ) (m c D : ℕ) :
    paid S m c D = ∑ r ∈ S, ∑ t ∈ S, ∑ d ∈ range m, (hits c D r t d).card*(2*t) := by
  unfold paid income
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

theorem one_hit (c D : ℕ) (hr : U ≤ r) (ht : t ≤ R) (hd : d < m) :
    U*((hits c D r t d).card*(2*t)) ≤ 2*U*R+20*D*m := by
  let k := (hits c D r t d).card
  have hh : (k-1)*(U*t) ≤ 10*D*m :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans (hits_bound c D hd)
  calc
    U*(k*(2*t)) ≤ U*((k-1+1)*(2*t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 2*U*t+2*((k-1)*(U*t)) := by ring
    _ ≤ 2*U*R+2*(10*D*m) := Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.mul_le_mul_left _ hh)
    _ = _ := by ring

theorem paid_le (m c D : ℕ) (hS : ∀ r ∈ S, U ≤ r ∧ r ≤ R) :
    U*paid S m c D ≤ S.card^2*m*(2*U*R+20*D*m) := by
  rw [paid_eq,Finset.mul_sum]
  calc
    _ ≤ ∑ _r ∈ S, ∑ _t ∈ S, ∑ _d ∈ range m, (2*U*R+20*D*m) := by
      apply sum_le_sum; intro r hr; rw [Finset.mul_sum]
      apply sum_le_sum; intro t ht; rw [Finset.mul_sum]
      exact sum_le_sum (fun d hd => one_hit c D (hS r hr).1 (hS t ht).2 (mem_range.mp hd))
    _ = _ := by simp only [sum_const,smul_eq_mul,card_range]; ring


theorem not_one (h : Word c l) : distance l ≠ 1 := by
  cases h with
  | nil => simp
  | @link c r l hr _ _ hp _ =>
    rw [distance_cons]
    intro he
    rw [show r=2 by omega] at hp
    exact (by decide : ¬ Nat.Coprime 2 10) hp

theorem front (h : Word c l) (hm : 0 < m) (hs : ∀ r ∈ l, r ∣ m ∨ r ∈ S) :
    distance l < m ∨ ∃ d t v, d < m ∧ d ≠ 1 ∧ t ∈ S ∧
      distance l = d+(t-1)+distance v ∧ v.length < l.length ∧ v ⊆ l ∧
      Word (c+10*d) (t::v) := by
  by_cases he : ∃ t ∈ l, ¬ t ∣ m
  · obtain ⟨u,t,v,hu,ht,hl⟩ : ∃ u t v, (∀ r ∈ u, r ∣ m) ∧ ¬t ∣ m ∧ l=u++t::v := by
      clear h hs
      induction l with
      | nil => simp at he
      | cons x l ih =>
        by_cases hx : x ∣ m
        · obtain ⟨u,t,v,hu,ht,hl⟩ := ih (by simpa [hx] using he)
          refine ⟨x::u,t,v,?_,ht,by rw [hl]; rfl⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl|hr
          · exact hx
          · exact hu _ hr
        · exact ⟨[],x,l,by simp,hx,rfl⟩
    subst l
    obtain ⟨h1,h2⟩ := h.split
    exact .inr ⟨distance u,t,v,h1.under hu hm,h1.not_one,(hs _ (by simp)).resolve_left ht,
      by simp [distance,add_assoc],by simp; omega,
      fun {_} hx => by simp [hx],h2⟩
  · exact .inl (h.under (fun t ht => not_not.mp (fun hnd => he ⟨t,ht,hnd⟩)) hm)

theorem paid_split (S : Finset ℕ) (m c d D : ℕ) :
    paid S m c (d+D) = paid S m c d + paid S m (c+10*d) D := by
  unfold paid
  rw [Nat.mul_add,← add_assoc]
  exact (sum_Ico_consecutive _ (by omega) (by omega)).symm

theorem previous_dvd (h : Word c (t::l)) : t ∣ c+10*(t-1) := by
  cases h with
  | link hr hc hd _ _ =>
    rw [show c+10*(t-1) = c-10+10*t by omega]
    exact dvd_add hd (dvd_mul_left _ _)

theorem paid_after (h : Word c l) (hm : 0 < m)
    (hs : ∀ t ∈ l, t ∣ m ∨ t ∈ S) (hs' : ∀ t ∈ S, m ≤ t)
    (hr : r ∈ S) (hc : 10 ≤ c) (hp : r.Coprime 10) (hd : r ∣ c) :
    distance l ≤ m + paid S m c (distance l) := by
  induction len : l.length using Nat.strong_induction_on generalizing l c r with
  | h len ih =>
    rcases h.front hm hs with hu | ⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
    · omega
    have hd' := hw.previous_dvd
    cases hw with
    | link ht hc' ht' hp' hv =>
      have he : place r t d c := ⟨hc,hd,ht',h2,hp⟩
      have hh := ih v.length (by omega) hv (fun z hz => hs z (h6 hz)) h3
        (by omega) hp' hd' rfl
      have ha : 2*t ≤ paid S m c (d+(t-1)) :=
        (income_ge hr h3 h1 he).trans (single_le_sum (f := income S m)
          (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,by omega⟩))
      have := hs' t h3
      rw [h4,paid_split,Nat.mul_add 10 d,← add_assoc c]
      omega


theorem paid_total (h : Word c l) (hm : 0 < m)
    (hs : ∀ t ∈ l, t ∣ m ∨ t ∈ S) (hs' : ∀ t ∈ S, m ≤ t ∧ t ≤ R) :
    distance l ≤ 2*m+R+paid S m c (distance l) := by
  rcases h.front hm hs with hu|⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
  · omega
  have hd' := hw.previous_dvd
  cases hw with
  | link ht hc ht' hp hv =>
    have hh := hv.paid_after hm (fun z hz => hs z (h6 hz)) (fun y hy => (hs' y hy).1) h3
      (by omega) hp hd'
    have := hs' t h3
    rw [h4,paid_split,Nat.mul_add 10 d,← add_assoc c]
    omega

theorem paired_bound (h : Word c l) (hm : 0 < m)
    (hs : ∀ t ∈ l, t ∣ m ∨ t ∈ S) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U) :
    U*distance l ≤ U*(2*m+R)+S.card^2*m*(2*U*R+20*distance l*m) := by
  have hb := h.paid_total hm hs (fun t ht => ⟨hu.trans (hs' t ht).1,(hs' t ht).2⟩)
  apply (Nat.mul_le_mul_left U hb).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (paid_le m c (distance l) hs') _

theorem separated_bound (h : Word c l) (hm : 0 < m)
    (hs : ∀ t ∈ l, t ∣ m ∨ t ∈ S) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U)
    (ha : 40*S.card^2*m^2 ≤ U) :
    distance l ≤ 2*(2*m+R+2*S.card^2*m*R) := by
  apply Nat.le_of_mul_le_mul_left _ (hm.trans_le hu)
  have hh := h.paired_bound hm hs hs' hu
  nlinarith only [hh,Nat.mul_le_mul_right (distance l) ha]

end ZeroSpacing.Word

#print axioms ZeroSpacing.Word.separated_bound
