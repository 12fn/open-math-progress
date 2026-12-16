import Div
namespace A270706
open Finset
noncomputable section

abbrev Point := ℤ × ℤ
def qform (t : Point) := t.1^2+2*t.2^2
def points (m : ℕ) : Finset Point :=
  ((Icc (-(m:ℤ)) m) ×ˢ (Icc (-(m:ℤ)) m)).filter fun t => qform t = m

lemma mem_points {m : ℕ} {t : Point} : t ∈ points m ↔ qform t = m := by
  simp only [points,mem_filter,mem_product,mem_Icc]
  refine and_iff_right_of_imp fun h => ?_
  unfold qform at h
  have ha : t.1^2 ≤ m := by nlinarith [sq_nonneg t.2]
  have hb : t.2^2 ≤ m := by nlinarith [sq_nonneg t.1,sq_nonneg t.2]
  constructor <;> constructor <;> nlinarith [sq_nonneg (m:ℤ)]

def act (c d : ℤ) (t : Point) : Point := (c*t.1-2*d*t.2,c*t.2+d*t.1)

lemma q_act (c d : ℤ) (t : Point) :
    qform (act c d t) = (c^2+2*d^2)*qform t := by
  simp only [qform,act]
  ring

lemma act_inj {p : ℕ} {c d : ℤ} (hp : 0 < p) (he : (p:ℤ) = c^2+2*d^2) :
    Function.Injective (act c d) := by
  have hp' : (p:ℤ) ≠ 0 := by omega
  rintro ⟨a,b⟩ ⟨u,v⟩ h
  simp only [act,Prod.mk.injEq] at h
  apply Prod.ext <;> dsimp <;> apply mul_left_cancel₀ hp' <;> rw [he]
  · linear_combination c * h.1 + 2*d * h.2
  · linear_combination c * h.2 - d * h.1

lemma prime_cast {p : ℕ} (hp : p.Prime) : Prime (p:ℤ) := by
  simpa only [Int.prime_iff_natAbs_prime,Int.natAbs_natCast]

lemma act_mem {p k : ℕ} {c d : ℤ} {t : Point} (hp : p.Prime)
    (he : (p:ℤ) = c^2+2*d^2) (hc : ¬ (p:ℤ) ∣ c) :
    t ∈ (points k).image (act c d) ↔
      t ∈ points (p*k) ∧ (p:ℤ) ∣ c*t.1+2*d*t.2 := by
  constructor
  · rintro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    rw [mem_points,q_act,←he,mem_points.mp hu,Int.natCast_mul]
    refine ⟨rfl,u.1,?_⟩
    simp only [act,he]; ring
  · rintro ⟨ht,hdiv⟩
    let a := (c*t.1+2*d*t.2)/p
    let b := (c*t.2-d*t.1)/p
    have ha : (p:ℤ)*a = c*t.1+2*d*t.2 := Int.mul_ediv_cancel' hdiv
    have hd : (p:ℤ) ∣ c*(c*t.2-d*t.1) := by
      rw [show c*(c*t.2-d*t.1) = p*t.2-d*(c*t.1+2*d*t.2) by rw [he]; ring]
      exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right hdiv _)
    have hb : (p:ℤ)*b = c*t.2-d*t.1 :=
      Int.mul_ediv_cancel' (((prime_cast hp).dvd_or_dvd hd).resolve_left hc)
    have hp0 : (p:ℤ) ≠ 0 := (prime_cast hp).ne_zero
    have e : act c d (a,b) = t := by
      apply Prod.ext <;> simp only [act] <;> apply mul_left_cancel₀ hp0
      · linear_combination c * ha - 2*d * hb - t.1 * he
      · linear_combination c * hb + d * ha - t.2 * he
    refine mem_image.mpr ⟨(a,b),mem_points.mpr ?_,e⟩
    rw [mem_points,←e,q_act,←he,Int.natCast_mul] at ht
    exact mul_left_cancel₀ hp0 ht


def joint (p k : ℕ) := (points (p*k)).filter fun t => (p:ℤ) ∣ t.1 ∧ (p:ℤ) ∣ t.2

lemma split_count {p k : ℕ} (hp : p.Prime) (hs : Split p) :
    (points (p*k)).card + (joint p k).card = 2*(points k).card := by
  obtain ⟨c,d,hc,hd,he⟩ := prime_norm hp hs
  have pc : ¬ (p:ℤ) ∣ c := by
    intro h
    have hl := Int.le_of_dvd hc h
    nlinarith
  have pd : ¬ (p:ℤ) ∣ d := by
    intro h
    have hl := Int.le_of_dvd hd h
    nlinarith
  have p2 : ¬ (p:ℤ) ∣ 2 := by
    intro h
    have hh : p ∣ 2 := by exact_mod_cast h
    have h' := Nat.le_of_dvd (by decide : 0 < 2) hh
    unfold Split at hs
    have := hp.two_le
    omega
  have hneg : (p:ℤ) = c^2+2*(-d)^2 := by simpa using he
  let A := (points k).image (act c d)
  let B := (points k).image (act c (-d))
  have hu : A ∪ B = points (p*k) := by
    ext t
    simp only [A,B,mem_union,act_mem hp he pc,act_mem hp hneg pc,←and_or_left]
    apply and_iff_left_of_imp
    intro ht
    have et := mem_points.mp ht
    rw [Int.natCast_mul] at et
    apply (prime_cast hp).dvd_or_dvd
    refine ⟨c^2*k-2*t.2^2,?_⟩
    unfold qform at et
    linear_combination c^2 * et + 2*t.2^2 * he
  have hi : A ∩ B = joint p k := by
    ext t
    simp only [A,B,mem_inter,act_mem hp he pc,act_mem hp hneg pc,joint,mem_filter]
    constructor
    · rintro ⟨⟨ht,h1⟩,_,h2⟩
      have hc' := dvd_add h1 h2
      have hd' := dvd_sub h1 h2
      rw [show c*t.1+2*d*t.2+(c*t.1+2*(-d)*t.2) = 2*(c*t.1) by ring] at hc'
      rw [show c*t.1+2*d*t.2-(c*t.1+2*(-d)*t.2) = 2*(2*(d*t.2)) by ring] at hd'
      have h2' {a : ℤ} (h : (p:ℤ) ∣ 2*a) := ((prime_cast hp).dvd_or_dvd h).resolve_left p2
      exact ⟨ht,((prime_cast hp).dvd_or_dvd (h2' hc')).resolve_left pc,
        ((prime_cast hp).dvd_or_dvd (h2' (h2' hd'))).resolve_left pd⟩
    · rintro ⟨ht,ha,hb⟩
      exact ⟨⟨ht,dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)⟩,
        ht,dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)⟩
  have hh := card_union_add_card_inter A B
  rw [hu,hi,card_image_of_injective _ (act_inj hp.pos he),
    card_image_of_injective _ (act_inj hp.pos hneg),←two_mul] at hh
  exact hh


lemma joint_zero {p k : ℕ} (hp : 0 < p) (hn : ¬p ∣ k) : (joint p k).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ h
  obtain ⟨ht,ha,hb⟩ := mem_filter.mp h
  obtain ⟨u,rfl⟩ := (show (p:ℤ) ∣ a from ha)
  obtain ⟨v,rfl⟩ := (show (p:ℤ) ∣ b from hb)
  apply hn
  rw [←Int.natCast_dvd_natCast]
  refine ⟨u^2+2*v^2,?_⟩
  apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
  have ht' := mem_points.mp ht
  simp only [qform,Int.natCast_mul] at ht'
  linear_combination -ht'

lemma joint_sq {p k : ℕ} (hp : 0 < p) :
    (joint p (p*k)).card = (points k).card := by
  symm
  have hp' : (p:ℤ) ≠ 0 := by omega
  apply card_bij (fun t _ => ((p:ℤ)*t.1,(p:ℤ)*t.2))
  · intro t ht
    refine mem_filter.mpr ⟨mem_points.mpr ?_,dvd_mul_right ..,dvd_mul_right ..⟩
    simp only [qform,Int.natCast_mul]
    have hh := mem_points.mp ht
    unfold qform at hh
    linear_combination (p:ℤ)^2 * hh
  · intro t _ u _ e
    exact Prod.ext (mul_left_cancel₀ hp' (Prod.mk.inj e).1)
      (mul_left_cancel₀ hp' (Prod.mk.inj e).2)
  · rintro ⟨a,b⟩ h
    obtain ⟨ht,ha,hb⟩ := mem_filter.mp h
    obtain ⟨u,rfl⟩ := (show (p:ℤ) ∣ a from ha)
    obtain ⟨v,rfl⟩ := (show (p:ℤ) ∣ b from hb)
    refine ⟨(u,v),mem_points.mpr ?_,rfl⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hp')
    have ht' := mem_points.mp ht
    simp only [qform,Int.natCast_mul] at ht' ⊢
    linear_combination ht'

lemma inert_count {p k : ℕ} (hp : Inert p) :
    (points (p*k)).card = (joint p k).card := by
  unfold joint
  rw [filter_true_of_mem]
  intro t ht
  obtain ⟨h1,h2⟩ := hp
  exact inert_divides_both h1 (by omega) (by unfold Split;omega) (dvd_mul_right ..)
    (mem_points.mp ht).symm


def without (p k : ℕ) := ∑ d ∈ k.divisors with ¬p ∣ d, chi d

lemma without_mul {p : ℕ} (hp : p.Prime) (k : ℕ) : without p (p*k) = without p k := by
  unfold without
  have h : ((p*k).divisors.filter fun d => ¬p ∣ d) =
      (k.divisors.filter fun d => ¬p ∣ d) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,hk⟩,hn⟩
      exact ⟨⟨(hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left h,
        right_ne_zero_of_mul hk⟩,hn⟩
    · rintro ⟨⟨h,hk⟩,hn⟩
      exact ⟨⟨dvd_mul_of_dvd_right h _,mul_ne_zero hp.ne_zero hk⟩,hn⟩
  rw [h]

lemma total_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    total (p*k) = chi p*total k + without p k := by
  rw [←without_mul hp k]
  let s := (p*k).divisors
  have he : ∑ d ∈ s with p ∣ d, chi d = chi p*total k := by
    unfold total
    rw [mul_sum]
    symm
    apply sum_bij (fun d _ => p*d)
    · intro d hd
      obtain ⟨hd,hk⟩ := Nat.mem_divisors.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨mul_dvd_mul_left p hd,mul_ne_zero hp.ne_zero hk⟩,dvd_mul_right ..⟩
    · intro d _ e _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro d hd
      obtain ⟨hd,⟨e,rfl⟩⟩ := mem_filter.mp hd
      obtain ⟨he,hn⟩ := Nat.mem_divisors.mp hd
      exact ⟨e,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos he,
        right_ne_zero_of_mul hn⟩,rfl⟩
    · intro d _
      rw [chi_mul]
  rw [←he]
  exact (sum_filter_add_sum_filter_not s (fun d => p ∣ d) chi).symm

lemma total_rec {p k : ℕ} (hp : p.Prime) :
    total (p*k) = (chi p+1)*total k - chi p*(if p ∣ k then total (k/p) else 0) := by
  rw [total_step hp]
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := h
    rw [without_mul hp,Nat.mul_div_cancel_left _ hp.pos,total_step hp]
    ring
  · rename_i h
    have hw : without p k = total k := by
      unfold without total
      rw [filter_true_of_mem]
      exact fun d hd he => h (he.trans (Nat.mem_divisors.mp hd).1)
    rw [hw]
    ring


lemma count_one : (points 1).card = 2 ∧ total 1 = 1 := by
  have he : points 1 = {((1:ℤ),(0:ℤ)),(-1,0)} := by
    ext ⟨a,b⟩
    simp only [mem_points,qform,mem_insert,mem_singleton,Prod.mk.injEq,Nat.cast_one]
    constructor
    · intro h
      have hb : b = 0 := by
        by_contra h1
        rcases lt_or_gt_of_ne h1 with h2|h2 <;> nlinarith [sq_nonneg a]
      subst b
      have ha : (a-1)*(a+1) = 0 := by linarith
      rcases mul_eq_zero.mp ha with h1|h1 <;> omega
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  simp [he,total,chi]

theorem count_points {m : ℕ} (hm : m%2 = 1) :
    ((points m).card:ℤ) = 2*total m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = 1
    · rw [he,count_one.1,count_one.2]; norm_num
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime he
    obtain ⟨k,hk⟩ := Nat.minFac_dvd m
    change m = p*k at hk
    have hk0 : 0 < k := by by_contra! h; rw [show k = 0 by omega,mul_zero] at hk; omega
    have hklt : k < m := hk ▸ lt_mul_of_one_lt_left hk0 hp.one_lt
    have ho := hm
    rw [hk,Nat.mul_mod] at ho
    have hk1 : k%2 = 1 := by
      by_contra h
      rw [show k%2 = 0 by omega,mul_zero] at ho
      contradiction
    rw [hk1,mul_one,Nat.mod_mod] at ho
    have hic := ih k hklt hk1
    have hj : ((joint p k).card:ℤ) = 2*(if p ∣ k then total (k/p) else 0) := by
      split
      · rename_i h
        obtain ⟨l,hl⟩ := h
        have h1 : l%2 = 1 := by rw [hl,Nat.mul_mod,ho,one_mul,Nat.mod_mod] at hk1;exact hk1
        have hlt := (Nat.le_of_dvd hk0 (show l ∣ k by rw [hl]; exact dvd_mul_left ..)).trans_lt hklt
        rw [hl,joint_sq hp.pos,Nat.mul_div_cancel_left _ hp.pos]
        exact ih l hlt h1
      · rename_i h
        rw [joint_zero hp.pos h]; simp
    rw [hk,total_rec hp]
    by_cases hs : Split p
    · have he' : chi p = 1 := by unfold chi; exact if_pos hs
      rw [he']
      have h := congrArg (Nat.cast : ℕ → ℤ) (split_count (k := k) hp hs)
      push_cast at h
      linarith
    · have hi : Inert p := ⟨hp,by unfold Split at hs;omega⟩
      have he' : chi p = -1 := by simp [chi,show ¬(p%8=1 ∨ p%8=3) from hs,hi.2]
      rw [he',inert_count hi]
      linarith

end
end A270706

#print axioms A270706.count_points
