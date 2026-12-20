import Fixed

/-! Newton excludes the self term. Torque removes the penalty term and oddness
recovers the equations for the other seven bodies. -/
namespace Half
noncomputable section

abbrev Plane := ℝ × ℝ

def len2 (u : Plane) : ℝ := u.1^2 + u.2^2

def field (u : Plane) : Plane := rt (len2 u)^3 • u

def Newton (q : I → Plane) : Prop :=
  ∀ i, ∑ j ∈ Finset.univ.erase i, field (q i - q j) = q i

def base (x : V) (a : P) : Plane := (x (a,false),x (a,true))

def pts (x : V) (i : I) : Plane :=
  if i.2 then -base x i.1 else base x i.1

def R (q : I → Plane) (i : I) : Plane := q i - ∑ j, field (q i - q j)

def cross (u v : Plane) : ℝ := u.1*v.2-u.2*v.1

lemma field_neg (z : Plane) : field (-z) = -field z := by
  simp [field,len2]

lemma center (x : V) : ∑ i, pts x i = 0 := by
  simp [Fintype.sum_prod_type, pts]

lemma cross_pair (u v : Plane) : cross u (field (u-v)) = -cross v (field (v-u)) := by
  rw [← neg_sub u v, field_neg]
  simp [field,cross]
  ring

lemma torque (q : I → Plane) : ∑ i, cross (q i) (R q i) = 0 := by
  have a (i) : cross (q i) (R q i) = -∑ j, cross (q i) (field (q i-q j)) := by
    simp [cross,R,Prod.fst_sum,Prod.snd_sum,← Finset.mul_sum,Finset.sum_sub_distrib]
    ring
  simp_rw [a]
  rw [Finset.sum_neg_distrib, neg_eq_zero]
  let h (i j : I) := cross (q i) (field (q i-q j))
  have eq : (∑ i, ∑ j, h i j) = -(∑ i, ∑ j, h i j) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => cross_pair (q i) (q j)
  change (∑ i, ∑ j, h i j) = 0
  linarith

lemma oppR (x : V) (a : P) : R (pts x) (a,true) = -R (pts x) (a,false) := by
  have h (c : P) :
      (∑ k : Bool, field (pts x (a,true) - pts x (c,k))) =
      -(∑ k : Bool, field (pts x (a,false) - pts x (c,k))) := by
    simp [pts,sub_neg_eq_add]
    rw [show -base x a + base x c = -(base x a - base x c) by abel,
        show -base x a - base x c = -(base x a + base x c) by abel,
        field_neg,field_neg]
  unfold R
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [h]
  rw [Finset.sum_neg_distrib]
  change -base x a - -_ = -(base x a - _)
  abel

lemma component (x : V) (a : P) (j : I) :
    field (pts x (a,false) - pts x j) = (force x (a,false) j,force x (a,true) j) := by
  rcases j with ⟨k,c⟩
  cases c <;> simp [field,len2,pts,base,force,sq,d,sg,mul_comm,sub_eq_add_neg]

lemma resPos {x : V} (hx : F x = 0) (a : P) :
    R (pts x) (a,false) = if a = 0 then (0,-x (0,true)) else 0 := by
  have h1 := congrFun hx (a,false)
  have h2 := congrFun hx (a,true)
  unfold R
  simp_rw [component]
  by_cases h : a = 0
  · subst a
    simp [F,penalty] at h1 h2
    ext <;> simp [pts,base,Prod.fst_sum,Prod.snd_sum] <;> linarith
  · simp [F,penalty,h] at h1 h2
    ext <;> simp [pts,base,h,Prod.fst_sum,Prod.snd_sum] <;> linarith

lemma gauge {x : V} (hx : F x = 0) (h0 : 0 < x (0,false)) : x (0,true) = 0 := by
  have h := torque (pts x)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool,oppR,resPos hx] at h
  have aux (a : P) :
      cross (pts x (a,true)) (-(if a = 0 then ((0,-x (0,true)) : Plane) else 0)) +
        cross (pts x (a,false)) (if a = 0 then (0,-x (0,true)) else 0) =
      if a = 0 then -2*x (0,false)*x (0,true) else 0 := by
    by_cases h' : a = 0
    · subst a
      simp [cross,pts,base]
      ring
    · simp [h',cross]
  simp_rw [aux] at h
  simp at h
  exact h.resolve_left h0.ne'

lemma physical {x : V} (hx : F x = 0) (hy : x (0,true) = 0) : Newton (pts x) := by
  intro i
  have e : R (pts x) i = 0 := by
    rcases i with ⟨a,c⟩
    cases c <;> simp [oppR,resPos hx,hy, Prod.mk_zero_zero]
  have h := Finset.sum_erase_add (Finset.univ : Finset I) (fun j => field (pts x i - pts x j)) (Finset.mem_univ i)
  simp only [sub_self, show field 0 = 0 by simp [field], add_zero] at h
  rw [h]
  exact (sub_eq_zero.mp e).symm

end
end Half
