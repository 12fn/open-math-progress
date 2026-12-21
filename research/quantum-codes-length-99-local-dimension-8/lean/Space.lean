import Pairing

namespace Q99
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 500000

def bits (r t : ℕ) (j : J) :=
  if j.val = 0 then 6 else if j.val < r then 7 else if j.val = r then t else 0

def Allowed (r t : ℕ) (c : Coef) : Prop :=
  (c 0).v % 2 = 0 ∧ ∀ j : J, j.val ≠ 0 → (c j).v < 2 ^ bits r t j

lemma allowed_zero (r t : ℕ) : Allowed r t 0 :=
  ⟨rfl, fun _ _ => Nat.two_pow_pos _⟩

lemma allowed_add {r t : ℕ} {c d : Coef} (hc : Allowed r t c) (hd : Allowed r t d) :
    Allowed r t (c+d) := by
  refine ⟨?_,fun j h => Nat.xor_lt_two_pow (hc.2 j h) (hd.2 j h)⟩
  change ((c 0).v ^^^ (d 0).v) % (2^1) = 0
  rw [Nat.xor_mod_two_pow, pow_one, hc.1, hd.1]
  rfl

abbrev Input (r t : ℕ) := (j : J) → Fin (2^bits r t j)

def encode {r t : ℕ} (u : Input r t) : Coef :=
  fun j => K.num (if j.val = 0 then 2*(u j).val else (u j).val)

lemma enc_val {r t : ℕ} (ht : t ≤ 7) (u : Input r t) (j : J) :
    (encode u j).v = if j.val = 0 then 2*(u j).val else (u j).val := by
  apply Nat.mod_eq_of_lt
  have h := (u j).isLt
  by_cases e : j.val = 0
  · simp only [bits, e, ↓reduceIte] at h ⊢
    omega
  rw [if_neg e]
  apply lt_of_lt_of_le h
  apply Nat.pow_le_pow_right (show 0 < 2 by decide) (j:=7)
  unfold bits
  split_ifs <;> omega

theorem enc_ok {r t : ℕ} (ht : t ≤ 7) (u : Input r t) : Allowed r t (encode u) := by
  constructor
  · rw [enc_val ht, Fin.val_zero,if_pos rfl, Nat.mul_mod_right]
  intro j h
  rw [enc_val ht, if_neg h]
  exact (u j).isLt

lemma enc_inj {r t : ℕ} (ht : t ≤ 7) : Function.Injective (@encode r t) := by
  intro u v h
  funext j
  apply Fin.ext
  have e := congrArg K.v (congrFun h j)
  simp only [enc_val ht] at e
  split at e <;> omega

lemma enc_surj {r t : ℕ} (ht : t ≤ 7) {c : Coef} (hc : Allowed r t c) :
    ∃ u : Input r t, encode u = c := by
  let u : Input r t := fun j =>
    ⟨if j.val = 0 then (c j).v/2 else (c j).v, by
      by_cases e : j.val = 0
      · rw [if_pos e, bits, if_pos e]
        have := (c j).bound
        omega
      rw [if_neg e]
      exact hc.2 j e⟩
  refine ⟨u, ?_⟩
  funext j
  apply K.ext
  rw [enc_val ht]
  by_cases e : j.val = 0
  · have ej : j = 0 := Fin.ext e
    have := hc.1
    simp only [u, ej, Fin.val_zero, ↓reduceIte]
    omega
  simp only [u, if_neg e]

-- L is used as a faithful label for the local quotient by {0,1}.
def label (w : Word) : Word := fun i => L i.val (w i)
def stab (r t : ℕ) : Finset Word :=
  Finset.univ.image (fun u : Input r t => label (ev (encode u)))

lemma mem_iff {r t : ℕ} (ht : t ≤ 7) (w : Word) :
    w ∈ stab r t ↔ ∃ c, Allowed r t c ∧ label (ev c) = w := by
  simp only [stab, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, enc_ok ht u, rfl⟩
  rintro ⟨c,hc,rfl⟩
  obtain ⟨u,rfl⟩ := enc_surj ht hc
  exact ⟨u,rfl⟩

lemma label_zero : label 0 = 0 :=
  funext fun i => (radical i 0).2 (Or.inl rfl)
lemma label_add (w z : Word) : label (w+z) = label w + label z :=
  funext fun i => L_add i.val (w i) (z i)

lemma ev_add (c d : Coef) : ev (c+d) = ev c + ev d := by
  funext i
  simp only [ev, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma additive {r t : ℕ} (ht : t ≤ 7) :
    0 ∈ stab r t ∧ ∀ w ∈ stab r t, ∀ z ∈ stab r t, w+z ∈ stab r t := by
  constructor
  · rw [mem_iff ht]
    refine ⟨0,allowed_zero r t, ?_⟩
    have he : ev 0 = 0 := by funext i; simp [ev]
    rw [he,label_zero]
  intro w hw z hz
  obtain ⟨c,hc,rfl⟩ := (mem_iff ht w).1 hw
  obtain ⟨d,hd,rfl⟩ := (mem_iff ht z).1 hz
  exact (mem_iff ht _).2 ⟨_,allowed_add hc hd, by rw [ev_add,label_add]⟩

noncomputable def poly (c : Coef) : K[X] := ∑ j, C (c j) * X ^ j.val

lemma poly_ev (c : Coef) (i : I) : (poly c).eval (site i) = ev c i := by
  simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,ev]

lemma poly_coeff (c : Coef) (j : J) : (poly c).coeff j.val = c j := by
  rw [poly,finsetSum_coeff,Fintype.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  intro k h
  rw [coeff_C_mul_X_pow, if_neg (fun e => h (Fin.ext e.symm))]

def weight (w : Word) := (Finset.univ.filter (fun i => label w i ≠ 0)).card

lemma no_short_check {r t : ℕ} {c : Coef} (hc : Allowed r t c)
    (hw : weight (ev c) ≤ 8) : c = 0 := by
  let S := Finset.univ.filter (fun i => label (ev c) i = 0)
  have hcS : 12 < Fintype.card (↥S) := by
    rw [Fintype.card_coe]
    have h := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
      (fun i => label (ev c) i = 0)
    rw [Finset.card_univ,Fintype.card_fin] at h
    change S.card + weight (ev c) = 99 at h
    omega
  have deg : (poly c).natDegree ≤ 6 :=
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      le_trans (natDegree_C_mul_X_pow_le _ _) (Nat.le_of_lt_succ j.isLt)
  have H : (poly c)^2 = poly c := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i : ↥S => site i.val) (distinct.comp Subtype.val_injective)
    · intro i
      rw [eval_pow,poly_ev]
      have hi := (Finset.mem_filter.mp i.property).2
      rcases (radical i.val _).1 hi with he|he <;> rw [he] <;> simp
    rw [natDegree_pow]
    omega
  have R : poly c * (poly c - 1) = 0 := by
    rw [mul_sub,mul_one,←sq,H,sub_self]
  rcases mul_eq_zero.mp R with z|o
  · funext j
    rw [←poly_coeff c j,z,coeff_zero]
    rfl
  have e : c 0 = 1 := by
    rw [←poly_coeff c 0,sub_eq_zero.mp o,coeff_one,Fin.val_zero,if_pos rfl]
  have hh := hc.1
  rw [e] at hh
  exact absurd hh (by decide)

lemma add_pi {D : Type} {u v : D → K} : u+v = 0 ↔ u = v := by
  constructor
  · exact fun h => funext fun i => CharTwo.add_eq_zero.mp (congrFun h i)
  rintro rfl
  exact funext fun i => CharTwo.add_self_eq_zero (u i)

lemma count {r t : ℕ} (ht : t ≤ 7) :
    (stab r t).card = ∏ j : J, 2 ^ bits r t j := by
  have hinj : Function.Injective (fun u : Input r t => label (ev (encode u))) := by
    intro u v h
    apply enc_inj ht
    apply add_pi.mp
    apply no_short_check (allowed_add (enc_ok ht u) (enc_ok ht v))
    change label (ev (encode u)) = label (ev (encode v)) at h
    rw [weight,ev_add,label_add,h,add_pi.mpr rfl]
    simp
  rw [stab,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_pi]
  simp only [Fintype.card_fin]

#print axioms count
#print axioms additive
end Q99
