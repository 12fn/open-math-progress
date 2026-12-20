import Allocation
open Allocation Finset
noncomputable section
namespace Gasket
abbrev Row := ℕ → ℝ
variable {N : ℕ}
abbrev Site (N : ℕ) := Fin N
abbrev Pattern (N : ℕ) := Finset (Site N)

def pairs (N : ℕ) : Boxes (Site N) :=
  ((univ ×ˢ univ : Finset (Site N × Site N)).filter (fun p => p.1 < p.2)).toList

lemma pairs_length (N : ℕ) : (pairs N).length = N.choose 2 := by
  rw [pairs,length_toList,card_product_filter_lt,card_fin]

lemma pairs_mem (p : Site N × Site N) : p ∈ pairs N ↔ p.1 < p.2 := by simp [pairs]

lemma zperm {l m : Boxes (Site N)} (h : l.Perm m) (f : W (Site N)) : Z l f = Z m f := by
  induction h generalizing f with
  | nil => rfl
  | cons p _ ih => exact ih (A p f)
  | swap p q l => simp only [Z,aa p q]
  | trans _ _ a b => exact (a _).trans (b _)

def rename (e : Equiv.Perm (Site N)) (p : Site N × Site N) : Site N × Site N :=
  if e p.1 < e p.2 then (e p.1,e p.2) else (e p.2,e p.1)

lemma rename_mem (e : Equiv.Perm (Site N)) (p : Site N × Site N) (h : p ∈ pairs N) :
    rename e p ∈ pairs N := by
  rw [pairs_mem] at *
  have hn := e.injective.ne h.ne
  unfold rename
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) hn.symm

lemma rename_inv (e : Equiv.Perm (Site N)) (p : Site N × Site N) (h : p ∈ pairs N) :
    rename e.symm (rename e p) = p := by
  rw [pairs_mem] at h
  unfold rename
  split <;> simp [h,not_lt_of_ge h.le]

lemma perm_pairs (e : Equiv.Perm (Site N)) : ((pairs N).map (rename e)).Perm (pairs N) := by
  have d : (pairs N).Nodup := nodup_toList _
  have nd : ((pairs N).map (rename e)).Nodup := by
    apply List.Nodup.map_on _ d
    intro p hp q hq eq
    rw [← rename_inv e p hp,eq,rename_inv e q hq]
  rw [List.perm_ext_iff_of_nodup nd d]
  intro p
  rw [List.mem_map]
  exact ⟨fun ⟨q,hq,eq⟩ => eq ▸ rename_mem e q hq,
         fun hp => ⟨_,rename_mem e.symm p hp,by simpa using rename_inv e.symm p hp⟩⟩

def pull (e : Equiv.Perm (Site N)) (f : W (Site N)) : W (Site N) := fun x => f (x ∘ e.symm)
lemma shift_pull (e : Equiv.Perm (Site N)) (f : W (Site N)) (i : Site N) :
    S i (pull e f) = pull e (S (e i) f) := by
  funext x
  apply congrArg f
  funext j
  simp [bump, Equiv.eq_symm_apply]

lemma act_pull (e : Equiv.Perm (Site N)) (f : W (Site N)) (p : Site N × Site N) :
    A p (pull e f) = pull e (A (rename e p) f) := by
  unfold A rename
  rw [shift_pull,shift_pull]
  split
  · rfl
  · funext x
    simp only [pull,Pi.add_apply]
    ring

lemma zpull (e : Equiv.Perm (Site N)) (l : Boxes (Site N)) (f : W (Site N)) :
    Z l (pull e f) = Z (l.map (rename e)) f := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih => rw [Z,act_pull,ih]; rfl

def weight (v : Row) (T : Pattern N) : W (Site N) :=
  fun x => ∏ i, v (x i + if i ∈ T then 1 else 0)

lemma symmetric (v : Row) (T U : Pattern N) (h : T.card = U.card) :
    Z (pairs N) (weight v T) = Z (pairs N) (weight v U) := by
  let a : {i // i ∈ T} ≃ {i // i ∈ U} := equivOfCardEq h
  let b : {i // i ∉ T} ≃ {i // i ∉ U} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl,h])
  let e := Equiv.subtypeCongr a b
  have em (i : Site N) : i ∈ T ↔ e i ∈ U := by
    dsimp [e,Equiv.subtypeCongr]
    by_cases hi : i ∈ T
    · simp [Equiv.sumCompl_symm_apply_of_pos hi,hi]
    · simp [Equiv.sumCompl_symm_apply_of_neg hi,hi]
      exact (b ⟨i,hi⟩).property
  have hh : weight v T = pull e (weight v U) := by
    funext x
    unfold pull weight
    refine prod_equiv e (by simp) ?_
    intro i _
    simp [em]
  rw [hh,zpull,zperm (perm_pairs e)]

def initial (N k : ℕ) : Pattern N := univ.filter (fun i => i.val < k)
lemma initial_card (k : ℕ) (h : k ≤ N) : (initial N k).card = k := by
  rcases h.eq_or_lt with rfl|h
  · have e : initial k k = univ := by ext i; simp [initial]
    simp [e]
  · have e : initial N k = Iio (⟨k,h⟩ : Fin N) := by ext i; simp [initial,Fin.lt_def]
    rw [e,Fin.card_Iio]

def glue (N : ℕ) (v : Row) : Row := fun k => Z (pairs N) (weight v (initial N k))
lemma glue_eq (v : Row) (T : Pattern N) : glue N v T.card = Z (pairs N) (weight v T) := by
  exact symmetric v _ _ (initial_card _ (by simpa using T.card_le_univ))

lemma insert_eq (v : Row) {T : Pattern N} {i : Site N} (hi : i ∉ T) :
    weight v (insert i T) = S i (weight v T) := by
  funext x
  apply prod_congr rfl
  intro j _
  by_cases h : i = j
  · subst j; simp [hi]
  · simp [Ne.symm h,bump_ne h]


def count (l : Boxes (Site N)) (i : Site N) := (l.filter (fun p => decide (i = p.1 ∨ i = p.2))).length

lemma zcap (l : Boxes (Site N)) (f g : W (Site N))
    (h : ∀ x : Load (Site N), (∀ i, x i ≤ count l i) → f x ≤ g x) : Z l f ≤ Z l g := by
  induction l generalizing f g with
  | nil => exact h 0 (fun _ => Nat.zero_le _)
  | cons p l ih =>
    rw [Z,Z]
    apply ih
    intro x hx
    have c (j : Site N) : x j ≤ count (p::l) j := by
      specialize hx j
      simp only [count,List.filter_cons] at hx ⊢
      split
      · exact Nat.le_succ_of_le hx
      · exact hx
    have b (i : Site N) (hi : i = p.1 ∨ i = p.2) (j : Site N) : bump i x j ≤ count (p::l) j := by
      by_cases e : i = j
      · subst j
        specialize hx i
        simp [count,hi] at hx ⊢
        exact hx
      · simpa [bump_ne e] using c j
    exact add_le_add (add_le_add (h _ c) (h _ (b _ (.inl rfl)))) (h _ (b _ (.inr rfl)))

lemma cap (i : Site N) : count (pairs N) i < N := by
  let l := (pairs N).filter (fun p => decide (i = p.1 ∨ i = p.2))
  have hm (p : Site N × Site N) : p ∈ l ↔ p.1 < p.2 ∧ (i = p.1 ∨ i = p.2) := by
    simp [l,pairs_mem]
  let other (p : Site N × Site N) := if i = p.1 then p.2 else p.1
  have h : l.toFinset.card ≤ (univ.erase i).card := by
    apply card_le_card_of_injOn other
    · intro p hp
      simp only [SetLike.mem_coe,List.mem_toFinset,hm] at hp
      simp only [SetLike.mem_coe,mem_erase,mem_univ,and_true,other]
      grind
    · intro p hp q hq
      simp only [SetLike.mem_coe,List.mem_toFinset,hm] at hp hq
      unfold other
      grind
  have nd : l.Nodup := (nodup_toList _).filter _
  rw [List.toFinset_card_of_nodup nd,card_erase_of_mem (mem_univ i),card_fin] at h
  change l.length < N
  have := i.isLt
  omega

def LC (N : ℕ) (v : Row) := (∀ k ≤ N, 0 < v k) ∧
  ∀ k, k+2 ≤ N → v k * v (k+2) ≤ v (k+1) * v (k+1)

def ratio (N : ℕ) (v : Row) (k : ℕ) := v (min k (N-1) + 1) / v (min k (N-1))
def liftRow (N : ℕ) (v : Row) : Row
| 0 => v 0
| k+1 => ratio N v k * liftRow N v k

variable {v : Row}
lemma ratio_eq (k : ℕ) (h : k < N) : ratio N v k = v (k+1) / v k := by
  unfold ratio
  rw [min_eq_left (by omega)]

lemma ratio_pos (h : 0 < N) (hv : LC N v) (k : ℕ) : 0 < ratio N v k :=
  div_pos (hv.1 _ (by omega)) (hv.1 _ (by omega))

lemma ratio_anti (hv : LC N v) : Antitone (ratio N v) := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases h : n+2 ≤ N
  · rw [ratio_eq _ (by omega),ratio_eq _ (by omega),div_le_div_iff₀ (hv.1 _ (by omega)) (hv.1 _ (by omega)),mul_comm]
    exact hv.2 _ h
  · simp [ratio,min_eq_right (show N-1 ≤ n+1 by omega),min_eq_right (show N-1 ≤ n by omega)]

lemma lift_eq (hv : LC N v) (k : ℕ) (h : k ≤ N) : liftRow N v k = v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [liftRow,ratio_eq _ h,ih (by omega),div_mul_cancel₀ _ (hv.1 _ (by omega)).ne']

lemma lift_pos (h : 0 < N) (hv : LC N v) (k : ℕ) : 0 < liftRow N v k := by
  induction k with
  | zero => exact hv.1 0 (Nat.zero_le _)
  | succ k ih => exact mul_pos (ratio_pos h hv k) ih

lemma glue_lift (hv : LC N v) (k : ℕ) : glue N v k = glue N (liftRow N v) k := by
  have e (x : Load (Site N)) (hx : ∀ i, x i ≤ count (pairs N) i) :
      weight v (initial N k) x = weight (liftRow N v) (initial N k) x := by
    apply prod_congr rfl
    intro i _
    have := cap i
    specialize hx i
    exact (lift_eq hv _ (by split <;> omega)).symm
  exact le_antisymm (zcap _ _ _ (fun x hx => (e x hx).le))
    (zcap _ _ _ (fun x hx => (e x hx).symm.le))

lemma lift_shift (T : Pattern N) (i : Site N) (x : Load (Site N)) :
    S i (weight (liftRow N v) T) x =
    ratio N v (x i + if i ∈ T then 1 else 0) * weight (liftRow N v) T x := by
  unfold S weight
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ
    (fun j => liftRow N v (x j + if j ∈ T then 1 else 0)) (mem_univ i)]
  rw [bump_self,Nat.add_right_comm,liftRow, mul_assoc]
  congr 1
  congr 1
  exact prod_congr rfl (fun j hj => by rw [bump_ne (Ne.symm (mem_erase.mp hj).1)])

lemma good_weight (h : 0 < N) (hv : LC N v) (T : Pattern N) :
    Good (weight (liftRow N v) T) := by
  refine ⟨fun x => prod_pos (fun _ _ => lift_pos h hv _), fun i =>
    ⟨fun k => ratio N v (k + if i ∈ T then 1 else 0), fun k => ratio_pos h hv _,
      fun _ _ le => ratio_anti hv (Nat.add_le_add_right le _), lift_shift T i⟩⟩

lemma zpos (l : Boxes (Site N)) {f : W (Site N)} (hf : ∀ x, 0 < f x) : 0 < Z l f := by
  induction l generalizing f with
  | nil => exact hf 0
  | cons p l ih => exact ih (f := A p f) (fun x => add_pos (add_pos (hf _) (hf _)) (hf _))

lemma glue_pos (h : 0 < N) (hv : LC N v) (k : ℕ) : 0 < glue N v k := by
  rw [glue_lift hv]
  exact zpos _ (good_weight h hv _).1

theorem glue_lc (h : 0 < N) (hv : LC N v) : LC N (glue N v) := by
  refine ⟨fun k _ => glue_pos h hv k, fun k hk => ?_⟩
  let T := initial N k
  have ht : T.card = k := initial_card _ (by omega)
  have hc : 1 < Tᶜ.card := by rw [card_compl,Fintype.card_fin,ht]; omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hc
  rw [mem_compl] at hi hj
  have hj' : j ∉ insert i T := by simp [hj,Ne.symm hij]
  let a := liftRow N v
  have eq (U : Pattern N) : Z (pairs N) (weight a U) = glue N v U.card :=
    (glue_eq _ _).symm.trans (glue_lift hv _).symm
  have e := allocation (pairs N) _ (good_weight h hv T) i j
  rw [← insert_eq _ hi,← insert_eq _ hj',← insert_eq _ hj] at e
  change Z _ (weight a _) * Z _ (weight a _) ≤ Z _ (weight a _) * Z _ (weight a _) at e
  rw [eq,eq,eq,eq,card_insert_of_notMem hj',card_insert_of_notMem hi,card_insert_of_notMem hj,ht,mul_comm] at e
  exact e

def geom (a r : ℝ) : Row := fun k => a * r^k

lemma glue_mono {u : Row} (hu : ∀ k ≤ N, 0 ≤ u k) (h : ∀ k ≤ N, u k ≤ v k) (t : ℕ) :
    glue N u t ≤ glue N v t := by
  apply zcap
  intro x hx
  have hh (i : Site N) : x i + (if i ∈ initial N t then 1 else 0) ≤ N := by
    specialize hx i
    have := cap i
    split <;> omega
  exact prod_le_prod (fun i _ => hu _ (hh i)) (fun i _ => h _ (hh i))

lemma geo_z (l : Boxes (Site N)) (f : W (Site N)) (r : ℝ) (h : ∀ i, S i f = r • f) :
    Z l f = f 0 * (1+2*r)^l.length := by
  induction l with
  | nil => simp [Z]
  | cons p l ih =>
    rw [Z,za,h,h,zscale,ih,List.length_cons,pow_succ]
    ring

lemma glue_geom (a r : ℝ) (k : ℕ) (hk : k ≤ N) :
    glue N (geom a r) k = geom (a^N * (1+2*r)^(N.choose 2)) r k := by
  let T := initial N k
  let f := weight (geom a r) T
  have sh (i : Site N) : S i f = r • f := by
    funext x
    simp only [f,S,weight,geom,Pi.smul_apply,smul_eq_mul]
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ
      (fun j => a*r^(x j + if j ∈ T then 1 else 0)) (mem_univ i)]
    rw [bump_self,Nat.add_right_comm,pow_succ]
    have e : ∀ j ∈ univ.erase i, bump i x j = x j :=
      fun _ hj => bump_ne (Ne.symm (mem_erase.mp hj).1) _
    rw [prod_congr (s₁ := univ.erase i) (s₂ := univ.erase i)
       (g := fun j => a*r^(x j + if j ∈ T then 1 else 0)) rfl (fun j hj => by rw [e j hj])]
    ring
  have f0 : f 0 = a^N * r^k := by
    have ht : T.card = k := initial_card _ hk
    simp only [f,weight,geom,Pi.zero_apply,zero_add,prod_mul_distrib,prod_const,card_fin]
    simp [apply_ite (fun n : ℕ => r^n),prod_ite_mem,ht]
  change Z _ f = _
  rw [geo_z _ f r sh,pairs_length,f0,geom]
  ring

def alpha (v : Row) := v 1 / v 0
def gamma (N : ℕ) (v : Row) := v N / v (N-1)

lemma bounds (h : 0 < N) (hv : LC N v) (k : ℕ) (hk : k ≤ N) :
    geom (v 0) (gamma N v) k ≤ v k ∧ v k ≤ geom (v 0) (alpha v) k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih (by omega)
    have l := ratio_anti hv (show k ≤ N-1 by omega)
    have u := ratio_anti hv (Nat.zero_le k)
    have hg : ratio N v (N-1) = gamma N v := by
      unfold gamma
      rw [ratio_eq _ (by omega),Nat.sub_add_cancel h]
    have ha : ratio N v 0 = alpha v := ratio_eq _ h
    rw [hg] at l
    rw [ha] at u
    have hp := hv.1 k (by omega)
    have he : ratio N v k * v k = v (k+1) := by
      rw [ratio_eq _ hk,div_mul_cancel₀ _ hp.ne']
    have gp := hg ▸ ratio_pos h hv (N-1)
    have ap := ha ▸ ratio_pos h hv 0
    have low := (mul_le_mul_of_nonneg_left lo gp.le).trans (mul_le_mul_of_nonneg_right l hp.le)
    have high := (mul_le_mul_of_nonneg_right u hp.le).trans (mul_le_mul_of_nonneg_left hi ap.le)
    rw [he] at low high
    simp only [geom,pow_succ] at *
    constructor <;> linarith only [low,high]

#print axioms glue_lc
end Gasket
