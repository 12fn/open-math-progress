import Mathlib

/-!
# A262954: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or 8*z^2.

Source: https://oeis.org/A262954
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262954 (Zhi-Wei Sun, Oct 05 2015), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 2, 2, 3, 2, 1, 4, 5, 3, ...). `a n` is the number of
  pairs (x, y) of natural numbers with y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or
  8*z^2, exactly as in the OEIS name.
* The condition is written without subtraction as an equation for n, with z a natural number (z
  and -z give the same value). The division by 2 is exact.
* Only part (i) of the conjecture is formalized; the other parts are different statements.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a262954

/-- The condition in the name of A262954 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧ ∃ z : ℕ, x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n

/-- A262954: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262954
open OMA.S_oeis_a262954
namespace A262954

def exceptions : Finset ℕ := {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334}

def GoalAt (n : ℕ) := (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ exceptions)

theorem finitePairs (n : ℕ) : Set.Finite {p : ℕ × ℕ | P n p.1 p.2} := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x ≤ n ∧ y ≤ n
  change x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n at hz
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have ht : 2 * y ≤ y * (y + 1) := by nlinarith
  omega

theorem ofTwo {n x y u v : ℕ} (h : P n x y) (k : P n u v) (d : x ≠ u ∨ y ≠ v) :
    GoalAt n := by
  have ha : 1 < a n := (Set.one_lt_ncard (finitePairs n)).mpr
    ⟨(x,y), h, (u,v), k, by simp; tauto⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

namespace Count
open Finset Matrix

theorem det_dvd {d c : ℕ} (v : Fin 5 → ℕ) (hv : ∀ i, v i ^ 4 ≡ c [MOD d]) :
    (d:ℤ) ∣ (vandermonde (fun i => (v i : ℤ))).det := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let M := vandermonde (fun i => (v i : ZMod d))
  have h₁ : M.det = 0 := by
    rw [← det_updateCol_add_smul_self M (show (4 : Fin 5) ≠ 0 by decide) (1-(c:ZMod d))]
    apply det_zero_of_column_eq (show (4 : Fin 5) ≠ 0 by decide)
    intro i
    have h : (v i : ZMod d)^4 = c := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hv i)
    simp [M,vandermonde_apply,h]
  rw [det_vandermonde]
  unfold M at h₁
  rw [det_vandermonde] at h₁
  simpa only [Int.cast_prod,Int.cast_sub,Int.cast_natCast] using h₁

theorem det_lt {L k : ℕ} (hl : 0 < L) (v : Fin 5 → ℕ) (hv : ∀ i, v i / L = k) :
    |(vandermonde (fun i => (v i : ℤ))).det| < (L:ℤ)^10 := by
  have hr (i : Fin 5) : k*L ≤ v i ∧ v i < k*L+L := by
    have h := Nat.mod_add_div (v i) L
    have hh := Nat.mod_lt (v i) hl
    rw [hv,mul_comm] at h
    omega
  rw [det_vandermonde,abs_prod]
  have h₁ (i j : Fin 5) : |(v j:ℤ)-v i| ≤ (L:ℤ)-1 := by
    have := hr i
    have := hr j
    rw [abs_le]
    omega
  calc
    _ ≤ ∏ i : Fin 5, ((L:ℤ)-1)^(Ioi i).card := by
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro i _
      rw [abs_prod,← prod_const]
      exact prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => h₁ i j)
    _ = ((L:ℤ)-1)^10 := by
      rw [prod_pow_eq_pow_sum, show (∑ i : Fin 5, (Ioi i).card) = 10 by decide]
    _ < _ := by gcongr <;> omega

theorem root_block {L d c k : ℕ} (hl : 0 < L) (hd : L^10 ≤ d) {s : Finset ℕ}
    (hs : ∀ x ∈ s, x/L = k ∧ x^4 ≡ c [MOD d]) : s.card ≤ 4 := by
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_subset_card_eq (show 5 ≤ s.card by omega)
  let v : Fin 5 ↪o ℕ := t.orderEmbOfFin ht'
  have hv (i : Fin 5) := hs (v i) (ht (orderEmbOfFin_mem t ht' i))
  have h₁ := det_dvd (c := c) (d := d) v (fun i => (hv i).2)
  have h₂ := det_lt (k := k) hl v (fun i => (hv i).1)
  have h₃ : (vandermonde (fun i => (v i : ℤ))).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr (fun i j he => v.injective (by exact_mod_cast he))
  have h₄ := Int.le_of_dvd (abs_pos.mpr h₃) ((dvd_abs _ _).mpr h₁)
  exact (not_lt_of_ge h₄) (lt_of_lt_of_le h₂ (by exact_mod_cast hd))

theorem roots {L R d c : ℕ} (hl : 0 < L) (hd : L^10 ≤ d) :
    #{x ∈ range (R*L) | x^4 ≡ c [MOD d]} ≤ 4*R := by
  let s := {x ∈ range (R*L) | x^4 ≡ c [MOD d]}
  have h : ∀ x ∈ s, x/L ∈ range R :=
    fun _ hx => mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr (mem_range.mp (mem_filter.mp hx).1))
  conv_rhs => rw [← card_range R]
  apply card_le_mul_card_image_of_maps_to (f := fun x => x/L) (s := s) h
  intro k _
  exact root_block (k := k) (c := c) hl hd (fun x hx =>
    ⟨(mem_filter.mp hx).2,(mem_filter.mp (mem_filter.mp hx).1).2⟩)

abbrev Pt := ℕ × ℕ × ℕ
abbrev Collision := Pt × Pt

def X (p : Pt) := p.1
def Y (p : Pt) := p.2.1
def Z (p : Pt) := p.2.2

def F (Q : ℕ) (p : Pt) :=
  (X p)^4 + 1 + 9*(2*(3*Q+Y p)^2+(3*Q+Y p)+(Z p+1)^2)

def dy (c : Collision) : ℤ := Y c.1 - (Y c.2:ℤ)
def dz (c : Collision) : ℤ := Z c.1 - (Z c.2:ℤ)
def g (c : Collision) : ℕ := (dy c).natAbs.gcd (dz c).natAbs

def box (H Q : ℕ) : Finset Pt := range H ×ˢ range Q ×ˢ range Q
def collisions (H Q : ℕ) : Finset Collision :=
  ((box H Q) ×ˢ (box H Q)).filter fun c => F Q c.1 = F Q c.2

theorem mem_box {H Q : ℕ} {p : Pt} : p ∈ box H Q ↔ X p < H ∧ Y p < Q ∧ Z p < Q := by
  simp [box,X,Y,Z]

theorem col_mem {c : Collision} {H Q : ℕ} (h : c ∈ collisions H Q) :
    (X c.1 < H ∧ Y c.1 < Q ∧ Z c.1 < Q) ∧
    (X c.2 < H ∧ Y c.2 < Q ∧ Z c.2 < Q) ∧ F Q c.1 = F Q c.2 := by
  simpa only [collisions,mem_filter,mem_product,mem_box,and_assoc] using h

theorem col_eq {c : Collision} {Q : ℕ} (he : F Q c.1 = F Q c.2) :
    (X c.2 : ℤ)^4 - (X c.1 : ℤ)^4 =
      9*(dy c*(12*Q+2*(Y c.1:ℤ)+2*Y c.2+1) + dz c*((Z c.1:ℤ)+Z c.2+2)) := by
  unfold F at he
  unfold dy dz
  zify at he
  linear_combination -he

theorem col_residue {c : Collision} {Q : ℕ} (he : F Q c.1 = F Q c.2) :
    (X c.1)^4 ≡ (X c.2)^4 [MOD g c] := by
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [col_eq he]
  exact dvd_mul_of_dvd_right (dvd_add
    (dvd_mul_of_dvd_left (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))) _)
    (dvd_mul_of_dvd_left (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))) _)) _

theorem parallel {c b : Collision} {Q : ℕ} (he : F Q c.1 = F Q c.2) (hf : F Q b.1 = F Q b.2)
    (hx : X c.1 = X b.1) (hx' : X c.2 = X b.2) (hy : dy c = dy b) (hz : dz c = dz b) :
    dy c * (2*(Y c.1:ℤ) - 2*Y b.1) = -dz c * ((Z c.1:ℤ)-Z b.1) := by
  have e := col_eq he
  have f := col_eq hf
  rw [← hx,← hx',← hy,← hz] at f
  apply mul_left_cancel₀ (by decide : (18:ℤ) ≠ 0)
  unfold dy at hy
  unfold dz at hz
  linear_combination f - e + 18*dy c*hy + 9*dz c*hz

def U (c : Collision) := (dy c).natAbs / g c
def V (c : Collision) := (dz c).natAbs / g c

theorem gu (c : Collision) : g c * U c = (dy c).natAbs :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
theorem gv (c : Collision) : g c * V c = (dz c).natAbs :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem line_step {c b : Collision} (hg : 0 < g c)
    (e : dy c * (2*(Y c.1:ℤ) - 2*Y b.1) = -dz c * ((Z c.1:ℤ)-Z b.1)) :
    U c ∣ ((Z c.1:ℤ)-Z b.1).natAbs ∧ V c ∣ (2*(Y c.1:ℤ)-2*Y b.1).natAbs := by
  have hd := congrArg Int.natAbs e
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_neg,← gu,← gv,mul_assoc,mul_assoc] at hd
  have h := Nat.eq_of_mul_eq_mul_left hg hd
  have hc : (U c).Coprime (V c) := Nat.coprime_div_gcd_div_gcd hg
  exact ⟨hc.dvd_of_dvd_mul_left ⟨_,h.symm⟩,hc.symm.dvd_of_dvd_mul_left ⟨_,h⟩⟩

theorem equal_of_steps {p i j : ℕ} (hp : 0 < p) (h : i/p = j/p)
    (hd : p ∣ ((i:ℤ)-j).natAbs) : i = j := by
  have h₁ := Nat.div_mul_le_self i p
  have h₂ := Nat.div_mul_le_self j p
  have h₃ := Nat.lt_div_mul_add (a := i) hp
  have h₄ := Nat.lt_div_mul_add (a := j) hp
  rw [h] at h₁ h₃
  by_contra he
  have := Nat.le_of_dvd (by omega : 0 < ((i:ℤ)-j).natAbs) hd
  omega

def pack (u v z : ℕ) := v + (z/u)*(u+1)

theorem unpack {u v w i j : ℕ} (hv : v ≤ u) (hw : w ≤ u)
    (h : pack u v i = pack u w j) : v = w ∧ i/u = j/u := by
  have h₁ := congrArg (fun z => z%(u+1)) h
  simp only [pack,Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hv),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hw)] at h₁
  subst w
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.add_left_cancel h)⟩

theorem pack_bound {u v z Q : ℕ} (hv : v < Q) (hz : z < 2*Q) : pack u v z < 5*Q := by
  unfold pack
  rw [Nat.mul_succ]
  have := Nat.div_mul_le_self z u
  have := Nat.div_le_self z u
  omega

def lineCode (c : Collision) : Bool × Bool × Bool × ℕ × ℕ :=
  (decide (0 ≤ dy c), decide (0 ≤ dz c), decide (V c ≤ U c),
    if V c ≤ U c then (U c,pack (U c) (V c) (Z c.1))
    else (V c,pack (V c) (U c) (2*Y c.1)))

def lineSpace (T Q : ℕ) :=
  (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool) ×ˢ range T ×ˢ range (5*Q)

theorem diff_lt {H Q : ℕ} {c : Collision} (h : c ∈ collisions H Q) :
    (dy c).natAbs < Q ∧ (dz c).natAbs < Q := by
  obtain ⟨⟨_,h₁,h₂⟩,⟨_,h₃,h₄⟩,_⟩ := col_mem h
  unfold dy dz
  omega

theorem g_lt {H Q : ℕ} {c : Collision} (h : c ∈ collisions H Q) : g c < Q := by
  obtain ⟨h₁,h₂⟩ := diff_lt h
  by_cases hy : (dy c).natAbs = 0
  · simpa [g,hy] using h₂
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.gcd_dvd_left ..)) h₁

theorem line_mem {H Q T D : ℕ} {c : Collision} (h : c ∈ collisions H Q)
    (hd : D ≤ g c) (he : D*T = Q) : lineCode c ∈ lineSpace T Q := by
  obtain ⟨h₁,h₂⟩ := diff_lt h
  have hu : U c < T := by
    by_contra! hh
    have := Nat.mul_le_mul hd hh
    rw [gu,he] at this
    omega
  have hv : V c < T := by
    by_contra! hh
    have := Nat.mul_le_mul hd hh
    rw [gv,he] at this
    omega
  have hu' : U c < Q := lt_of_le_of_lt (Nat.div_le_self ..) h₁
  have hv' : V c < Q := lt_of_le_of_lt (Nat.div_le_self ..) h₂
  obtain ⟨⟨_,hy,hz⟩,_⟩ := col_mem h
  simp only [lineCode,lineSpace,mem_product,mem_univ,true_and]
  split
  · exact ⟨mem_range.mpr hu,mem_range.mpr (pack_bound hv' (by omega))⟩
  · exact ⟨mem_range.mpr hv,mem_range.mpr (pack_bound hu' (by omega))⟩

theorem decode {c b : Collision} (he : lineCode c = lineCode b) (hg : g c = g b)
    (hp : 0 < g c) :
    dy c = dy b ∧ dz c = dz b ∧
    ((0 < U c ∧ Z c.1/U c = Z b.1/U c) ∨
     (0 < V c ∧ 2*Y c.1/V c = 2*Y b.1/V c)) := by
  simp only [lineCode,Prod.mk.injEq,decide_eq_decide] at he
  obtain ⟨hy,hz,ht,he⟩ := he
  have sign : ∀ i j : ℤ, (0 ≤ i ↔ 0 ≤ j) → i.natAbs = j.natAbs → i = j :=
    fun i j h e => by omega
  have hd (hu : U c = U b) (hv : V c = V b) : dy c = dy b ∧ dz c = dz b :=
    ⟨sign _ _ hy (by rw [← gu,← gu,hg,hu]),sign _ _ hz (by rw [← gv,← gv,hg,hv])⟩
  by_cases h : V c ≤ U c
  · rw [if_pos h,if_pos (ht.mp h),Prod.mk.injEq] at he
    have hu := he.1
    have he' := he.2
    rw [← hu] at he'
    obtain ⟨hv,hz'⟩ := unpack h (hu.symm ▸ ht.mp h) he'
    have h0 : 0 < U c := by
      by_contra! h₀
      have h1 := gu c
      have h2 := gv c
      rw [show U c = 0 by omega,mul_zero] at h1
      rw [show V c = 0 by omega,mul_zero] at h2
      simp [g,← h1,← h2] at hp
    exact ⟨(hd hu hv).1,(hd hu hv).2,.inl ⟨h0,hz'⟩⟩
  · have h' : ¬ V b ≤ U b := mt ht.mpr h
    rw [if_neg h,if_neg h',Prod.mk.injEq] at he
    have hv := he.1
    have he' := he.2
    rw [← hv] at he'
    obtain ⟨hu,hy'⟩ := unpack (by omega : U c ≤ V c) (by omega : U b ≤ V c) he'
    exact ⟨(hd hu hv).1,(hd hu hv).2,.inr ⟨by omega,hy'⟩⟩

theorem line_injective {c b : Collision} {Q : ℕ}
    (he : F Q c.1 = F Q c.2) (hf : F Q b.1 = F Q b.2)
    (hx : X c.1 = X b.1) (hx' : X c.2 = X b.2)
    (hg : g c = g b) (hp : 0 < g c) (h : lineCode c = lineCode b) : c = b := by
  obtain ⟨hy,hz,ht⟩ := decode h hg hp
  have e := parallel he hf hx hx' hy hz
  obtain ⟨h₁,h₂⟩ := line_step hp e
  have eq : Y c.1 = Y b.1 ∧ Z c.1 = Z b.1 := by
    rcases ht with ⟨hu,ht⟩ | ⟨hv,ht⟩
    · have hz' := equal_of_steps hu ht h₁
      have hy' : dy c ≠ 0 := Int.natAbs_pos.mp (by rw [← gu]; exact Nat.mul_pos hp hu)
      rw [hz',sub_self,mul_zero,mul_eq_zero] at e
      have := e.resolve_left hy'
      omega
    · have hy' := equal_of_steps hv ht (by push_cast; exact h₂)
      have hz' : -dz c ≠ 0 := neg_ne_zero.mpr (Int.natAbs_pos.mp
        (by rw [← gv]; exact Nat.mul_pos hp hv))
      rw [show Y c.1 = Y b.1 by omega,sub_self,mul_zero,eq_comm,mul_eq_zero] at e
      have := e.resolve_left hz'
      omega
  unfold dy at hy
  unfold dz at hz
  exact Prod.ext (Prod.ext hx (Prod.ext eq.1 eq.2)) (Prod.ext hx'
    (Prod.ext (show Y c.2 = Y b.2 by omega) (show Z c.2 = Z b.2 by omega)))

theorem count_one {H Q T D d R L : ℕ} (hD : 0 < D) (hd : D ≤ d) (hL : 0 < L)
    (he : D*T = Q) (hh : R*L = H) (hpow : L^10 ≤ D)
    {s : Finset Collision} (hs : ∀ c ∈ s, c ∈ collisions H Q ∧ g c = d) :
    s.card ≤ (40*T*Q)*(4*R)*H := by
  rw [← card_range H]
  apply card_le_mul_card_image_of_maps_to (f := fun c => X c.2)
  · intro c hc
    exact mem_range.mpr (col_mem (hs c hc).1).2.1.1
  intro x' _
  have hr := roots (R := R) (c := x'^4) hL (hpow.trans hd)
  apply le_trans _ (Nat.mul_le_mul_left (40*T*Q) hr)
  apply card_le_mul_card_image_of_maps_to (f := fun c => X c.1)
  · intro c hc
    obtain ⟨hc,hx⟩ := mem_filter.mp hc
    obtain ⟨hm,hg⟩ := hs c hc
    have h := col_mem hm
    exact mem_filter.mpr ⟨mem_range.mpr (hh.symm ▸ h.1.1),by
      rw [← hx,← hg]; exact col_residue h.2.2⟩
  intro x _
  have hcard : (lineSpace T Q).card = 40*T*Q := by
    simp [lineSpace]
    ring
  rw [← hcard]
  apply card_le_card_of_injOn lineCode
  · intro c hc
    have h := hs c (mem_filter.mp (mem_filter.mp hc).1).1
    exact line_mem h.1 (h.2.symm ▸ hd) he
  · intro c hc b hb e
    obtain ⟨hc,hx⟩ := mem_filter.mp hc
    obtain ⟨hc,hx'⟩ := mem_filter.mp hc
    obtain ⟨hb,hz⟩ := mem_filter.mp hb
    obtain ⟨hb,hz'⟩ := mem_filter.mp hb
    obtain ⟨hm,hg⟩ := hs c hc
    obtain ⟨hn,hg'⟩ := hs b hb
    exact line_injective (col_mem hm).2.2 (col_mem hn).2.2 (hx.trans hz.symm)
      (hx'.trans hz'.symm) (hg.trans hg'.symm) (by omega) e

def block (H Q D : ℕ) := {c ∈ collisions H Q | D ≤ g c ∧ g c < D*1024}

theorem block_card {H Q T D R L : ℕ} (hD : 0 < D) (hL : 0 < L)
    (he : D*T = Q) (hh : R*L = H) (hpow : L^10 ≤ D) :
    (block H Q D).card ≤ 163840 * R * Q^2 * H := by
  have h : (block H Q D).card ≤ ((40*T*Q)*(4*R)*H) * (range (D*1024)).card := by
    apply card_le_mul_card_image_of_maps_to (f := g)
    · exact fun c hc => mem_range.mpr (mem_filter.mp hc).2.2
    intro d _
    by_cases hd : D ≤ d
    · apply count_one hD hd hL he hh hpow
      intro c hc
      exact ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩
    · have hem : {c ∈ block H Q D | g c = d} = ∅ := by
        ext c
        simp [block]
        omega
      simp [hem]
  rw [card_range] at h
  rw [← he] at h ⊢
  convert h using 1
  ring

theorem count_scale {h j : ℕ} (hj : j ≤ h) :
    (block (2^h) (2^(2*h)) (1024^j)).card ≤
      163840 * 2^(h-j) * (2^(2*h))^2 * 2^h := by
  have h₁ : (1024:ℕ)^j = 2^(10*j) := by rw [pow_mul]; rfl
  by_cases hj' : 10*j ≤ 2*h
  · refine block_card (T := 2^(2*h-10*j)) (L := 2^j) (by positivity) (by positivity) ?_
      (Nat.pow_sub_mul_pow 2 hj) ?_
    · rw [h₁,mul_comm,Nat.pow_sub_mul_pow _ hj']
    · rw [h₁,mul_comm 10,pow_mul]
  · have hem : block (2^h) (2^(2*h)) (1024^j) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨h,hg,_⟩ := mem_filter.mp hc
      exact (g_lt h).not_ge (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (le_of_lt (lt_of_not_ge hj'))) (h₁ ▸ hg))
    simp [hem]

theorem sum_scale (h : ℕ) : (∑ j ∈ range (h+1), 2^(h-j) : ℕ) ≤ 2*2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_succ]
    omega

theorem collision_bound (h : ℕ) :
    (collisions (2^h) (2^(2*h))).card ≤ 327681*(2^h)^6 := by
  let H : ℕ := 2^h
  let Q : ℕ := 2^(2*h)
  let b (j : ℕ) := block H Q (1024^j)
  have hq : Q = H^2 := by unfold Q H; rw [mul_comm,pow_mul]
  have hc : collisions H Q ⊆ ((box H Q).image (fun p => (p,p))) ∪
      ((range (h+1)).biUnion b) := by
    intro c hc
    rw [mem_union]
    by_cases hz : g c = 0
    · left
      obtain ⟨hy,hz⟩ := Nat.gcd_eq_zero_iff.mp hz
      rw [Int.natAbs_eq_zero] at hy hz
      have he := col_eq (col_mem hc).2.2
      rw [hy,hz,zero_mul,zero_mul,add_zero,mul_zero,sub_eq_zero] at he
      have hx : X c.2 = X c.1 := Nat.pow_left_injective (by decide : 4 ≠ 0) (by exact_mod_cast he)
      unfold dy at hy
      unfold dz at hz
      have h : c.1 = c.2 := Prod.ext hx.symm (Prod.ext (show Y c.1 = Y c.2 by omega)
        (show Z c.1 = Z c.2 by omega))
      exact mem_image.mpr ⟨c.1,(mem_product.mp (mem_filter.mp hc).1).1,Prod.ext rfl h⟩
    · right
      have hsm : Q ≤ 1024^(h+1) := by
        change 2^(2*h) ≤ _
        rw [pow_mul]
        exact le_trans (Nat.pow_le_pow_left (by decide : 2^2 ≤ 1024) h)
          (Nat.pow_le_pow_right (by decide) (by omega))
      refine mem_biUnion.mpr ⟨Nat.log 1024 (g c),
        mem_range.mpr (Nat.log_lt_of_lt_pow hz (lt_of_lt_of_le (g_lt hc) hsm)),?_⟩
      exact mem_filter.mpr ⟨hc,Nat.pow_log_le_self _ hz,by
        simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 1024) (g c)⟩
  have hdiag : ((box H Q).image (fun p => (p,p))).card ≤ H*Q^2 :=
    le_trans card_image_le (by simp [box,sq])
  have hb : ((range (h+1)).biUnion b).card ≤ 163840*(2*H)*Q^2*H := by
    apply le_trans card_biUnion_le
    apply le_trans (Finset.sum_le_sum (fun j hj => count_scale (Nat.le_of_lt_succ (mem_range.mp hj))))
    rw [← sum_mul,← sum_mul,← Finset.mul_sum]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_scale h)))
  apply le_trans (card_le_card hc)
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add hdiag hb)
  change H*Q^2 + 163840*(2*H)*Q^2*H ≤ 327681*H^6
  rw [hq]
  have hH : 1 ≤ H := by unfold H; exact Nat.one_le_pow _ _ (by decide)
  nlinarith [Nat.pow_le_pow_right hH (show 5 ≤ 6 by decide)]

def mass (H Q n : ℕ) := #{p ∈ box H Q | F Q p = n}

theorem mass_sum (H Q : ℕ) (A : Finset ℕ) (ha : ∀ p ∈ box H Q, F Q p ∈ A) :
    ∑ n ∈ A, mass H Q n = H*Q^2 := by
  unfold mass
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem ha]
  simp [box,sq]

theorem mass_sq (H Q : ℕ) (A : Finset ℕ) :
    ∑ n ∈ A, (mass H Q n)^2 ≤ (collisions H Q).card := by
  have h (n : ℕ) : (mass H Q n)^2 = #{c ∈ collisions H Q | F Q c.1 = n} := by
    rw [mass,sq,← card_product]
    congr 1
    ext c
    simp only [mem_product,mem_filter,collisions]
    grind
  simp_rw [h]
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem mass_le (H Q n : ℕ) : mass H Q n ≤ a n := by
  let s := {p ∈ box H Q | F Q p = n}
  let f (p : Pt) := (X p,6*(3*Q+Y p)+1)
  have hi : Set.InjOn f s := by
    intro p hp r hr e
    have hx : X p = X r := (Prod.mk.inj e).1
    have hy : 6*(3*Q+Y p)+1 = 6*(3*Q+Y r)+1 := (Prod.mk.inj e).2
    have hy' : Y p = Y r := by omega
    have eq := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
    unfold F at eq
    rw [hx,hy'] at eq
    have hz : (Z p+1)^2 = (Z r+1)^2 := by omega
    have hz' := Nat.pow_left_injective (by decide : 2 ≠ 0) hz
    exact Prod.ext hx (Prod.ext hy' (show Z p = Z r by omega))
  have hs : ↑(s.image f) ⊆ {p : ℕ × ℕ | P n p.1 p.2} := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    have he := (mem_filter.mp hr).2
    change P n (X r) (6*(3*Q+Y r)+1)
    refine ⟨by omega,3*(Z r+1),.inl ?_⟩
    have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (6*(3*Q+Y r)+1))
    unfold F at he
    nlinarith
  have h := Set.ncard_le_ncard hs (finitePairs n)
  rw [Set.ncard_coe_finset,card_image_of_injOn hi] at h
  exact h

theorem box_bound {H Q : ℕ} (hq : Q = H^2) {p : Pt} (hp : p ∈ box H Q) :
    H^4 ≤ F Q p ∧ F Q p < 400*H^4 := by
  obtain ⟨hx,hy,hz⟩ := mem_box.mp hp
  have h₁ : (3*Q)^2 ≤ (3*Q+Y p)^2 := Nat.pow_le_pow_left (by omega) _
  have h₂ : (3*Q+Y p)^2 ≤ (4*Q)^2 := Nat.pow_le_pow_left (by omega) _
  have h₃ : (Z p+1)^2 ≤ Q^2 := Nat.pow_le_pow_left (by omega) _
  have h₄ : (X p)^4 ≤ H^4 := Nat.pow_le_pow_left hx.le _
  have h₅ : H^4 = Q^2 := by rw [hq];ring
  have h₆ := Nat.le_self_pow (n := 2) (by decide) Q
  unfold F
  constructor <;> nlinarith [Nat.zero_le ((X p)^4),Nat.zero_le (Y p),Nat.zero_le ((Z p+1)^2)]

theorem density (h : ℕ) :
    (2^h)^4 ≤ 1310724 * #{n ∈ Ico ((2^h)^4) (400*(2^h)^4) | 2^h ≤ 800*a n} := by
  let H : ℕ := 2^h
  let Q : ℕ := 2^(2*h)
  let I := Ico (H^4) (400*H^4)
  let A := {n ∈ I | H ≤ 800*a n}
  let B := {n ∈ I | ¬H ≤ 800*a n}
  have hq : Q = H^2 := by unfold Q H; rw [mul_comm,pow_mul]
  have ht : ∑ n ∈ I, mass H Q n = H^5 := by
    rw [mass_sum H Q I (fun _ hp => mem_Ico.mpr (box_bound hq hp)),hq]
    ring
  have hb : 800*(∑ n ∈ B, mass H Q n) ≤ 400*H^5 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ B.card • H := sum_le_card_nsmul _ _ H fun n hn => by
        have := (mem_filter.mp hn).2
        have := mass_le H Q n
        omega
      _ = B.card * H := by simp
      _ ≤ 400*H^4*H := Nat.mul_le_mul_right _ (by
        apply (card_filter_le _ _).trans
        unfold I
        rw [Nat.card_Ico]
        omega)
      _ = _ := by ring
  have ha : H^5 ≤ 2*(∑ n ∈ A, mass H Q n) := by
    have he : (∑ n ∈ A, mass H Q n) + (∑ n ∈ B, mass H Q n) = H^5 :=
      (sum_filter_add_sum_filter_not I (fun n => H ≤ 800*a n) (mass H Q)).trans ht
    omega
  have hc : (∑ n ∈ A, mass H Q n)^2 ≤ A.card * (327681*H^6) := by
    refine le_trans ?_ (Nat.mul_le_mul_left A.card ((mass_sq H Q A).trans (collision_bound h)))
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) (mass H Q)
  change H^4 ≤ 1310724 * A.card
  have hH : 0 < H := by unfold H; positivity
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hH 6)
  calc
    _ = (H^5)^2 := by ring
    _ ≤ (2*(∑ n ∈ A, mass H Q n))^2 := Nat.pow_le_pow_left ha _
    _ = 4*(∑ n ∈ A, mass H Q n)^2 := by ring
    _ ≤ 4*(A.card * (327681*H^6)) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

end Count
#print axioms Count.density
