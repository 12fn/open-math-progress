import ProductClean
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

lemma ProductRegion.find_set (h : ProductRegion A X Y R₁ E) (he : 2*E.card < K)
    (hv : ProductWindow H₁ B X Y Z) (hc : K ≤ S.card)
    (hs : ∀ i ∈ S, Sweep X Y (t₁ i) (t₂ i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → t₂ i < t₁ j) :
    ProductSet A X Y R₁ Z K := by
  choose! g hg using fun i hi => hv.hit (hs i hi)
  have hlt i (hi : i ∈ S) j (hj : j ∈ S) (hij : i < j) : g i < g j :=
    ((hg i hi).hi.trans (hd i hi j hj hij)).trans (by have := (hg j hj).lo; omega)
  have hin : Set.InjOn g S := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hh|hh|hh
    · exact ((hlt i hi j hj hh).ne he).elim
    · exact hh
    exact ((hlt j hj i hi hh).ne he.symm).elim
  apply product_count h he hv (S := S.image g) (by rwa [Finset.card_image_of_injOn hin])
  intro k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  exact ⟨_,_,hs i hi,hg i hi⟩

lemma SweepBand.product_set (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ U, F U ^ e ≤ U^(e+1)) (hv : ProductWindow H₁ B X Y Z) :
    ProductSet A X Y R₁ Z K := by
  obtain ⟨S,hs,t₁,t₂,f,hr⟩ := h.rows w hv.ramp hv.start (n := 0) (by simpa using (h.ax w).2.2.1)
  exact (h.region_data w he hp).find_set h.few hv hs (t₁ := t₁) (t₂ := t₂)
    (fun i hi => (hr.row i hi).toSweep) hr.sep

lemma Ramp.a_sweep (w : Ramp joint F C) (hx : C ≤ X) (hy : X ≤ Y) :
    ∃ t u, Sweep X Y t u := by
  obtain ⟨N,hN⟩ := w.escapes Y
  have hh : ∃ j ≥ 2, Y < joint j := ⟨N+2,by omega,hN _ (by omega)⟩
  let u := Nat.find hh
  obtain ⟨hu,hgt⟩ := (show 2 ≤ u ∧ Y < joint u from Nat.find_spec hh)
  have hlow := w.initial.trans hx
  have hu' : 2 < u := hu.lt_of_ne (by intro he; rw [← he] at hgt; omega)
  obtain ⟨t,ht,htu,hl,hm⟩ := final_before (P := fun i => joint i ≤ X) hlow hu'
  exact ⟨t,u,ht,htu,hl,hgt,fun j hj hj' =>
    ⟨lt_of_not_ge (hm _ hj hj'),le_of_not_gt (fun h => hj'.not_ge
      (Nat.find_min' hh (show 2 ≤ j ∧ Y < joint j from ⟨by omega,h⟩)))⟩⟩

lemma Entire.simple_step (h : Entire A X Y R₁)
    (w : Ramp joint F C) (hx : C ≤ X) (hxy : X ≤ Y) (hr : F Y ≤ R₁)
    (s : Sweep X Y t u) (hi : t < i) (hi' : i < u) :
    SimpleStep A R₁ i := by
  have ht := s.start
  have hj := joint_spec (by omega : 2 ≤ i)
  obtain ⟨hlo,hup⟩ := s.mid i hi hi'
  obtain ⟨c,hev⟩ := hj.2.2.2
  have h2 := (a_odd_and_ge_35 (Nat.le_succ_of_le hj.1)).2
  by_cases hc1 : c = 1
  · exact Or.inl (by rwa [hc1,mul_one] at hev)
  have hc2 : 2 ≤ c := by
    by_contra! hlt
    rw [show c = 0 by omega,mul_zero] at hev
    change 35 ≤ a (i+1) at h2
    omega
  have hle := w.bound Y (by omega) i hj.1 _ hj.2.1 hj.2.2.1 hup
  rw [hev] at hle
  have hcr := (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hle)).trans hr
  have hh := h _ hj.2.1 hlo hup c hc2 hcr ⟨i+1,by omega,hev⟩
  exact Or.inr ⟨c,hh.1,hcr,hh.2,hev⟩
#print axioms SweepBand.product_set
#print axioms Entire.simple_step

lemma Entire.product_set (h : Entire A X Y R₁) (w : Ramp joint F C)
    (ha : C ≤ A) (hx : A ≤ X) (hxy : X ≤ Y) (hr : F Y ≤ R₁)
    (hv : ProductWindow H₁ B X Y Z) : ProductSet A X Y R₁ Z 1 := by
  have hreg : ProductRegion A X Y R₁ ∅ :=
    ⟨⟨w.low.trans ha,hx,hxy,(w.grows _).trans hr⟩,by simp,
      fun {_ _ _} => h.simple_step w (ha.trans hx) hxy hr,
      fun {p} hp hp' hpr _ => h p hpr hp hp'⟩
  obtain ⟨t,u,hs⟩ := w.a_sweep (ha.trans hx) hxy
  obtain ⟨i,hi⟩ := hv.hit hs
  exact product_count hreg (by simp) hv (S := {i}) (by simp)
    (by simpa using (show ∃ t u, Sweep X Y t u ∧ ProductCross t u Z i from ⟨_,_,hs,hi⟩))

def ProductChoice (A X Y R₁ K : ℕ) :=
  ∀ (H : ℕ → ℕ) (B Z : ℕ), ProductWindow H B X Y Z → ProductSet A X Y R₁ Z K

lemma Ramp.product_choice (w : Ramp joint F C) (o : Outer H₂ F e) (he : 1 ≤ e)
    (ha : C^4 ≤ A) (hr : (F^[8] A)^4 ≤ A^5)
    (hmin : ∀ V ≥ A, Nat.card (Falls joint F A) ≤ Nat.card (Falls joint F V)) :
    ∃ X ≥ A, X ≤ F X ∧ F X ≤ F^[8] A ∧
      ProductChoice A X (F X) (F^[8] A) (max 1 (Nat.card (Falls joint F A))) := by
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans ha
  rcases Nat.eq_zero_or_pos (Nat.card (Falls joint F A)) with hk|hk
  · have hg : A ≤ F (F A) := (w.grows A).trans (w.grows _)
    have hl : F (F (F (F A))) ≤ F^[8] A := o.iter (by decide : 4 ≤ 8)
    have ht := w.bad_bound hca hr hg (F (F (F A)))
    have hem : Entire A (F (F A)) (F (F (F A))) (F^[8] A) := by
      apply w.entire he o.upper ha hr le_rfl
      intro p hp hb hpr hs
      have hh := Finset.card_pos.mpr (show (badPrimes F A (F (F A)) (F (F (F A))) (F^[8] A)).Nonempty from
        ⟨p,mem_badPrimes.mpr ⟨hp,hb,hpr,hs⟩⟩)
      omega
    rw [hk,show max 1 0 = 1 by decide]
    exact ⟨_,hg,w.grows _,(w.grows _).trans hl,fun _ _ _ hv =>
      hem.product_set w hca hg (w.grows _) hl hv⟩
  obtain ⟨X,Y,h⟩ := w.five o ha hr rfl hk hmin
  obtain ⟨_,hax,hxy,hy⟩ := h.ax w
  rw [max_eq_right hk]
  exact ⟨X,hax,w.grows _,h.upper.le.trans hy,fun _ _ _ hv =>
    by rw [h.upper] at hv ⊢; exact h.product_set w he o.upper hv⟩
#print axioms Ramp.product_choice
