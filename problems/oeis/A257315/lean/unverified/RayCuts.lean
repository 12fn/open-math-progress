import AllCuts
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

lemma PureEdge.widen (h : PureEdge A Y p q) (hy : Y ≤ R₁) : PureEdge A R₁ p q :=
  ⟨h.source,h.target,h.ne,h.product,h.lo,h.hi.trans hy,h.dst,h.top.trans hy,h.test⟩

lemma ChargePath.cut (h : ChargePath Q T) (h0 : Q 0 ≤ A)
    (hr : PureRegion k b A X Y R₁) (w : Ramp joint F B) (hb : B ≤ A)
    (hx : X ≤ V) (hv : F V ≤ U) (hu : F U ≤ Z) (hy : F Z ≤ Y) :
    ∃ i, CleanPair A R₁ V U (F U) (Q i) (Q (i+1)) (Q (i+2)) ∧
      ∀ j > i, U < Q j := by
  have hav := hr.lo.trans hx
  have hvu := (w.grows V).trans hv
  have hau := hav.trans hvu
  have haz := hau.trans ((w.grows U).trans hu)
  obtain ⟨i,hi,hgt⟩ := last_small h.inj (h0.trans hau)
  have hq := ((h.leave i).step w (hb.trans hau) hi).1
  have hlo : V < Q i := lt_of_not_ge fun hle =>
    (hgt (i+1) (by omega)).not_ge (((h.leave i).step w (hb.trans hav) hle).1.trans hv)
  have he := ((h.leave i).clean w (hb.trans hau) hi hr (hx.trans_lt hlo)
    (hu.trans ((w.grows Z).trans hy))).2
  have hf := ((h.leave (i+1)).clean w (hb.trans haz) (hq.trans hu) hr
    ((hx.trans hvu).trans_lt (hgt _ (by omega))) hy).2
  exact ⟨i,⟨he.widen hr.hi,hf.widen hr.hi,h.inj.ne (by omega),hlo,hi,
    hgt _ (by omega),hq⟩,hgt⟩

lemma CleanPair.direct (h : CleanPair A R₁ V U W q r s) :
    DirectSet A R₁ V U W 1 := by
  exact ⟨{0},fun _ => q,fun _ => r,fun _ => s,by simp,fun _ _ => h,by simp⟩

def OneCut (k : ℕ) :=
  ∃ b ≥ 3, ∀ n D : ℕ, ∃ m ≥ n, ∃ A ≥ D, ∃ L Z R₁ F,
    CutBand k 0 b m n A L Z R₁ 1 F ∧
    ∀ Q T, ChargePath Q T → Q 0 ≤ A →
      ∀ V ≥ L, ∀ U ≥ F V, F U ≤ Z →
        ∃ i, CleanPair A R₁ V U (F U) (Q i) (Q (i+1)) (Q (i+2)) ∧
          ∀ j > i, U < Q j

#print axioms ChargePath.cut

lemma RareFalls.one (hf : RareFalls k) (hs : SlowJoint) (hk : 4 ≤ k)
    (hnp : ¬Perm) : OneCut k := by
  obtain ⟨b,hb,hr⟩ := hf.regions hs hk
  obtain ⟨Q,T,hQ⟩ := final_ray hnp
  refine ⟨3*b,by omega,fun n D => ?_⟩
  let m := 3*b+n+(2^n-1)*(3*b)
  have hm : 3*b ≤ m ∧ n ≤ m ∧ (2^n-1)*(3*b) ≤ m := by unfold m; omega
  obtain ⟨G,F,B,w,o⟩ := hs.outer (by omega : 3 ≤ m)
  obtain ⟨J₁,o'⟩ := make_outer o.upper (by omega : 3 ≤ 3*b) hm.1
  obtain ⟨A,X,Y,R₁,_,_,ha,_,hreg,_,_⟩ := hr 1 (max D (max B (Q 0)))
  have hb' : B ≤ A := by omega
  have hpos := hreg.base.trans hreg.lo
  have hspace : J₁ (J₁ X) ≤ Y :=
    hreg.room (F := J₁) (n := 2) (by omega : 1 ≤ 3*b) hb (by norm_num) o'.upper
  have hy := (o'.larger (J₁ X)).trans hspace
  have hstep := o'.fit (by omega : 1 ≤ X) o.upper (by omega) hm.2.2
  refine ⟨m,hm.2.1,A,by omega,X,J₁ X,R₁,F,
    ⟨hreg.base,hreg.lo,o'.lower X,((w.grows _).trans hy).trans hreg.hi,
    hreg.narrow,o.le,fun _ => ⟨o.upper _,o.lower _⟩,hstep,?_⟩,?_⟩
  · intro V hv U hu hu'
    obtain ⟨i,hp,_⟩ := hQ.path.cut (by omega) hreg w hb' hv hu hu' hy
    exact Or.inl hp.direct
  exact fun _ _ h h0 _ hv _ hu hu' => h.cut h0 hreg w hb' hv hu hu' hy

theorem cut_alternative (hnp : ¬Perm) :
    ControlFailure ∨ ∀ k ≥ 4, (OneCut k ∧ ThreeRays k) ∨ ∀ d, GradedCuts k d := by
  by_cases hs : SlowJoint
  · refine Or.inr fun k hk => ?_
    by_cases h : RareFalls k
    · exact Or.inl ⟨h.one hs hk hnp,(h.common hs hk hnp).three hnp⟩
    exact Or.inr (hs.graded hk h)
  exact Or.inl (high_of_fast hnp hs)

#print axioms cut_alternative
