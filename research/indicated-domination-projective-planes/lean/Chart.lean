import Grid
open Finset
namespace Indicated

def Rule (q : ℕ) : Prop := ∀ x s b r y : Fin q,
    (x.val = 0 → y = b) → (s.val = 0 → y = b) →
    (x.val ≠ 0 → s.val ≠ 0 → y ≠ b) →
    (x.val ≠ 0 → s.val ≠ 0 → r.val ≠ 0) →
    (x.val = 1 → r = s) →
    (x.val ≠ 1 → s.val ≠ 0 → r ≠ s) →
    (b.val = 0 → y = r) → (b.val ≠ 0 → y ≠ r) →
    (x.val ≠ 0 → s.val ≠ 0 → ∀ c : Fin q, c ≠ b → c.val ≠ 0 → ∃ u : Fin q, u ≠ y ∧ u ≠ c ∧ u ≠ r) →
    y.val = (s.val*x.val+b.val)%q

def Separates (q : ℕ) : Prop :=
  (∀ i j : Idx q, (∀ k, onBoard i k = onBoard j k) → i = j) ∧
  (∀ i j : Idx q, (∀ k, onBoard k i = onBoard k j) → i = j)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
lemma small_data {q : ℕ} (sm : q = 2 ∨ q = 3) : Rule q ∧ Separates q := by
  rcases sm with rfl|rfl <;> unfold Rule Separates <;> decide +kernel

namespace Plane
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {q : ℕ} {D : Plane A B q}

lemma join_exists {a b : A} (hne : a ≠ b) : ∃ l, a ∈ D.line l ∧ b ∈ D.line l := by
  obtain ⟨l,ha,hb⟩ := D.dual.meet_exists hne
  exact ⟨l,(D.inc _ _).mp ha,(D.inc _ _).mp hb⟩

lemma unique_line {a b : A} (hne : a ≠ b) {l m : B}
    (ha : a ∈ D.line l) (hb : b ∈ D.line l) (ha' : a ∈ D.line m) (hb' : b ∈ D.line m) :
    l = m := by
  by_contra h
  exact hne (D.onepoint h ha ha' hb hb')

lemma chart_of_rel (sep : Separates q) (p : Idx q → A) (l : Idx q → B)
    (rel : ∀ i j, p i ∈ D.line (l j) ↔ onBoard i j = true) : Nonempty D.Chart := by
  refine ⟨⟨p,l,?_,?_,rel⟩⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j e => sep.1 i j (fun k => ?_),by rw [card_idx,D.points]⟩
    apply Bool.eq_iff_iff.mpr
    rw [← rel, ← rel, e]
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j e => sep.2 i j (fun k => ?_),by rw [card_idx,D.lines]⟩
    apply Bool.eq_iff_iff.mpr
    rw [← rel, ← rel, e]

namespace Grid
variable (G : D.Grid) (z o : Fin q)

/-- Lines through the grid origin label the remaining directions. -/
lemma directions (ne : z ≠ o) :
    ∃ I : Fin q → A, I z = G.H ∧ Function.Injective I ∧
    ∀ s, I s ∈ D.line G.T ∧ I s ≠ G.V ∧
    ∃ l, I s ∈ D.line l ∧ G.P z z ∈ D.line l ∧ G.P o s ∈ D.line l := by
  have diff (s : Fin q) : G.P z z ≠ G.P o s := by
    intro h
    exact ne ((G.col z z o).mp (by rw [h]; exact G.pc o s))
  choose L h0 h1 using fun s => join_exists (D := D) (diff s)
  have lt (s) : L s ≠ G.T := fun e => G.off z z (e ▸ h0 s)
  choose I il it using fun s => D.meet_exists (lt s)
  have lv (s) : G.V ∉ D.line (L s) := by
    intro hv
    have e : L s = G.C z := unique_line (D := D)
      (show G.P z z ≠ G.V from fun e => G.off z z (e ▸ G.vT)) (h0 s) hv (G.pc z z) (G.vc z)
    exact ne ((G.col o s z).mp (e ▸ h1 s)).symm
  have iv (s) : I s ≠ G.V := fun e => lv s (e ▸ il s)
  have iz : I z = G.H := by
    have e : L z = G.R z := unique_line (D := D) (diff z) (h0 z) (h1 z) (G.pr z z) (G.pr o z)
    exact D.onepoint (lt z) (il z) (it z) (e ▸ G.hr z) G.hT
  refine ⟨I,iz,?_,fun s => ⟨it s,iv s,L s,il s,h0 s,h1 s⟩⟩
  intro s t e
  have eq : L s = L t := unique_line (D := D)
    (show G.P z z ≠ I s from fun h => G.off z z (h ▸ it s)) (h0 s) (il s) (h0 t) (e ▸ il t)
  have nc : L s ≠ G.C o := fun h => lv s (h ▸ G.vc o)
  have h := D.onepoint nc (h1 s) (G.pc o s) (eq ▸ h1 t) (G.pc o t)
  exact (G.row o s t).mp (by rw [h]; exact G.pr o t)

end Grid

lemma small_chart (D : Plane A B q) (sm : q = 2 ∨ q = 3) : Nonempty D.Chart := by
  have hq : 2 ≤ q := by omega
  let z : Fin q := ⟨0,by omega⟩
  let o : Fin q := ⟨1,by omega⟩
  have zo : z ≠ o := by simp [z,o]
  obtain ⟨rule,sep⟩ := small_data sm
  obtain ⟨G⟩ := D.grid_exists hq
  obtain ⟨I,iz,ii,hd⟩ := G.directions z o zo
  have it (s) := (hd s).1
  have iv (s) := (hd s).2.1
  have diff (s b) : G.P z b ≠ I s := fun e => G.off z b (e ▸ it s)
  choose L lp li using fun s b => join_exists (D := D) (diff s b)
  have lt (s b) : L s b ≠ G.T := fun e => G.off z b (e ▸ lp s b)
  have lc (s b x) : L s b ≠ G.C x := by
    intro e
    exact iv s (D.onepoint (lt s b) (li s b) (it s) (e ▸ G.vc x) G.vT)
  have pix (x s b : Fin q) : ∃ y, G.P x y ∈ D.line (L s b) := by
    obtain ⟨a,ha,hc⟩ := D.meet_exists (lc s b x)
    have off : a ∉ D.line G.T := by
      intro h
      exact iv s ((D.onepoint (lt s b) (li s b) (it s) ha h).trans
        (D.onepoint (G.ct x) hc h (G.vc x) G.vT))
    obtain ⟨y,hy⟩ := G.fill x hc off
    exact ⟨y,hy ▸ ha⟩
  choose F hf using pix
  have val (x s b y) : G.P x y ∈ D.line (L s b) ↔ y = F x s b := by
    refine ⟨fun h => ?_,fun e => e ▸ hf x s b⟩
    have he := D.onepoint (lc s b x) h (G.pc x y) (hf x s b) (G.pc x _)
    exact (G.row x y _).mp (by rw [he]; exact G.pr x _)
  have start (s b) : F z s b = b := ((val z s b b).mp (lp s b)).symm
  have horiz (x b) : F x z b = b := by
    have e := unique_line (D := D) (diff z b) (lp z b) (li z b) (G.pr z b) (iz ▸ G.hr b)
    exact (G.row x _ b).mp (e ▸ hf x z b)
  have norm (s) : F o s z = s := by
    obtain ⟨l,hi,hp,ho⟩ := (hd s).2.2
    have e := unique_line (D := D) (diff s z) hp hi (lp s z) (li s z)
    exact ((val o s z s).mp (e ▸ ho)).symm
  have der (x s b) (xs : x ≠ z) (ss : s ≠ z) : F x s b ≠ b := by
    intro e
    have neq : G.P x b ≠ G.P z b := fun h =>
      xs ((G.col x b z).mp (by rw [h]; exact G.pc z b))
    have eq := unique_line (D := D) neq ((val x s b b).mpr e.symm) (lp s b)
      (G.pr x b) (G.pr z b)
    exact ss (ii ((D.onepoint (lt s b) (li s b) (it s) (eq ▸ G.hr b) G.hT).trans iz.symm))
  have inj (x s) : Function.Injective (F x s) := by
    intro b c e
    have neq : G.P x (F x s b) ≠ I s := fun h => G.off x _ (h ▸ it s)
    have eq := unique_line (D := D) neq (hf x s b) (li s b)
      ((val x s c _).mpr e) (li s c)
    exact ((val z s c b).mp (eq ▸ lp s b)).trans (start s c)
  have away (x s) (xo : x ≠ o) (ss : s ≠ z) : F x s z ≠ s := by
    intro e
    have neq : G.P x s ≠ G.P o s := fun h =>
      xo ((G.col x s o).mp (by rw [h]; exact G.pc o s))
    have eq := unique_line (D := D) neq ((val x s z s).mpr e.symm)
      ((val o s z s).mpr (norm s).symm) (G.pr x s) (G.pr o s)
    exact ss (ii ((D.onepoint (lt s z) (li s z) (it s) (eq ▸ G.hr s) G.hT).trans iz.symm))
  have nz (i : Fin q) (h : i.val ≠ 0) : i ≠ z := fun e => h (congrArg Fin.val e)
  have form (x s b) : (F x s b).val = (s.val*x.val+b.val)%q := by
    apply rule x s b (F x s z) (F x s b)
    · intro h; rw [show x = z from Fin.ext h]; exact start s b
    · intro h; rw [show s = z from Fin.ext h]; exact horiz x b
    · exact fun hx hs => der x s b (nz x hx) (nz s hs)
    · exact fun hx hs he => der x s z (nz x hx) (nz s hs) (Fin.ext he)
    · intro h; rw [show x = o from Fin.ext h]; exact norm s
    · exact fun hx hs => away x s (fun e => hx (congrArg Fin.val e)) (nz s hs)
    · intro h; rw [show b = z from Fin.ext h]
    · exact fun hb => (inj x s).ne (nz b hb)
    · exact fun hx hs c hcb hc => ⟨F x s c,(inj x s).ne hcb,der x s c (nz x hx) (nz s hs),
        (inj x s).ne (nz c hc)⟩
  let p : Idx q → A
    | none => G.V
    | some (s,none) => I s
    | some (x,some y) => G.P x y
  let l : Idx q → B
    | none => G.T
    | some (x,none) => G.C x
    | some (s,some b) => L s b
  apply chart_of_rel sep p l
  rintro (_|⟨i,_|y⟩) (_|⟨j,_|b⟩)
  · simpa [p,l,onBoard] using G.vT
  · simpa [p,l,onBoard] using G.vc j
  · simp [p,l,onBoard]
    exact fun h => iv j (D.onepoint (lt j b) (li j b) (it j) h G.vT)
  · simpa [p,l,onBoard] using it i
  · simp [p,l,onBoard]
    exact fun h => iv i (D.onepoint (G.ct j) h (it i) (G.vc j) G.vT)
  · simp [p,l,onBoard,← Fin.ext_iff]
    exact ⟨fun h => ii (D.onepoint (lt j b) h (it i) (li j b) (it j)),fun e => e ▸ li j b⟩
  · simpa [p,l,onBoard] using G.off i y
  · simp [p,l,onBoard,G.col,Fin.ext_iff]
  · simp [p,l,onBoard,val,Fin.ext_iff,form]
end Plane
end Indicated
