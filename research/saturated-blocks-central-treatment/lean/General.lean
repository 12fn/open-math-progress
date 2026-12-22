import Fold
import Optimal

noncomputable section
open Finset
namespace Centre
variable {b k v : ℕ} {ρ : ℕ → ℝ} {D S : Layout b k v} {L : ℝ}

/-- Sorting only needs nonnegative entries on the unmatched suffix.
The free squared norm may decrease if the new anchor was already smaller. -/
lemma moveLeftWeak (hρ : Antitone ρ) (s c : Fin k) (hc : 2*c.val < k) (hs : s ≤ c)
    (z : Fin k → ℝ) (hn : z c ≤ 0) (hp : ∀ i, c < i → 0 ≤ z i) :
    ∃ w : Fin k → ℝ, (∑ i, w i) = ∑ i, z i ∧
      Free s w ≤ Free c z ∧ Q ρ z ≤ Q ρ w := by
  let m : Fin k := ⟨s.val+c.val, by omega⟩
  have sm : s ≤ m := by show s.val ≤ s.val+c.val; omega
  have f : mir m s = c := by
    rw [mir, if_pos sm]; ext; simp [m]
  have a : sortAt m z s ≤ z c := by
    rw [(sorted m z s (by rwa [f])).1,f]
    exact min_le_right _ _
  refine ⟨sortAt m z, sort_sum m z id, ?_, sortQ hρ m z ?_⟩
  · unfold Free
    rw [sort_sum m z (fun x => x^2)]
    linarith only [mul_nonneg (sub_nonneg.mpr a)
      (sub_nonneg.mpr (show sortAt m z s ≤ -z c by linarith only [a,hn]))]
  · intro j hj
    apply hp
    change s.val+c.val < j.val at hj
    omega

lemma moveWeak (hρ : Antitone ρ) (s c : Fin k) (hc : LowerMiddle c)
    (z : Fin k → ℝ) (hn : z c ≤ 0) (hp : ∀ i, c < i → 0 ≤ z i) :
    ∃ w : Fin k → ℝ, (∑ i, w i) = ∑ i, z i ∧
      Free s w ≤ Free c z ∧ Q ρ z ≤ Q ρ w := by
  rcases le_or_gt s c with h|h
  · exact moveLeftWeak hρ s c hc.2 h z hn hp
  have g : s.rev ≤ c := by
    have t := hc.1.1
    rw [Fin.le_def,Fin.val_rev]; omega
  obtain ⟨w,hw,hf,hq⟩ := moveLeftWeak hρ s.rev c hc.2 g z hn hp
  refine ⟨fun i => w i.rev, (revSum w).trans hw, ?_, ?_⟩
  · simpa using (revFree s.rev w).le.trans hf
  · rwa [revQ]

/-- The comparison works for any move toward the left end from
a plot in the left half, including the left centre. -/
theorem transportOutward (hρ : Antitone ρ) (hp : BlockPSD ρ k)
    (s c : Fin k) (hc : 2*c.val < k) (hs : s ≤ c) (z : Fin k → ℝ) (hz : ∑ i, z i = 0) :
    ∃ x : Fin k → ℝ, (∑ i, x i) = 0 ∧ Free s x ≤ Free c z ∧ Q ρ z ≤ Q ρ x := by
  obtain ⟨w,hw,hn,ha,hf,hq⟩ := foldStep hρ hp c hc z hz
  obtain ⟨x,hx,fx,qx⟩ := moveLeftWeak hρ s c hc hs w hn ha
  exact ⟨x,hx.trans hw,fx.trans hf.le,hq.trans qx⟩

theorem transportLower (hρ : Antitone ρ) (hp : BlockPSD ρ k)
    (s c : Fin k) (hc : LowerMiddle c) (z : Fin k → ℝ) (hz : ∑ i, z i = 0) :
    ∃ x : Fin k → ℝ, (∑ i, x i) = 0 ∧ Free s x ≤ Free c z ∧ Q ρ z ≤ Q ρ x := by
  obtain ⟨w,hw,hn,ha,hf,hq⟩ := foldStep hρ hp c hc.2 z hz
  obtain ⟨x,hx,fx,qx⟩ := moveWeak hρ s c hc w hn ha
  exact ⟨x,hx.trans hw,fx.trans hf.le,hq.trans qx⟩

theorem transportCentre (hρ : Antitone ρ) (hp : BlockPSD ρ k)
    (s c : Fin k) (hc : Middle c) (z : Fin k → ℝ) (hz : ∑ i, z i = 0) :
    ∃ x : Fin k → ℝ, (∑ i, x i) = 0 ∧ Free s x ≤ Free c z ∧ Q ρ z ≤ Q ρ x := by
  by_cases h : 2*c.val < k
  · exact transportLower hρ hp s c ⟨hc,h⟩ z hz
  have hrev : LowerMiddle c.rev := by
    unfold LowerMiddle Middle; rw [Fin.val_rev]; unfold Middle at hc; omega
  have e := transportLower hρ hp s c.rev hrev (fun i => z i.rev) ((revSum z).trans hz)
  rw [revFree,revQ] at e
  exact e

lemma scaleQ (ρ : ℕ → ℝ) (x : Fin k → ℝ) (a : ℝ) :
    Q ρ (fun i => a * x i) = a^2 * Q ρ x := by
  unfold Q
  simp only [mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  ring

lemma scaleFree (s : Fin k) (x : Fin k → ℝ) (a : ℝ) :
    Free s (fun i => a * x i) = a^2 * Free s x := by
  unfold Free
  simp only [mul_pow, ← mul_sum, mul_sub]

lemma cancelScalars (x y : ℝ) :
    ∃ a b : ℝ, a*x = b*y ∧ 0 < a^2 + b^2 := by
  by_cases hx : x = 0
  · exact ⟨1,0,by simp [hx],by norm_num⟩
  exact ⟨y,x,mul_comm .., add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx)⟩

/-- Arbitrary independently chosen block vectors can be scaled to cancel
the shared label. No nonvanishing condition on the two anchors is needed. -/
lemma linkedBound (hd : Saturated D) (h : Bound D ρ L)
    {p q : Fin b} {s t : Fin k} (hp : p ≠ q) (e : D p s = D q t)
    (x y : Fin k → ℝ) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    Q ρ x ≤ L * Free s x ∨ Q ρ y ≤ L * Free t y := by
  obtain ⟨a,d,he,hpos⟩ := cancelScalars (x s) (y t)
  have hx' : ∑ i, a * x i = 0 := by rw [← mul_sum,hx,mul_zero]
  have hy' : ∑ i, d * y i = 0 := by rw [← mul_sum,hy,mul_zero]
  have u := h _ (pairBal p q hx' hy')
  rw [pairQ hp, pairNorm hd hp e _ _ he, scaleQ, scaleQ, scaleFree, scaleFree] at u
  by_contra! hbad
  have gx := sub_pos.mpr hbad.1
  have gy := sub_pos.mpr hbad.2
  rcases eq_or_ne a 0 with ha|ha
  · rw [ha] at hpos u
    have hd' : 0 < d^2 := by linarith only [hpos]
    linarith only [u,mul_pos hd' gy]
  · linarith only [u,mul_pos (sq_pos_of_ne_zero ha) gx,
      mul_nonneg (sq_nonneg d) gy.le]

theorem generalBound (hd : Saturated D) (hb : 2 ≤ b) (hρ : Antitone ρ)
    (hp : BlockPSD ρ k) (hL : 0 ≤ L) (h : Bound D ρ L)
    {c : Fin k} (hc : Middle c) (z : Fin k → ℝ) (hz : ∑ i, z i = 0) :
    Q ρ z ≤ L * Free c z := by
  obtain ⟨p,q,s,t,hpq,e⟩ := linked hd hb
  obtain ⟨x,hx,fx,qx⟩ := transportCentre hρ hp s c hc z hz
  obtain ⟨y,hy,fy,qy⟩ := transportCentre hρ hp t c hc z hz
  rcases linkedBound hd h hpq e x y hx hy with a|a
  · exact qx.trans (a.trans (mul_le_mul_of_nonneg_left fx hL))
  · exact qy.trans (a.trans (mul_le_mul_of_nonneg_left fy hL))

theorem jin_morgan (hb : 2 ≤ b) (size : b*k+1 = b+v)
    (hρ : Antitone ρ) (hp : BlockPSD ρ k)
    {c : Fin b → Fin k} {u : Fin v} (hs : Star S c u) (hc : ∀ p, Middle (c p)) :
    EOptimal S ρ := by
  refine ⟨starSat hs size, ?_⟩
  intro D hd L hL h x hx
  calc
    _ ≤ ∑ p, L * Free (c p) (x p) :=
      sum_le_sum fun p _ => generalBound hd hb hρ hp hL h (hc p) _ (hx p)
    _ ≤ _ := by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (starNorm hs x) hL

theorem exists_jin_morgan (hb : 2 ≤ b) (hk : 2 ≤ k) (size : b*k+1 = b+v)
    (hρ : Antitone ρ) (hp : BlockPSD ρ k) :
    ∃ (S : Layout b k v) (c : Fin b → Fin k) (u : Fin v),
      Star S c u ∧ (∀ p, Middle (c p)) ∧ EOptimal S ρ := by
  let c : Fin b → Fin k := fun _ => ⟨(k-1)/2, by omega⟩
  have hc : ∀ p, Middle (c p) := by intro p; unfold Middle c; simp only; omega
  obtain ⟨S,u,hs⟩ := starExists hk size c
  exact ⟨S,c,u,hs,hc,jin_morgan hb size hρ hp hs hc⟩

#print axioms Centre.transportOutward
#print axioms Centre.transportCentre
#print axioms Centre.jin_morgan
#print axioms Centre.exists_jin_morgan
end Centre
