import Layout

namespace Subtraction

/-- The ordinary unary losing-position recurrence, starting at zero. -/
def Play (n : ℕ) (P : ℕ → Prop) :=
  ∀ h, P h ↔ ∀ s ∈ rules n, ∀ k, k+s = h → ¬P k

def cell (P : ℕ → Prop) (x t : ℕ) := P (200*t+x)
def past (f : ℕ → Prop) (d t : ℕ) := d ≤ t ∧ f (t-d)

variable {n : ℕ} {P : ℕ → Prop}

theorem edge (hn : 0 < n) {h k s : ℕ} (hk : k%200 ∈ sites)
    (hh : h%200 ∈ sites) (hs : s ∈ rules n) (eq : k+s = h) :
    ∃ e ∈ wires, cost n e = s ∧ k%200 = e.src ∧ h%200 = e.dst := by
  rcases mem_rules.mp hs with hb|⟨e,he,rfl⟩
  · have h0 := noShort hk hb
    rw [Nat.mod_add_mod,eq] at h0
    exact False.elim (h0 hh)
  · refine ⟨e,he,rfl,uniquePair he hk hh ?_⟩
    have h1 := (wireCost hn he).2.2
    rw [Nat.mod_add_mod,Nat.mod_add_mod]
    have heq : h + e.src = k + e.dst + 200 * delay n e.lag := by omega
    rw [heq,Nat.add_mul_mod_self_left]

theorem anchorsIn {a : ℕ} (ha : a ∈ anchors) : a ∈ sites := by
  simp [anchors] at ha
  rcases ha with rfl|rfl|rfl <;> decide +kernel

theorem support (hn : 0 < n) (hp : Play n P) (h : ℕ) :
    (P h → h%200 ∈ sites) ∧ (h%200 ∈ anchors → P h) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    constructor
    · intro ph
      by_contra hbad
      obtain ⟨a,ha,hle,hs⟩ := cover (Nat.mod_lt h (by decide)) hbad
      have pos := (baseBounds hs).1
      have hm : h%200 ≤ h := Nat.mod_le _ _
      let k := h - (h%200 - a)
      have hk : k < h := by unfold k; omega
      have he : k%200 = a := by unfold k; omega
      exact (hp h).mp ph _ (mem_rules.mpr (.inl hs)) k (by unfold k; omega)
        ((ih k hk).2 (he.symm ▸ ha))
    · intro ha
      apply (hp h).mpr
      intro s hs k eq pk
      have pos := (ruleBounds hn hs).1
      have hk := (ih k (by omega)).1 pk
      obtain ⟨e,he,_,_,ey⟩ := edge hn hk (anchorsIn ha) hs eq
      exact destSafe he (ey ▸ ha)

theorem anchorZero (hn : 0 < n) (hp : Play n P) (t : ℕ) : cell P 0 t := by
  apply (support hn hp _).2
  simp [anchors]

theorem gate (hn : 0 < n) (hp : Play n P) {y : ℕ} (hy : y ∈ sites) (t : ℕ) :
    cell P y t ↔ ∀ e ∈ wires, e.dst = y → ¬past (cell P e.src) (delay n e.lag) t := by
  unfold cell
  have yy : (200*t+y)%200 = y := by have := siteBound hy; omega
  rw [hp]
  constructor
  · intro h e he ey hprev
    obtain ⟨hle,hprev⟩ := hprev
    have hc := (wireCost hn he).2.2
    exact h _ (mem_rules.mpr (.inr ⟨e,he,rfl⟩)) (200*(t-delay n e.lag)+e.src) (by omega) hprev
  · intro h s hs k eq pk
    have hu := (support hn hp k).1 pk
    obtain ⟨e,he,hc,hk,hd⟩ := edge hn hu (show (200*t+y)%200 ∈ sites from yy.symm ▸ hy) hs eq
    rw [yy] at hd
    have hc' := (wireCost hn he).2.2
    have hb : e.src < 200 := by omega
    apply h e he hd.symm
    refine ⟨by omega,?_⟩
    change P (200 * (t - delay n e.lag) + e.src)
    rwa [show 200 * (t - delay n e.lag) + e.src = k by omega]

end Subtraction
