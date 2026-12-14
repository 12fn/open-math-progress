import Pointwise
namespace A239428.Lag
open OMA.S_oeis_a239428 A239428.Edge Finset

def delay (d : ℕ) (f : ℕ → ℤ) (x : ℕ) := f (x-d)

theorem conv_delay {f : ℕ → ℤ} (hf : f 0 = 0) (g : ℕ → ℤ) (d n : ℕ) :
    conv (delay d f) g (n+d) = conv f g n := by
  induction d with
  | zero => simp [show delay 0 f = f from rfl]
  | succ d ih =>
    have h : delay (d+1) f = shift (delay d f) := by
      funext x
      unfold shift delay
      rw [show x-1-d = x-(d+1) by omega]
    rw [h,← Nat.add_assoc,conv_shift (by simp [delay,hf]),ih]

abbrev up (d k : ℕ) := ¬ (intervalCount (k-d)).Prime ∧ (intervalCount k).Prime
abbrev down (d k : ℕ) := (intervalCount (k-d)).Prime ∧ ¬ (intervalCount k).Prime

def pos (d k : ℕ) : ℤ := if up d k then 1 else 0
def neg (d k : ℕ) : ℤ := if down d k then 1 else 0

def same (n d : ℕ) := (range (n+d+1)).filter fun x =>
  (up d x ∧ up d (n+d-x)) ∨ (down d x ∧ down d (n+d-x))
def opposite (n d : ℕ) := (range (n+d+1)).filter fun x => up d x ∧ down d (n+d-x)

theorem lag_change (d : ℕ) : Q - delay d Q = pos d - neg d := by
  funext k
  simp only [Pi.sub_apply,delay,Q,pos,neg,up,down]
  split_ifs <;> simp_all

theorem same_eq (n d : ℕ) :
    conv (pos d) (pos d) (n+d) + conv (neg d) (neg d) (n+d) = ↑(same n d).card := by
  unfold conv same
  rw [← sum_add_distrib, ← sum_boole]
  apply sum_congr rfl
  intro x hx
  by_cases h₁ : (intervalCount (x-d)).Prime <;>
    by_cases h₂ : (intervalCount x).Prime <;>
    simp [pos,neg,up,down,h₁,h₂]

theorem opposite_eq (n d : ℕ) :
    conv (pos d) (neg d) (n+d) = ↑(opposite n d).card := by
  unfold conv opposite
  rw [← sum_boole]
  apply sum_congr rfl
  intro x hx
  unfold pos neg
  split_ifs <;> simp_all

theorem lag_diff {n d : ℕ} (hd : d ≤ n) :
    ((ordered (n+d)).card : ℤ) + (ordered (n-d)).card - 2 * (ordered n).card =
      (same n d).card - 2 * (opposite n d).card := by
  have h : Q 0 = 0 := by decide
  have hh := congrArg (fun f => conv f f (n+d)) (lag_change d)
  change conv (Q-delay d Q) (Q-delay d Q) (n+d) =
    conv (pos d-neg d) (pos d-neg d) (n+d) at hh
  have hv : conv (delay d Q) Q n = conv Q Q (n-d) := by
    simpa [Nat.sub_add_cancel hd] using conv_delay h Q d (n-d)
  rw [conv_square_sub,conv_square_sub,same_eq,opposite_eq,
    conv_delay h,conv_comm Q (delay d Q) n,hv,conv_comm Q (delay d Q) (n+d),
    conv_delay h,count_conv,count_conv,count_conv] at hh
  exact hh

def pool (n : ℕ) (D : Finset ℕ) := D.biUnion (opposite n)

theorem pool_sub (n : ℕ) (D : Finset ℕ) : pool n D ⊆ ordered n := by
  intro x hx
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hx
  obtain ⟨_,⟨_,h₁⟩,h₂,_⟩ := mem_filter.mp hd
  rw [show n+d-x-d = n-x by omega] at h₂
  exact mem_ordered.mpr ⟨h₁,h₂⟩

theorem obstruction_all {i : ℕ} (hi : 53 ≤ i) (ha : a i ≤ 1) :
    ∃ n > 1000001, (∀ D, (pool n D).card ≤ 2) ∧
      ∀ d, 1 ≤ d → d + 53 ≤ n → 2 * (opposite n d).card < (same n d).card := by
  let T : Set ℕ := {v | ∃ k ≥ 53, (ordered k).card = v}
  have hm : (ordered i).card ∈ T := ⟨i, hi, rfl⟩
  let s := sInf T
  have hs : s ≤ 2 := (Nat.sInf_le hm).trans (ordered_small ha)
  have hmin : ∀ j ≥ 53, s ≤ (ordered j).card :=
    fun j hj => Nat.sInf_le (show (ordered j).card ∈ T from ⟨j,hj,rfl⟩)
  have hex : ∃ k, 53 ≤ k ∧ (ordered k).card = s := Nat.sInf_mem ⟨_,hm⟩
  let n := Nat.find hex
  have hn : 53 ≤ n ∧ (ordered n).card = s := Nat.find_spec hex
  refine ⟨n,?_,fun D => (card_le_card (pool_sub n D)).trans (hn.2.le.trans hs),?_⟩
  · by_contra! hu
    have := ordered_large (Seg.through_million hn.1 hu)
    omega
  intro d hd hu
  have hc : (ordered (n-d)).card ≠ s :=
    fun h => Nat.find_min hex (show n-d < n by omega) ⟨by omega,h⟩
  have h₁ := hmin (n-d) (by omega)
  have h₂ := hmin (n+d) (by omega)
  have h₃ := lag_diff (by omega : d ≤ n)
  omega

theorem reduce_lags
    (h : ∀ n > 1000001, (∃ D, 2 < (pool n D).card) ∨
      ∃ d, 1 ≤ d ∧ d+53 ≤ n ∧ (same n d).card ≤ 2 * (opposite n d).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro i hi
  by_contra! ha
  obtain ⟨n,hn,h₁,h₂⟩ := obstruction_all hi ha
  rcases h n hn with ⟨D,hD⟩ | ⟨d,hd,hu,he⟩
  · exact hD.not_ge (h₁ D)
  · exact he.not_gt (h₂ d hd hu)
end A239428.Lag
#print axioms A239428.Lag.reduce_lags
