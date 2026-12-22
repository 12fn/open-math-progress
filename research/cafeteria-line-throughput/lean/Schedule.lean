import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace Schedule
open Finset

-- Customers and stations start at zero.
def cap (m : ℕ) := (m+1)/2
def key (s : ℕ → ℕ) (i : ℕ) := i + s i

structure Order (m : ℕ) (s : ℕ → ℕ) : Prop where
  pos : 0 < m
  bounded : ∀ i, s i < m
  phase : ∀ i j, s i = s j ↔ i % m = j % m

structure Chain (s t : ℕ → ℕ) (n H : ℕ) : Prop where
  horizon : ∀ i, i < n → t i < H
  gaps : ∀ i j, i ≤ j → j < n →
    t i + j ≤ t j + i ∧ key s (t i) + j ≤ key s (t j) + i

variable {s t : ℕ → ℕ} {n H m : ℕ}

lemma multiple (o : Order m s) {a b : ℕ} (lt : a < b) (eq : s a = s b) :
    ∃ k, 0 < k ∧ b - a = m*k := by
  have h := (o.phase a b).mp eq
  have ea := Nat.div_add_mod a m
  have eb := Nat.div_add_mod b m
  have le : a/m ≤ b/m := Nat.div_le_div_right lt.le
  refine ⟨b/m - a/m, ?_, ?_⟩
  · by_contra! h'
    have hh : a/m = b/m := by omega
    rw [hh] at ea
    omega
  · rw [Nat.mul_sub]
    omega

lemma price (o : Order m s) (ch : Chain s t n H)
    {a b : ℕ} (ab : a < b) (bn : b < n) (eq : s (t a) = s (t b))
    (inj : ∀ i j, i < j → j < b → s (t i) ≠ s (t j)) :
    (b-a)*m ≤ (t b - t a)*cap m := by
  have h := (ch.gaps a b ab.le bn).1
  let d := t b - t a - (b-a)
  have diff : ∀ i j, a ≤ i → i ≤ j → j < b →
      s (t i) ≤ s (t j) + d ∧ s (t j) ≤ s (t i) + d := by
    intro i j ai ij jb
    obtain ⟨p,q⟩ := ch.gaps a i ai (by omega)
    obtain ⟨r,u⟩ := ch.gaps i j ij (by omega)
    obtain ⟨v,w⟩ := ch.gaps j b jb.le bn
    unfold key at *
    dsimp [d]
    omega
  have cnt : b-a ≤ d+1 := by
    let f := fun i => s (t i) % (d+1)
    have map : Set.MapsTo f ↑(Ico a b) ↑(range (d+1)) := by
      intro i _
      exact mem_range.mpr (Nat.mod_lt _ (by omega))
    have sep : ∀ i j, a ≤ i → i < j → j < b → f i ≠ f j := by
      intro i j ai ij jb he
      have ne := inj i j ij jb
      have bounds := diff i j ai ij.le jb
      dsimp [f] at he
      have ei := Nat.div_add_mod (s (t i)) (d+1)
      have ej := Nat.div_add_mod (s (t j)) (d+1)
      rcases lt_trichotomy (s (t i)/(d+1)) (s (t j)/(d+1)) with l|l|l
      · have g := Nat.mul_le_mul_left (d+1) l
        rw [Nat.mul_succ] at g
        omega
      · rw [l] at ei
        omega
      · have g := Nat.mul_le_mul_left (d+1) l
        rw [Nat.mul_succ] at g
        omega
    have one : Set.InjOn f ↑(Ico a b) := by
      intro i hi j hj e
      obtain ⟨ai,ib⟩ := mem_Ico.mp hi
      obtain ⟨aj,jb⟩ := mem_Ico.mp hj
      rcases lt_trichotomy i j with l|l|l
      · exact (sep i j ai l jb e).elim
      · exact l
      · exact (sep j i aj l ib e.symm).elim
    simpa using card_le_card_of_injOn f map one
  obtain ⟨k,hk,ek⟩ := multiple o (show t a < t b by omega) eq
  have twice : 2*(b-a) ≤ m*k+1 := by dsimp [d] at cnt; omega
  have cost : b-a ≤ k*cap m := by
    rcases Nat.even_or_odd m with ⟨y,hy⟩|⟨y,hy⟩
    · have e : cap m = y := by unfold cap; omega
      rw [e]
      rw [show m*k = 2*(k*y) by rw [hy]; ring] at twice
      omega
    · have e : cap m = y+1 := by unfold cap; omega
      rw [e]
      rw [show m*k = 2*(k*y)+k by rw [hy]; ring] at twice
      rw [Nat.mul_succ]
      omega
  rw [ek]
  exact (Nat.mul_le_mul_right m cost).trans_eq (by ring)

lemma cut (o : Order m s) (ch : Chain s t n H)
    {a b : ℕ} (ab : a < b) (bn : b < n) (eq : s (t a) = s (t b)) :
    ∃ t', Chain s t' (n-(b-a)) (H-(t b - t a)) := by
  let u := b-a
  let d := t b - t a
  have h := (ch.gaps a b ab.le bn).1
  have tb := ch.horizon b bn
  obtain ⟨k,_,ek⟩ := multiple o (show t a < t b by omega) eq
  let f := fun i => if i < a then t i else t (i+u) - d
  have post : ∀ i, a ≤ i → i < n-u →
      f i + d = t (i+u) ∧ key s (f i) + d = key s (t (i+u)) := by
    intro i ai ni
    have l := (ch.gaps b (i+u) (by omega) (by omega)).1
    have ef : f i + d = t (i+u) := by
      dsimp [f]
      rw [if_neg (by omega)]
      omega
    have es : s (f i) = s (t (i+u)) := by
      apply (o.phase _ _).mpr
      rw [← ef, show d = m*k from ek, Nat.add_mul_mod_self_left]
    unfold key
    omega
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    by_cases ia : i < a
    · have l := (ch.gaps i a ia.le (by omega)).1
      dsimp [f]
      rw [if_pos ia]
      omega
    · have e := (post i (by omega) hi).1
      have l := ch.horizon (i+u) (by omega)
      omega
  · intro i j ij jn
    by_cases ja : j < a
    · dsimp [f]
      rw [if_pos ja, if_pos (show i < a by omega)]
      exact ch.gaps i j ij (by omega)
    have ej := post j (by omega) jn
    by_cases ia : i < a
    · have left := ch.gaps i a ia.le (by omega)
      have right := ch.gaps b (j+u) (by omega) (by omega)
      rw [show f i = t i by simp [f, ia]]
      unfold key at *
      omega
    · have ei := post i (by omega) (by omega)
      have l := ch.gaps (i+u) (j+u) (by omega) (by omega)
      omega

theorem chain_bound (o : Order m s) (ch : Chain s t n H) :
    n*m ≤ H*cap m + m*m := by
  classical
  induction n using Nat.strong_induction_on generalizing H t with
  | h n ih =>
    by_cases small : n ≤ m
    · exact le_add_left (Nat.mul_le_mul_right m small)
    have ex : ∃ j, j < n ∧ ∃ i, i < j ∧ s (t i) = s (t j) := by
      have map : Set.MapsTo (fun i => s (t i)) ↑(range n) ↑(range m) := by
        intro i _
        exact mem_range.mpr (o.bounded _)
      obtain ⟨i,hi,j,hj,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (by simpa using Nat.lt_of_not_ge small : (range m).card < (range n).card) map
      rcases ne.lt_or_gt with lt|lt
      · exact ⟨j,mem_range.mp hj,i,lt,e⟩
      · exact ⟨i,mem_range.mp hi,j,lt,e.symm⟩
    let b := Nat.find ex
    obtain ⟨bn,a,ab,eq⟩ := Nat.find_spec ex
    have inj : ∀ i j, i < j → j < b → s (t i) ≠ s (t j) := by
      intro i j ij jb e
      exact Nat.find_min ex jb ⟨by omega,i,ij,e⟩
    have pr := price o ch ab bn eq inj
    obtain ⟨f,hf⟩ := cut o ch ab bn eq
    have rest := ih _ (by omega) hf
    have tb := ch.horizon b bn
    rw [Nat.sub_mul, Nat.sub_mul H] at rest
    have le := Nat.mul_le_mul_right m (show b-a ≤ n by omega)
    have le' := Nat.mul_le_mul_right (cap m) (show t b - t a ≤ H by omega)
    change (b-a)*m ≤ (t b-t a)*cap m at pr
    change n*m - (b-a)*m ≤ H*cap m - (t b-t a)*cap m + m*m at rest
    omega

-- Cumulative counts of shifted stops, keeping stops that have already expired.
def profile (s : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | H+1, x => if key s H < x then
      max (profile s H x) (profile s H (key s H) + 1)
    else profile s H x

def elapsed (m : ℕ) (s : ℕ → ℕ) (H : ℕ) := profile s H (H+m)

lemma extract (s : ℕ → ℕ) (H x : ℕ) :
    ∃ t, Chain s t (profile s H x) H ∧
      ∀ i, i < profile s H x → key s (t i) < x := by
  induction H generalizing x with
  | zero =>
    simp only [profile]
    exact ⟨id,⟨by simp,by simp⟩,by simp⟩
  | succ H ih =>
    have keep : ∃ t, Chain s t (profile s H x) (H+1) ∧
        ∀ i, i < profile s H x → key s (t i) < x := by
      obtain ⟨t,ch,bt⟩ := ih x
      exact ⟨t, ⟨fun i h => Nat.lt_succ_of_lt (ch.horizon i h), ch.gaps⟩, bt⟩
    rw [profile]
    split
    case isFalse => exact keep
    case isTrue lt =>
      rcases le_total (profile s H (key s H) + 1) (profile s H x) with le|le
      · rwa [max_eq_left le]
      rw [max_eq_right le]
      let l := profile s H (key s H)
      obtain ⟨t,ch,bt⟩ := ih (key s H)
      let f := fun i => if i < l then t i else H
      refine ⟨f, ⟨?_, ?_⟩, ?_⟩
      · intro i hi
        dsimp [f]
        split
        · exact Nat.lt_succ_of_lt (ch.horizon i ‹_›)
        · omega
      · intro i j ij jn
        dsimp [f]
        by_cases jl : j < l
        · rw [if_pos jl, if_pos (show i < l by omega)]
          exact ch.gaps i j ij jl
        rw [if_neg jl]
        split
        case isFalse => omega
        case isTrue il =>
          have g := ch.gaps i (l-1) (by omega) (by omega)
          have p := ch.horizon (l-1) (by omega)
          have q := bt (l-1) (by omega)
          omega
      · intro i hi
        dsimp [f]
        split
        · exact lt_trans (bt i ‹_›) lt
        · exact lt

theorem upper (o : Order m s) (H : ℕ) :
    elapsed m s H * m ≤ H * cap m + m*m := by
  obtain ⟨_, ch, _⟩ := extract s H (H+m)
  exact chain_bound o ch

lemma persist (s : ℕ → ℕ) (x : ℕ) {i j : ℕ} (ij : i ≤ j) :
    profile s i x ≤ profile s j x := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [profile]
    split
    · exact le_trans ih (le_max_left _ _)
    · exact ih

lemma realize (ch : Chain s t n H) (x : ℕ) (bound : ∀ i, i < n → key s (t i) < x) :
    n ≤ profile s H x := by
  induction n generalizing H x with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have prev : Chain s t n (t n) := by
      constructor
      · intro i hi
        have g := (ch.gaps i n hi.le (by omega)).1
        omega
      · exact fun i j ij jn => ch.gaps i j ij (by omega)
    have prevB : ∀ i, i < n → key s (t i) < key s (t n) := by
      intro i hi
      have g := (ch.gaps i n hi.le (by omega)).2
      omega
    have u := ih prev _ prevB
    apply le_trans _ (persist s x (show t n+1 ≤ H from ch.horizon n (by omega)))
    rw [profile, if_pos (bound n (by omega))]
    exact le_trans (Nat.succ_le_succ u) (le_max_right _ _)

def asc (m i : ℕ) := i % m

theorem ascending (hm : 0 < m) : Order m (asc m) :=
  ⟨hm, fun _ => Nat.mod_lt _ hm, fun _ _ => Iff.rfl⟩

theorem lower (hm : 0 < m) (q : ℕ) :
    q * cap m ≤ elapsed m (asc m) (q*m) := by
  let c := cap m
  have hc : 0 < c ∧ c ≤ m ∧ 2*c ≤ m+1 := by unfold c cap; omega
  let t := fun i => i/c*m + i%c
  have st : ∀ i, asc m (t i) = i%c := by
    intro i
    dsimp [asc,t]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt
      (lt_of_lt_of_le (Nat.mod_lt i hc.1) hc.2.1)]
  have tb : ∀ i, i < q*c → t i < q*m := by
    intro i hi
    have l : i/c < q := (Nat.div_lt_iff_lt_mul hc.1).mpr hi
    have g := Nat.mul_le_mul_right m l
    rw [Nat.succ_mul] at g
    dsimp [t]
    have := Nat.mod_lt i hc.1
    omega
  refine realize (t := t) ⟨tb, ?_⟩ _ ?_
  · intro i j ij _
    unfold key
    rw [st, st]
    have ei := Nat.div_add_mod i c
    have ej := Nat.div_add_mod j c
    have eq1 := Nat.mod_lt i hc.1
    have eq2 := Nat.mod_lt j hc.1
    have le := Nat.div_le_div_right (c := c) ij
    dsimp [t]
    rw [Nat.mul_comm (i/c), Nat.mul_comm (j/c)]
    rcases le.eq_or_lt with e|l
    · rw [e] at ei ⊢
      omega
    · have g := Nat.mul_le_mul_left (m-c) (show i/c+1 ≤ j/c by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.sub_mul] at g
      have a := Nat.mul_le_mul_right (i/c) hc.2.1
      have b := Nat.mul_le_mul_right (j/c) hc.2.1
      omega
  · intro i hi
    unfold key
    rw [st]
    have := tb i hi
    have := Nat.mod_lt i hc.1
    omega

#print axioms upper
#print axioms ascending
#print axioms lower

-- Departure from station j after H customers. Stations beyond the line are passive.
def leave (s : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | H+1, j => if s H ≤ j then
      max (leave s H (j+1)) (leave s H (s H) + 1)
    else leave s H (j+1)

theorem representation (s : ℕ → ℕ) (H j : ℕ) :
    leave s H j = profile s H (H+j) := by
  induction H generalizing j with
  | zero => rfl
  | succ H ih =>
    rw [leave, profile, ih, ih, show H+(j+1) = H+1+j by omega]
    unfold key
    split <;> split <;> first | rfl | omega

lemma increasing (s : ℕ → ℕ) (H : ℕ) {i j : ℕ} (ij : i ≤ j) :
    leave s H i ≤ leave s H j := by
  induction H generalizing i j with
  | zero => exact le_rfl
  | succ H ih =>
    rw [leave,leave]
    have h := ih (show i+1 ≤ j+1 by omega)
    split <;> split <;> omega

lemma terminal (o : Order m s) (H : ℕ) {i j : ℕ} (hi : m ≤ i+1) (hj : m ≤ j+1) :
    leave s H i = leave s H j := by
  induction H generalizing i j with
  | zero => rfl
  | succ H ih =>
    have := o.bounded H
    rw [leave,leave, if_pos (show s H ≤ i by omega), if_pos (show s H ≤ j by omega),
      ih (show m ≤ i+1+1 by omega) (show m ≤ j+1+1 by omega)]

lemma split_period (o : Order m s) (q n j : ℕ) :
    leave s (q*m+n) j ≤ leave s (q*m) m + leave s n j := by
  induction n generalizing j with
  | zero =>
    rw [Nat.add_zero, leave, Nat.add_zero]
    rcases le_total j m with h|h
    · exact increasing s _ h
    · exact (terminal o _ (by omega) (by omega)).le
  | succ n ih =>
    have per : s (q*m+n) = s n := (o.phase _ _).mpr (by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right])
    have a := ih (j+1)
    have b := ih (s n)
    rw [← Nat.add_assoc,leave,leave,per]
    split <;> omega

lemma one_per_period (o : Order m s) (q : ℕ) :
    q ≤ leave s (q*m) m := by
  rw [representation]
  let t := fun i => i*m
  have hm := o.pos
  have per : ∀ i, s (t i) = s 0 := by
    intro i
    exact (o.phase _ _).mpr (by simp [t])
  have tb : ∀ i, i < q → t i < q*m := fun i hi => Nat.mul_lt_mul_of_pos_right hi hm
  refine realize (t := t) ⟨tb, ?_⟩ _ ?_
  · intro i j ij _
    unfold key
    rw [per,per]
    dsimp [t]
    have h := Nat.mul_le_mul_right (m-1) ij
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at h
    have hi := Nat.mul_le_mul_left i hm
    have hj := Nat.mul_le_mul_left j hm
    rw [Nat.mul_one] at hi hj
    omega
  · intro i hi
    unfold key
    exact Nat.add_lt_add (tb i hi) (o.bounded _)

open Filter Topology
noncomputable def time (m : ℕ) (s : ℕ → ℕ) (q : ℕ) : ℝ := leave s (q*m) m

theorem convergence (o : Order m s) :
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ cap m ∧
      Tendsto (fun q : ℕ => time m s q / q) atTop (𝓝 d) := by
  have sub : Subadditive (time m s) := by
    intro a b
    unfold time
    rw [Nat.add_mul]
    exact_mod_cast split_period o a (b*m) m
  have hb : BddBelow (Set.range fun q : ℕ => time m s q / q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q,rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have tend := sub.tendsto_lim hb
  refine ⟨sub.lim, ?_, ?_, tend⟩
  · apply ge_of_tendsto tend
    filter_upwards [eventually_gt_atTop 0] with q hq
    have h : (0:ℝ) < q := by exact_mod_cast hq
    rw [le_div_iff₀ h, one_mul]
    unfold time
    exact_mod_cast one_per_period o q
  · have dec : Tendsto (fun q : ℕ => (cap m : ℝ) + (m:ℝ)/q) atTop (𝓝 (cap m : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (cap m : ℝ)) (f := atTop (α := ℕ))).add
        ((tendsto_const_nhds (x := (m : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine le_of_tendsto_of_tendsto tend dec ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have h : (0:ℝ) < q := by exact_mod_cast hq
    rw [div_le_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']
    have ub : leave s (q*m) m ≤ cap m*q+m := by
      apply Nat.le_of_mul_le_mul_right _ o.pos
      rw [representation, show (cap m*q+m)*m = q*m*cap m + m*m by ring]
      exact upper o _
    unfold time
    exact_mod_cast ub

def HasRate (m : ℕ) (s : ℕ → ℕ) (r : ℝ) : Prop :=
  Tendsto (fun q : ℕ => ((q:ℝ)*m)/time m s q) atTop (𝓝 r)

theorem worst (o : Order m s) :
    HasRate m (asc m) ((m:ℝ)/cap m) ∧
    ∃ r, HasRate m s r ∧ (m:ℝ)/cap m ≤ r := by
  have convert : ∀ (u : ℕ → ℕ) (d : ℝ), 1 ≤ d →
      Tendsto (fun q : ℕ => time m u q / q) atTop (𝓝 d) → HasRate m u (m/d) := by
    intro u d hd h
    have p := (tendsto_const_nhds (x := (m:ℝ))).div h (by linarith)
    apply p.congr'
    filter_upwards with q
    simp only [Pi.div_apply, div_div_eq_mul_div, mul_comm]
  constructor
  · obtain ⟨d,hd,hc,h⟩ := convergence (ascending o.pos)
    have g : (cap m : ℝ) ≤ d := by
      apply ge_of_tendsto h
      filter_upwards [eventually_gt_atTop 0] with q hq
      have hpos : (0:ℝ) < q := by exact_mod_cast hq
      rw [le_div_iff₀ hpos, mul_comm]
      unfold time
      rw [representation]
      exact_mod_cast lower o.pos q
    rw [le_antisymm g hc]
    exact convert _ _ hd h
  · obtain ⟨d,hd,hc,h⟩ := convergence o
    exact ⟨_, convert _ _ hd h, div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hc⟩

#print axioms representation
#print axioms convergence
#print axioms worst
end Schedule
