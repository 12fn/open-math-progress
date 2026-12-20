import Mathlib

/-!
# A second-moment lower bound for (extended) irregular domination of paths

Mella–Pasotti (Commun. Comb. Optim. 11(3) (2026) 717–737), Definition 1 and Conjecture 11.
If `P_n` has an extended irregular dominating set with `k` vertices and `g = n - k ≥ 1`, then
`g² + 6(n+1)g + 2 ≤ 3n²`.  Hence `k > (4 - 2√3) n` for every `n ≥ 1`, and Conjecture 11
(`γ_e(P_n) = ⌈(n+3)/2⌉`) fails for every `n ≥ 45`.  The label `0` is allowed but not required.
-/

namespace MellaPasotti

open Finset

/-- Definition 1 for a graph on `Fin n`: distinct labels on `S`; every vertex is at distance exactly `L v`
from some `v ∈ S`. -/
def IsEIDS {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (L : Fin n → ℕ) : Prop :=
  Set.InjOn L S ∧ ∀ w : Fin n, ∃ v ∈ S, G.dist v w = L v

/-! ## Distance in the path -/

lemma walk_le {n : ℕ} {u v : Fin n} (p : (SimpleGraph.pathGraph n).Walk u v) :
    (u : ℤ) - v ≤ p.length ∧ (v : ℤ) - u ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.pathGraph_adj] at h
    simp only [SimpleGraph.Walk.length_cons]
    push_cast
    omega

lemma exists_walk {n : ℕ} (d : ℕ) : ∀ u v : Fin n, (u : ℕ) + d = v →
    ∃ p : (SimpleGraph.pathGraph n).Walk u v, p.length = d := by
  induction d with
  | zero =>
    intro u v h
    obtain rfl : u = v := Fin.ext (by omega)
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ d ih =>
    intro u v h
    have hv := v.isLt
    obtain ⟨p, hp⟩ := ih ⟨u + 1, by omega⟩ v (by simp; omega)
    have hadj : (SimpleGraph.pathGraph n).Adj u ⟨u + 1, by omega⟩ := by
      rw [SimpleGraph.pathGraph_adj]; left; rfl
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

lemma path_dist {n : ℕ} (u v : Fin n) :
    ((SimpleGraph.pathGraph n).dist u v : ℤ) = |(u : ℤ) - v| := by
  have key : ∀ a b : Fin n, (a : ℕ) ≤ b →
      ((SimpleGraph.pathGraph n).dist a b : ℤ) = (b : ℤ) - a := by
    intro a b hab
    obtain ⟨p, hp⟩ := exists_walk (n := n) ((b : ℕ) - a) a b (by omega)
    have h1 := SimpleGraph.dist_le p
    obtain ⟨q, hq⟩ := (SimpleGraph.Walk.reachable p).exists_walk_length_eq_dist
    have h2 := walk_le q
    omega
  rcases le_total (u : ℕ) v with h | h
  · rw [key u v h, abs_of_nonpos (by omega)]; ring
  · rw [SimpleGraph.dist_comm, key v u h, abs_of_nonneg (by omega)]

/-! ## Sums of squares of distinct integers -/

/-- `m` distinct integers of the same parity have sum of squares at least `(m³ - m)/3`. -/
lemma sum_sq_ge (c : ℤ) : ∀ (m : ℕ) (A : Finset ℤ), A.card = m →
    (m : ℤ) ^ 3 - m ≤ 3 * ∑ a ∈ A, (2 * a - c) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hA
    have hpos : 0 ≤ ∑ a ∈ A, (2 * a - c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> norm_num <;> linarith
    · have hne : A.Nonempty := card_pos.1 (by omega)
      set x := A.min' hne with hx
      set y := A.max' hne with hy
      have hxA : x ∈ A := A.min'_mem hne
      have hyA : y ∈ A := A.max'_mem hne
      have hsub : A ⊆ Icc x y := fun a ha => mem_Icc.2 ⟨A.min'_le a ha, A.le_max' a ha⟩
      have hc := card_le_card hsub
      rw [Int.card_Icc, hA] at hc
      have hxy : (m : ℤ) - 1 ≤ y - x := by omega
      have hyx : y ∈ A.erase x := mem_erase.2 ⟨by omega, hyA⟩
      have hcard : ((A.erase x).erase y).card = m - 2 := by
        rw [card_erase_of_mem hyx, card_erase_of_mem hxA, hA]; omega
      have h := ih (m - 2) (by omega) _ hcard
      have e1 := add_sum_erase A (fun a => (2 * a - c) ^ 2) hxA
      have e2 := add_sum_erase (A.erase x) (fun a => (2 * a - c) ^ 2) hyx
      beta_reduce at e1 e2
      rw [Nat.cast_sub hm] at h
      push_cast at h
      have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have h3 : 2 * ((m : ℤ) - 1) ^ 2 ≤ (2 * x - c) ^ 2 + (2 * y - c) ^ 2 := by
        have : ((m : ℤ) - 1) ^ 2 ≤ (y - x) ^ 2 := by
          apply pow_le_pow_left₀ <;> linarith
        nlinarith [sq_nonneg ((2 * x - c) + (2 * y - c))]
      nlinarith

/-- `m` distinct positive integers have sum of squares at least `1² + ⋯ + m²`. -/
lemma sum_sq_pos_ge : ∀ (m : ℕ) (A : Finset ℕ), A.card = m → (∀ a ∈ A, 1 ≤ a) →
    (m : ℤ) * (m + 1) * (2 * m + 1) ≤ 6 * ∑ a ∈ A, (a : ℤ) ^ 2 := by
  intro m
  induction m with
  | zero => intro A hA _; rw [card_eq_zero.1 hA]; simp
  | succ m ih =>
    intro A hA h1
    have hne : A.Nonempty := card_pos.1 (by omega)
    set y := A.max' hne with hy
    have hyA : y ∈ A := A.max'_mem hne
    have hsub : A ⊆ Icc 1 y := fun a ha => mem_Icc.2 ⟨h1 a ha, A.le_max' a ha⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc, hA] at hc
    have h := ih (A.erase y) (by rw [card_erase_of_mem hyA, hA]; rfl)
      (fun a ha => h1 a (mem_of_mem_erase ha))
    have e1 := add_sum_erase A (fun a => (a : ℤ) ^ 2) hyA
    beta_reduce at e1
    have hy' : (m : ℤ) + 1 ≤ y := by exact_mod_cast (by omega : m + 1 ≤ y)
    have : ((m : ℤ) + 1) ^ 2 ≤ (y : ℤ) ^ 2 := by
      apply pow_le_pow_left₀ <;> [positivity; exact hy']
    push_cast
    nlinarith

lemma sum_range_sq (c : ℤ) (n : ℕ) : 3 * ∑ i ∈ range n, (2 * (i : ℤ) - c) ^ 2 =
    2 * n * (n - 1) * (2 * n - 1) - 6 * c * n * (n - 1) + 3 * c ^ 2 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- Doubled coordinate of a vertex, measured from the centre of the path. -/
def X {n : ℕ} (w : Fin n) : ℤ := 2 * (w : ℤ) - (n - 1)

lemma sum_X_univ (n : ℕ) : 3 * ∑ w : Fin n, X w ^ 2 = (n : ℤ) ^ 3 - n := by
  have := Fin.sum_univ_eq_sum_range (fun i => (2 * (i : ℤ) - (n - 1)) ^ 2) n
  simp only [X]
  rw [this, sum_range_sq]; ring

lemma sum_X_ge {n : ℕ} (A : Finset (Fin n)) : (A.card : ℤ) ^ 3 - A.card ≤ 3 * ∑ w ∈ A, X w ^ 2 := by
  have hinj : Set.InjOn (fun w : Fin n => (w : ℤ)) A := by
    intro a _ b _ h; simp only at h; exact Fin.ext (by exact_mod_cast h)
  have h := sum_sq_ge ((n : ℤ) - 1) A.card (A.image fun w : Fin n => (w : ℤ)) (card_image_of_injOn hinj)
  rw [sum_image hinj] at h
  exact h

/-! ## The main inequality -/

theorem moment_bound {n : ℕ} (S : Finset (Fin n)) (L : Fin n → ℕ)
    (h : IsEIDS (SimpleGraph.pathGraph n) S L) (g : ℕ) (hg : 1 ≤ g) (hk : S.card + g = n) :
    g ^ 2 + 6 * (n + 1) * g + 2 ≤ 3 * n ^ 2 := by
  classical
  obtain ⟨hinj, hcov⟩ := h
  choose φ hφS hφ using hcov
  -- each vertex `w` is `φ w ± L (φ w)`
  have hpos : ∀ w : Fin n, (w : ℤ) = φ w + L (φ w) ∨ (w : ℤ) = φ w - L (φ w) := by
    intro w
    have h1 := path_dist (φ w) w
    rw [hφ w] at h1
    rcases abs_cases ((φ w : ℤ) - w) with h2 | h2 <;> omega
  let F : Fin n → Finset (Fin n) := fun v => univ.filter fun w => φ w = v
  have hF2 : ∀ v, (F v).card ≤ 2 := by
    intro v
    by_contra hlt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hlt)
    simp only [F, mem_filter, mem_univ, true_and] at ha hb hc
    have pa := hpos a; have pb := hpos b; have pc := hpos c
    rw [ha] at pa; rw [hb] at pb; rw [hc] at pc
    have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne hbc
    omega
  let G : Finset (Fin n) := S.filter fun v => (F v).card = 2
  have hGS : ∀ v ∈ G, v ∈ S ∧ (F v).card = 2 := fun v hv => mem_filter.1 hv
  -- counting: at least `g` labels are used on two vertices
  have hcount : n ≤ S.card + G.card := by
    have h1 : (univ : Finset (Fin n)).card = ∑ v ∈ S, (F v).card :=
      card_eq_sum_card_fiberwise fun w _ => hφS w
    have h2 : ∑ v ∈ S, (F v).card ≤ ∑ v ∈ S, (1 + if (F v).card = 2 then 1 else 0) := by
      apply sum_le_sum; intro v _; have := hF2 v; split_ifs <;> omega
    rw [sum_add_distrib, ← card_filter] at h2
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at h1 h2
    change n ≤ S.card + (S.filter fun v => (F v).card = 2).card
    omega
  -- the two vertices served by `v ∈ G`
  have hpair : ∀ v ∈ G, 1 ≤ L v ∧ ∑ w ∈ F v, X w ^ 2 = 2 * X v ^ 2 + 8 * (L v : ℤ) ^ 2 := by
    intro v hv
    obtain ⟨a, b, hab, hFv⟩ := card_eq_two.1 (hGS v hv).2
    have ha : φ a = v := (mem_filter.1 (hFv ▸ mem_insert_self a {b} : a ∈ F v)).2
    have hb : φ b = v :=
      (mem_filter.1 (hFv ▸ mem_insert_of_mem (mem_singleton_self b) : b ∈ F v)).2
    have pa := hpos a; have pb := hpos b
    rw [ha] at pa; rw [hb] at pb
    have hne := Fin.val_ne_of_ne hab
    refine ⟨by omega, ?_⟩
    rw [hFv, sum_pair hab]
    simp only [X]
    rcases pa with pa | pa <;> rcases pb with pb | pb
    · omega
    · rw [pa, pb]; ring
    · rw [pa, pb]; ring
    · omega
  let U : Finset (Fin n) := G.biUnion F
  have hdisj : Set.PairwiseDisjoint (G : Set (Fin n)) F := by
    intro u _ v _ huv
    refine disjoint_left.2 fun w hu hv => huv ?_
    exact (mem_filter.1 hu).2.symm.trans (mem_filter.1 hv).2
  have hUcard : U.card = 2 * G.card := by
    rw [card_biUnion hdisj, sum_congr rfl fun v hv => (hGS v hv).2]; simp [mul_comm]
  have hUsum : ∑ w ∈ U, X w ^ 2 = 2 * ∑ v ∈ G, X v ^ 2 + 8 * ∑ v ∈ G, (L v : ℤ) ^ 2 := by
    rw [sum_biUnion hdisj, sum_congr rfl fun v hv => (hpair v hv).2, sum_add_distrib, mul_sum, mul_sum]
  have hsplit : ∑ w ∈ U, X w ^ 2 + ∑ w ∈ Uᶜ, X w ^ 2 = ∑ w, X w ^ 2 := sum_add_sum_compl U _
  have hUc : (Uᶜ.card : ℤ) = n - 2 * G.card := by
    have h1 := card_add_card_compl U
    rw [Fintype.card_fin] at h1; omega
  have hL : (G.card : ℤ) * (G.card + 1) * (2 * G.card + 1) ≤ 6 * ∑ v ∈ G, (L v : ℤ) ^ 2 := by
    have hi : Set.InjOn L G := hinj.mono fun v hv => (hGS v hv).1
    have h1 := sum_sq_pos_ge G.card (G.image L) (card_image_of_injOn hi) (by
      intro a ha; obtain ⟨v, hv, rfl⟩ := mem_image.1 ha; exact (hpair v hv).1)
    rwa [sum_image hi] at h1
  have hG := sum_X_ge G
  have hC := sum_X_ge Uᶜ
  have hV := sum_X_univ n
  rw [hUc] at hC
  have hgG : g ≤ G.card := by omega
  have hGn : 0 ≤ (n : ℤ) - 2 * G.card := hUc ▸ Int.natCast_nonneg _
  generalize G.card = t at *
  have ht : (1 : ℤ) ≤ t := by exact_mod_cast hg.trans hgG
  have hmain : (2 * (t : ℤ)) * ((t : ℤ) ^ 2 + 6 * (n + 1) * t + 2) ≤ (2 * (t : ℤ)) * (3 * (n : ℤ) ^ 2) := by
    nlinarith
  have h2 : (t : ℤ) ^ 2 + 6 * (n + 1) * t + 2 ≤ 3 * (n : ℤ) ^ 2 :=
    le_of_mul_le_mul_left hmain (by linarith)
  have h3 : t ^ 2 + 6 * (n + 1) * t + 2 ≤ 3 * n ^ 2 := by exact_mod_cast h2
  calc g ^ 2 + 6 * (n + 1) * g + 2 ≤ t ^ 2 + 6 * (n + 1) * t + 2 := by gcongr
    _ ≤ _ := h3

/-- Linear lower bound with the constant `4 - 2√3 ≈ 0.5359`. -/
theorem card_gt_const_mul {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) (L : Fin n → ℕ)
    (h : IsEIDS (SimpleGraph.pathGraph n) S L) : (4 - 2 * √3) * (n : ℝ) < S.card := by
  have hSn : S.card ≤ n := by simpa using card_le_univ S
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3' : (1.5 : ℝ) < √3 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hSn
  have hgr : (n : ℝ) = S.card + g := by exact_mod_cast hg
  by_contra hcon
  have hglt : (2 * √3 - 3) * (n : ℝ) ≤ g := by nlinarith
  have hgpos : (0 : ℝ) < g := lt_of_lt_of_le (by nlinarith) hglt
  have hb := moment_bound S L h g (by exact_mod_cast hgpos) hg.symm
  have hb' : (g : ℝ) ^ 2 + 6 * (n + 1) * g + 2 ≤ 3 * n ^ 2 := by exact_mod_cast hb
  have hsq : (2 * √3 * n) ^ 2 ≤ ((g : ℝ) + 3 * n) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  nlinarith

/-- Conjecture 11 fails for every `n ≥ 45`: more than `⌈(n+3)/2⌉ = (n+4)/2` labels are needed. -/
theorem conjecture_fails {n : ℕ} (hn : 45 ≤ n) (S : Finset (Fin n)) (L : Fin n → ℕ)
    (h : IsEIDS (SimpleGraph.pathGraph n) S L) : (n + 4) / 2 < S.card := by
  by_contra hcon
  have hSn : S.card ≤ n := by simpa using card_le_univ S
  have hb := moment_bound S L h (n - S.card) (by omega) (by omega)
  have hg : n ≤ 2 * (n - S.card) + 4 := by omega
  generalize n - S.card = g at *
  nlinarith

/-- The smaller odd cases reached by the same bound (`n = 31, 33, …, 43`). -/
theorem conjecture_fails_odd {n : ℕ} (hn : 31 ≤ n) (hodd : n % 2 = 1) (S : Finset (Fin n)) (L : Fin n → ℕ)
    (h : IsEIDS (SimpleGraph.pathGraph n) S L) : (n + 4) / 2 < S.card := by
  by_contra hcon
  have hSn : S.card ≤ n := by simpa using card_le_univ S
  have hb := moment_bound S L h (n - S.card) (by omega) (by omega)
  have hg : n ≤ 2 * (n - S.card) + 3 := by omega
  generalize n - S.card = g at *
  nlinarith

end MellaPasotti

#print axioms MellaPasotti.moment_bound
#print axioms MellaPasotti.card_gt_const_mul
#print axioms MellaPasotti.conjecture_fails
#print axioms MellaPasotti.conjecture_fails_odd
