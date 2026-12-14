namespace A126326Certificate
open OMA.S_oeis_a126326

def divisorsIn (L : List ℕ) (n : ℕ) : Finset ℕ := L.toFinset.filter (fun x => x ∣ n)

theorem product_ne_of_divisors_bound (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hbound : ∏ x ∈ divisorsIn L n, x < n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n := by
  intro S hS he
  have hsub : S ⊆ divisorsIn L n := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨hS hx, ?_⟩
    rw [← he]
    exact Finset.dvd_prod_of_mem id hx
  have hle : (∏ x ∈ S, x) ≤ ∏ x ∈ divisorsIn L n, x :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (by intros; omega)
      (by
        intro x hx _
        exact hpos x (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1))
  omega

theorem power_ne_of_divMaxPow (L : List ℕ) (n : ℕ)
    (hpos : ∀ x ∈ L, 0 < x) (hrem : ∀ x ∈ L, n.divMaxPow x ≠ 1) :
    ∀ x ∈ L, ∀ k : ℕ, x ^ k ≠ n := by
  intro x hx k he
  apply hrem x hx
  rw [← he, Nat.divMaxPow_base_pow (by have := hpos x hx; omega)]

theorem cover_of_sumReach (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (h : SumReach L.toFinset n) : Covered L n := by
  rcases h with ⟨S,hS,he⟩
  refine Or.inl ⟨S,hS,?_,Or.inl he⟩
  by_contra hs
  have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
  simp [this] at he
  omega

theorem cover_product (L : List ℕ) (S : Finset ℕ) (n : ℕ)
    (hs : S ⊆ L.toFinset) (hne : S.Nonempty) (he : ∏ x ∈ S, x = n) :
    Covered L n := Or.inl ⟨S,hs,hne,Or.inr he⟩

theorem next_eq (L : List ℕ) (n : ℕ) (hn : 0 < n)
    (hnot : ¬ Covered L n) (hbelow : ∀ m, 0 < m → m < n → Covered L m) :
    OMA.S_oeis_a126326.next L = n := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hn,hnot⟩,?_⟩
  intro m hm
  by_contra h
  exact hm.2 (hbelow m hm.1 (by omega))

theorem next_eq_of_intervals (L : List ℕ) (xs : List (ℕ × ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 0 < n) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n)
    (hbelow : ∀ m, 0 < m → m < n → ¬ InIntervals m xs → Covered L m) :
    OMA.S_oeis_a126326.next L = n := by
  apply next_eq L n hn
  · rintro (⟨S,hS',hne,hs | hp⟩ | ⟨x,hx,k,hk,hpow'⟩)
    · exact hmiss ((hS n).mp ⟨S,hS',hs⟩)
    · exact hprod S hS' hp
    · exact hpow x hx k hpow'
  · intro m hm hmn
    by_cases h : InIntervals m xs
    · exact cover_of_sumReach L m hm ((hS m).mpr h)
    · exact hbelow m hm hmn h


def singletonIntervals (G : List ℕ) : List (ℕ × ℕ) := G.map fun g => (g,g)

theorem in_singletonIntervals (G : List ℕ) (n : ℕ) :
    InIntervals n (singletonIntervals G) ↔ n ∈ G := by
  induction G with
  | nil => simp [singletonIntervals, InIntervals]
  | cons g G ih =>
    simp only [singletonIntervals, List.map_cons, InIntervals, List.mem_cons] at *
    rw [ih]
    by_cases h : n ∈ G <;> simp [h] <;> omega

def fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ) : Prop :=
  match unionFast xs (singletonIntervals G) with
  | [] => False
  | (a,b)::_ => a = 0 ∧ n ≤ b+1

instance (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ) : Decidable (fillsBelow xs G n) := by
  unfold fillsBelow
  split <;> infer_instance

theorem mem_gap_of_fillsBelow (xs : List (ℕ × ℕ)) (G : List ℕ) (n m : ℕ)
    (h : fillsBelow xs G n) (hm : m < n) (hnot : ¬InIntervals m xs) : m ∈ G := by
  have hi : InIntervals m (unionFast xs (singletonIntervals G)) := by
    unfold fillsBelow at h
    split at h
    · contradiction
    · rename_i a b rest he
      rw [he]
      exact Or.inl ⟨by omega, by omega⟩
  rcases (in_unionFast xs (singletonIntervals G) m).mp hi with hi | hi
  · contradiction
  · exact (in_singletonIntervals G m).mp hi

def simpleGap (L : List ℕ) (n : ℕ) : Prop :=
  (n = 4 ∧ 2 ∈ L) ∨
  (∃ x ∈ L, x ≠ 2 ∧ n = 2*x ∧ 2 ∈ L) ∨
  (n = 350 ∧ 2 ∈ L ∧ 5 ∈ L ∧ 35 ∈ L)

instance (L : List ℕ) (n : ℕ) : Decidable (simpleGap L n) := by
  unfold simpleGap
  infer_instance

theorem simpleGap_covered (L : List ℕ) (n : ℕ) (h : simpleGap L n) : Covered L n := by
  rcases h with ⟨rfl,h2⟩ | ⟨x,hx,hne,rfl,h2⟩ | ⟨rfl,h2,h5,h35⟩
  · exact Or.inr ⟨2,h2,2,by decide,by decide⟩
  · apply cover_product L {2,x} (2*x)
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, List.mem_toFinset] using And.intro h2 hx
    · simp
    · simp [Finset.prod_pair (Ne.symm hne)]
  · apply cover_product L {2,5,35} 350
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, List.mem_toFinset] using And.intro h2 (And.intro h5 h35)
    · simp
    · decide

theorem product_ne_of_subsets (L : List ℕ) (n : ℕ)
    (h : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n) :
    ∀ S ⊆ L.toFinset, ∏ x ∈ S, x ≠ n := by
  intro S hS he
  apply h S _ he
  apply Finset.mem_powerset.mpr
  intro x hx
  refine Finset.mem_filter.mpr ⟨hS hx, ?_⟩
  rw [← he]
  exact Finset.dvd_prod_of_mem id hx

def stripCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, b, n => if n = 1 then false else if n % b = 0 then stripCheck fuel b (n/b) else true

theorem stripCheck_pow (fuel b k : ℕ) (hb : 0 < b) : stripCheck fuel b (b^k) = false := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    cases k with
    | zero => simp [stripCheck]
    | succ k =>
      simp only [stripCheck]
      split_ifs with h hmod
      · rfl
      · simp [pow_succ, Nat.mul_div_left, hb, ih]
      · simp [pow_succ] at hmod

theorem power_ne_of_stripCheck (L : List ℕ) (n fuel : ℕ) (hn : 1 < n)
    (hpos : ∀ x ∈ L, 0 < x)
    (hcheck : ∀ x ∈ L, x = 1 ∨ stripCheck fuel x n = true) :
    ∀ x ∈ L, ∀ k : ℕ, x^k ≠ n := by
  intro x hx k he
  rcases hcheck x hx with rfl | h
  · simp at he
    omega
  · rw [← he, stripCheck_pow fuel x k (hpos x hx)] at h
    contradiction

theorem next_cert (L : List ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S ∈ (divisorsIn L n).powerset, ∏ x ∈ S, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n := by
  apply next_eq_of_intervals L xs n hS (by omega) hmiss
    (product_ne_of_subsets L n hprod) (power_ne_of_stripCheck L n _ hn hpos hpow)
  intro m hm hmn hnot
  exact simpleGap_covered L m (hgaps m (mem_gap_of_fillsBelow xs G n m hfill hmn hnot))

theorem intervals_initial : ∀ m, SumReach ([1] : List ℕ).toFinset m ↔
    InIntervals m [(0,1)] := by
  have h0 : ∀ m, SumReach ∅ m ↔ InIntervals m [(0,0)] := by
    intro m
    simp [SumReach, InIntervals]
    omega
  have h := interval_step ∅ [(0,0)] h0 1 (by simp)
  have he : unionFast [(0,0)] (shiftIntervals 1 [(0,0)]) = [(0,1)] := by decide
  simpa [he] using h

def listSet (L : List ℕ) (h : L.Nodup) : Finset ℕ := ⟨L, Multiset.coe_nodup.mpr h⟩

theorem listSet_eq (L : List ℕ) (h : L.Nodup) : listSet L h = L.toFinset := by
  ext x
  simp [listSet]

theorem simpleGap_mono (L M : List ℕ) (hsub : ∀ x ∈ L, x ∈ M) (n : ℕ)
    (h : simpleGap L n) : simpleGap M n := by
  rcases h with ⟨hn,h2⟩ | ⟨x,hx,hne,hn,h2⟩ | ⟨hn,h2,h5,h35⟩
  · exact Or.inl ⟨hn,hsub 2 h2⟩
  · exact Or.inr (Or.inl ⟨x,hsub x hx,hne,hn,hsub 2 h2⟩)
  · exact Or.inr (Or.inr ⟨hn,hsub 2 h2,hsub 5 h5,hsub 35 h35⟩)

theorem next_cert_set (L : List ℕ) (S : Finset ℕ) (xs : List (ℕ × ℕ)) (G : List ℕ) (n : ℕ)
    (heq : S = L.toFinset) (hS : ∀ m, SumReach S m ↔ InIntervals m xs)
    (hn : 1 < n) (hpos : ∀ x ∈ L, 0 < x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ T ∈ (S.filter (fun x => x ∣ n)).powerset, ∏ x ∈ T, x ≠ n)
    (hpow : ∀ x ∈ L, x = 1 ∨ stripCheck (Nat.log2 n + 1) x n = true)
    (hgaps : ∀ g ∈ G, simpleGap L g) (hfill : fillsBelow xs G n) :
    OMA.S_oeis_a126326.next L = n := by
  subst S
  exact next_cert L xs G n hS hn hpos hmiss hprod hpow hgaps hfill

end A126326Certificate
