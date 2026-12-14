import Bounds
open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def shortRuns (b n : ℕ) (A : ℕ → Prop) (L : ℕ) :=
  ∀ u t, b < u → u ≤ t → t ≤ n →
    (∀ i, u ≤ i → i < t → 1 < g i → A (g i)) → J t < J u + L

theorem shortRuns.bound {b n L : ℕ} {A : ℕ → Prop} (h : shortRuns b n A L)
    {u t : ℕ} (hu : b < u) (hut : u ≤ t) (ht : t ≤ n)
    (E : Finset ℕ) (he : ∀ i ∈ E, u ≤ i ∧ i < t)
    (ha : ∀ i, u ≤ i → i < t → 1 < g i → i ∉ E → A (g i)) :
    J t < J u + L*(E.card+1) := by
  induction hcE : E.card using Nat.strong_induction_on generalizing E t with
  | h c ih =>
    by_cases hn : E.Nonempty
    · let j := E.max' hn
      have hj : j ∈ E := max'_mem _ _
      obtain ⟨huj,hjt⟩ := he j hj
      have hv : J t < J (j+1)+L := by
        apply h _ _ (by omega) hjt ht
        intro i hi hit hg
        exact ha i (by omega) hit hg (fun hi' => by
          have hhi : i ≤ j := le_max' _ _ hi'
          omega)
      have hc := card_erase_of_mem hj
      have hpos := card_pos.mpr hn
      have hh := ih (E.erase j).card (by omega) huj (by omega) (E.erase j)
        (fun i hi => by
          have hi' : i ∈ E := mem_of_mem_erase hi
          have hhi : i ≤ j := le_max' _ _ hi'
          exact ⟨(he i hi').1,lt_of_le_of_ne hhi (mem_erase.mp hi).1⟩)
        (fun i hi hij hg hi' => ha i hi (hij.trans hjt) hg
          (fun he' => hi' (mem_erase.mpr ⟨hij.ne,he'⟩))) rfl
      rw [show (E.erase j).card+1=c by omega] at hh
      rw [Nat.mul_succ]
      rw [J.eq_2 j] at hv
      split at hv <;> omega
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at hcE
      subst c
      simpa using h u t hu hut ht (fun i hi hit hg => ha i hi hit hg (fun hv => hn ⟨i,hv⟩))

theorem choose_jumps {b n k : ℕ} (hk : k ≤ K b n) (hn : b < n) :
    ∃ t, b < t ∧ t ≤ n ∧ J t = J (b+1)+k := by
  unfold K at hk
  have hs := jmono (show b+1 ≤ n from hn)
  let f := fun t => J t ≤ J (b+1)+k
  let t := Nat.findGreatest f n
  have hu : f (b+1) := Nat.le_add_right _ _
  have ht : b+1 ≤ t := Nat.le_findGreatest hn hu
  have htn : t ≤ n := Nat.findGreatest_le _
  have hle : J t ≤ J (b+1)+k := Nat.findGreatest_spec (P:=f) hn hu
  refine ⟨t,ht,htn,?_⟩
  by_cases he : t=n
  · rw [he] at hle ⊢; omega
  have hx : ¬ f (t+1) := Nat.findGreatest_is_greatest (P:=f) (Nat.lt_succ_self t) (by omega)
  unfold f at hx
  rw [J.eq_2 t] at hx
  split at hx <;> omega


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem local_slots {A : ℕ → Prop} {L d : ℕ} (ha : shortRuns b n A L)
    (hd : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i)
    (S : Finset ℕ) (hs : ∀ r ∈ S, d*(L*(S.card+1)) ≤ r)
    (hu : ∀ i ∈ events b n, A (g i) ∨ ∃ r ∈ S, r ∣ g i) :
    K b n < L*(S.card+1) := by
  by_contra! hk
  obtain ⟨t,ht,htn,hjt⟩ := choose_jumps hk h.lt
  have hev (i) (hi : i ∈ events b t) : i ∈ events b n := by
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_events.mp hi
    exact mem_events.mpr ⟨⟨h1,h2.trans_le htn⟩,h3⟩
  have hgap {i j r : ℕ} (hr : r ∈ S) (hi : i ∈ events b t) (hj : j ∈ events b t)
      (hri : r ∣ g i) (hrj : r ∣ g j) (hij : i < j) : False := by
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_events.mp hi
    obtain ⟨⟨h4,h5⟩,h6⟩ := mem_events.mp hj
    have hel := h.elapsed (d:=d) h1 hij.le (h5.trans_le htn) h3 h6
      (fun x hx hxj hg => hd x (mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩))
    have hji := jmono (show b+1 ≤ i from h1)
    have hjj := jmono (show j+1 ≤ t from h5)
    rw [J.eq_2 j,if_pos h6] at hjj
    have hd' : 1 < d := by
      obtain ⟨q,hq,hl,_⟩ := hd i (hev i hi)
      omega
    have hx := Nat.mul_le_mul_right d (show J j+1 ≤ J i+L*(S.card+1) by omega)
    rw [Nat.add_mul,one_mul,Nat.add_mul, Nat.mul_comm (L*(S.card+1))] at hx
    have hh := spacing_dvd hri hrj hij
    have := hs r hr
    omega
  let hit := fun r => (events b t).filter fun i => r ∣ g i
  have hc (r) (hr : r ∈ S) : (hit r).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hri⟩ := mem_filter.mp hi
    obtain ⟨hj,hrj⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hgap hr hi hj hri hrj h)
    · exact h
    · exact False.elim (hgap hr hj hi hrj hri h)
  have he : (S.biUnion hit).card ≤ S.card :=
    card_biUnion_le.trans (by simpa using sum_le_sum hc)
  have hle := ha.bound (show b < b+1 by omega) ht htn (S.biUnion hit) (by
    intro i hi
    obtain ⟨r,hr,hi⟩ := mem_biUnion.mp hi
    exact (mem_events.mp (mem_filter.mp hi).1).1) (by
    intro i h1 h2 h3 h4
    have hv := mem_events.mpr ⟨⟨h1,h2⟩,h3⟩
    apply (hu i (hev i hv)).resolve_right
    rintro ⟨r,hr,hri⟩
    exact h4 (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hv,hri⟩⟩))
  have := Nat.mul_le_mul_left L (Nat.add_le_add_right he 1)
  omega


theorem finite_runs (F : Finset ℕ) : shortRuns b n (· ∈ F) (Word.bound F.card+1) := by
  intro u t hu hut ht ha
  obtain ⟨l,hw,hl,hg⟩ := h.word_between hu hut ht
  have hm := hw.size F (by
    intro r hr
    obtain ⟨i,h1,h2,h3,rfl⟩ := hg r hr
    exact ha i h1 h2 h3)
  omega

theorem sparse_factors {p q : ℕ} {F : Finset ℕ}
    (hs : bases b n ⊆ F)
    (hf : ∀ r ∈ F, p ≤ r ∧ r ≤ q)
    (hp : q*((Word.bound F.card+1)*(F.card^2+1)) ≤ p^2) :
    K b n < (Word.bound F.card+1)*(F.card^2+1) := by
  let S := (F ×ˢ F).image (fun a => a.1 * a.2)
  have hc : S.card ≤ F.card^2 := by
    apply card_image_le.trans
    rw [card_product,sq]
  have key {i r : ℕ} (hi : i ∈ events b n) (hr : Nat.Prime r) (hd : r ∣ g i) : r ∈ F :=
    hs (mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
      ⟨hr,hd,by have := (mem_events.mp hi).2; omega⟩⟩)
  have hd : ∀ i ∈ events b n, ∃ r, 1 < r ∧ r ≤ q ∧ r ∣ g i := by
    intro i hi
    obtain ⟨r,hr,hr'⟩ := Nat.exists_prime_and_dvd (mem_events.mp hi).2.ne'
    exact ⟨r,hr.one_lt,(hf _ (key hi hr hr')).2,hr'⟩
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc _))
  apply h.local_slots (h.finite_runs F) hd S
  · intro r hr
    obtain ⟨⟨a,c⟩,hh,rfl⟩ := mem_image.mp hr
    obtain ⟨ha,hc'⟩ := mem_product.mp hh
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc 1))).trans
    exact hp.trans (by rw [sq]; exact Nat.mul_le_mul (hf _ ha).1 (hf _ hc').1)
  intro i hi
  by_cases hv : Nat.Prime (g i)
  · exact .inl (key hi hv (dvd_refl _))
  right
  obtain ⟨r,hr,hr',hl⟩ := (Nat.not_prime_iff_exists_dvd_lt (mem_events.mp hi).2).mp hv
  obtain ⟨u,hu⟩ := hr
  have hu' : u ≠ 1 := by intro he; rw [he,mul_one] at hu; omega
  obtain ⟨r',hp',hd'⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  obtain ⟨u',hp'',hd''⟩ := Nat.exists_prime_and_dvd hu'
  have h1 := key hi hp' (hd'.trans (show r ∣ g i from ⟨u,hu⟩))
  have h2 := key hi hp'' (hd''.trans (show u ∣ g i by rw [hu]; exact dvd_mul_left _ _))
  exact ⟨r'*u',mem_image.mpr ⟨(r',u'),mem_product.mpr ⟨h1,h2⟩,rfl⟩,
    by rw [hu]; exact mul_dvd_mul hd' hd''⟩

theorem sparse_three {p q : ℕ} (hs : (bases b n).card ≤ 3)
    (hf : ∀ r ∈ bases b n, p ≤ r ∧ r ≤ q)
    (hp : q*280 ≤ p^2) : (X n).Prime := by
  have hle : (Word.bound (bases b n).card+1)*((bases b n).card^2+1) ≤ 280 := by
    generalize (bases b n).card = s at *
    interval_cases s <;> decide +kernel
  have hk := h.sparse_factors Subset.rfl hf ((Nat.mul_le_mul_left _ hle).trans hp)
  exact prime_of_tail_bound h (by omega)

end Cycle
end ZeroSpacing

