import CapPairs
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d u : ℕ} {l w : List ℕ}

def mass (v : ℕ) (l : List ℕ) := (l.map (fun x => min x v)).sum

def bill (d v : ℕ) (l : List ℕ) :=
  (l.map (fun x => if d ∣ x then min d v else 0)).sum

theorem mass_cons : mass v (x::l) = min x v + mass v l := by simp [mass]

theorem bill_cons : bill d v (x::l) = (if d ∣ x then min d v else 0) + bill d v l := by
  simp [bill]

theorem charge_future (hl : Logbook u t l) (hu : u ≤ t) (ht : t ≤ y) (hd : d ∣ g y) :
    u + bill d v l ≤ y := by
  induction hl generalizing y with
  | nil => simpa [bill] using hu.trans ht
  | @step t i l hi hit hg he hw prev ih =>
    rw [bill_cons]
    split
    next h =>
      have hh := spacing_dvd h hd (hit.trans_le ht)
      have := ih hi le_rfl h
      omega
    next => simpa using ih hi (hit.le.trans ht) hd

theorem charge_span (hl : Logbook u t l)
    (hs : ∀ i, u ≤ i → i < t → 1 < g i → i ≤ u+v) :
    bill d v l ≤ 2*v := by
  induction hl with
  | nil => simp [bill]
  | @step t i l hi hit hg he hw prev ih =>
    rw [bill_cons]
    split
    next h =>
      have := charge_future (v:=v) prev hi le_rfl h
      have := hs i hi hit hg
      omega
    next => simpa using ih (fun j hj hj' hg' => hs j hj (hj'.trans hit) hg')

theorem billed (hf : ∀ x ∈ l, ∃ d ∈ A, d ∣ x ∧ min x v ≤ d) :
    mass v l ≤ ∑ d ∈ A, bill d v l := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    obtain ⟨d,hd,hx,hv⟩ := hf x (by simp)
    simp only [mass_cons,bill_cons,sum_add_distrib]
    apply Nat.add_le_add _ (ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)))
    apply le_trans _ (single_le_sum (f:=fun i => if i ∣ x then min i v else 0)
      (fun _ _ => Nat.zero_le _) hd)
    rw [if_pos hx]
    omega


theorem mass_span (hl : Logbook u t l) (h : Word c l) (hh : 2 ≤ l.length)
    (hs : ∀ i, u ≤ i → i < t → 1 < g i → i ≤ u+v)
    (ha : ∀ x ∈ l, usesPrimes A x) (hc : A.card ≤ 3) (hm : v ≤ 2^m) :
    mass v l ≤ (1+3*(m+1))^2*(2*v) := by
  apply (billed (A:=pairs A m) ?_).trans
  · apply le_trans (b:=∑ _d ∈ pairs A m, 2*v)
    · exact sum_le_sum fun d _ => charge_span hl hs
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((pairs_card A m).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _) 2))
  intro x hx
  obtain ⟨hx',y,hy,hy',hxy⟩ := nearby h hh hx
  have hd := ha y hy _ (Nat.minFac_prime hy'.ne') (Nat.minFac_dvd _)
  exact cover hx' (Word.erase_middle hxy (ha x hx)) (erase_subset _ _)
    (by rw [card_erase_of_mem hd];omega) hm

end ZeroSpacing.Density

