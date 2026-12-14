import concentration
import series

open OMA.S_oeis_a234429
namespace A234429

lemma moment_sample (i : ℕ) : ∃ s : ℕ, IsTerm s ∧
    9*(1000000000*(i+1)^4)<s+1000000000*(i+1)^3 ∧
    s<9*(1000000000*(i+1)^4)+1000000000*(i+1)^3 := by
  let C : ℕ := 1000000000
  let r := i+1
  let k := C*r^4
  let T := C*r^3
  have hr : 0<r := Nat.succ_pos _
  have hk : 5≤k := by dsimp [k,C]; have := pow_pos hr 4; omega
  have hshift : k-5+5=k := by omega
  have h : 400000000*(k-5+5)^3<T^4 := by
    rw [hshift]
    dsimp [k,T,C]
    ring_nf
    gcongr
    decide
  obtain ⟨p,hp,hp'⟩ := nearby_prime_square (k-5) T h
  have hk' : ((k-5:ℕ):ℤ)+5=(k:ℤ) := by omega
  rw [hk'] at hp'
  have ho := abs_lt.mp hp'
  refine ⟨_,⟨p,hp,rfl⟩,?_,?_⟩
  · change 9*k<_+T
    omega
  · change _<9*k+T
    omega

lemma samples_strict {f : ℕ → ℕ}
    (h : ∀ i, 9*(1000000000*(i+1)^4)<f i+1000000000*(i+1)^3 ∧
      f i<9*(1000000000*(i+1)^4)+1000000000*(i+1)^3) : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hu := (h i).2
  have hd := (h (i+1)).1
  have hsep : 9*(1000000000*(i+1)^4)+1000000000*(i+1)^3+
      1000000000*(i+1+1)^3 ≤ 9*(1000000000*(i+1+1)^4) := by
    ring_nf; omega
  omega

lemma term_set_infinite : (Set.ofPred IsTerm).Infinite := by
  choose f hmem hl hu using moment_sample
  exact (Set.infinite_range_of_injective
    (samples_strict (fun i => ⟨hl i,hu i⟩)).injective).mono (by
      rintro _ ⟨i,rfl⟩; exact hmem i)

theorem quartic_bound (i : ℕ) : a (i+1) ≤ 10000000000*(i+1)^4 := by
  choose f hmem hl hu using moment_sample
  have hm := samples_strict (fun i => ⟨hl i,hu i⟩)
  have hn : Nat.nth IsTerm i ≤ f i := Nat.nth_le_of_strictMonoOn_of_mapsTo (p := IsTerm) f
    (fun k _ => hmem k) (hm.strictMonoOn _)
  have hh := (hu i).le
  have ep : (i+1)^3 ≤ (i+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  change Nat.nth IsTerm i ≤ _
  omega

lemma tail_step (k : ℕ) : a (k+4)+3 ≤ a (k+1+4) := by
  have hmono := Nat.nth_strictMono term_set_infinite
  have hi : a (k+4)<a (k+1+4) := hmono (Nat.lt_succ_self (k+3))
  have hbase : 10 ≤ a (k+4) :=
    first_five.2.2.2.1 ▸ (hmono.monotone (show 3≤k+3 by omega))
  have h1 := prime_square_allowed _ (Nat.nth_mem_of_infinite term_set_infinite (k+3))
  have h2 := prime_square_allowed _ (Nat.nth_mem_of_infinite term_set_infinite (k+1+3))
  change allowed (a (k+4)) at h1
  change allowed (a (k+1+4)) at h2
  unfold allowed at h1 h2
  omega

theorem tail_lower_bound (k : ℕ) : 10+3*k ≤ a (k+4) := by
  induction k with
  | zero => exact first_five.2.2.2.1.ge
  | succ k ih => have := tail_step k; omega

theorem excess_monotone : Monotone (fun k : ℕ => a (k+4)-(10+3*k)) := by
  apply monotone_nat_of_le_succ
  intro k
  have := tail_step k
  omega
end A234429
