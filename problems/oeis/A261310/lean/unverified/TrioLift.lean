import TrioBound
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}


def removed (S : Finset ℕ) (r : ℕ) :=
  insert (r*r) ((moduli S (H*r)) ∪ (moduli S H).image (r*·))

variable (f : Frame S r)
include f

theorem removed_count : (removed S r).card ≤ 5 := by
  have hh : ∀ t, (moduli S t).card ≤ 2 := fun _ => card_image_le.trans f.few
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  exact Nat.add_le_add_right (Nat.add_le_add (hh _) (card_image_le.trans (hh _))) _

theorem removed_size (hx : x ∈ removed S r) :
    (3*L)*(removed S r).card*r < x := by
  have hh : (3*L)*(removed S r).card*r < H*r := by
    apply Nat.mul_lt_mul_of_pos_right _ f.top.pos
    exact (Nat.mul_le_mul_left _ (removed_count f)).trans_lt (by decide)
  apply hh.trans_le
  rcases mem_insert.mp hx with rfl|hv
  · exact Nat.mul_le_mul_right _ (le_trans (by decide : H ≤ 2^153) f.big)
  rcases mem_union.mp hv with hm|hm
  · exact (f.power_info hm).1.le
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  rw [mul_comm H]
  exact Nat.mul_le_mul_left _ (f.power_info hp).1.le

theorem remain (hx : usesPrimes (insert r S) x) (he : ∀ d ∈ removed S r, ¬d ∣ x) :
    within S r x := by
  refine ⟨hx,?_,fun d hd => he d (mem_insert_of_mem (mem_union_left _ hd))⟩
  rintro ⟨u,rfl⟩
  have hu : low S H u := fun d hd h =>
    he _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hd))) (mul_dvd_mul_left _ h)
  have hn : ¬r ∣ u := fun h => he _ (mem_insert_self _ _) (mul_dvd_mul_left _ h)
  rw [mul_comm r u]
  apply Nat.mul_le_mul_right
  by_cases h : 1 < u
  · have hf : usesPrimes S u :=
      no_r (fun p hp hd => hx p hp (hd.trans (dvd_mul_left _ _))) hn
    have ht := f.mass_info (t:=H) (by decide)
    exact (Nat.le_of_dvd ht.1 (f.limited_dvd h hf hu)).trans ht.2
  unfold H;omega

theorem three_runs {b n : ℕ} (h : Cycle b n) :
    shortRuns b n (usesPrimes (insert r S)) (18*L) := by
  intro u t hu hut ht hf
  have hh : shortRuns b n (usesPrimes (insert r S)) (3*L*((removed S r).card+1)) := by
    apply h.extend_many (d:=r) (f.within_runs h) _ _ (fun _ hx => removed_size f hx)
    · intro x hx
      by_cases hv : ∃ d ∈ removed S r, d ∣ x
      · exact Or.inr hv
      push Not at hv
      exact Or.inl (remain f hx hv)
    · intro x hx he
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hx.ne'
      refine ⟨_,hp.one_lt,?_,hd⟩
      rcases mem_insert.mp (he _ hp hd) with rfl|ha
      · exact le_rfl
      exact (f.good _ ha).2.le
  apply lt_of_lt_of_le (hh u t hu hut ht hf)
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left (3*L) (Nat.add_le_add_right (removed_count f) 1)).trans (by decide)) _

end ZeroSpacing.Trio
