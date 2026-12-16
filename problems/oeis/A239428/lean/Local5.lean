import Local4
namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

def Bad (q : ℕ) := ∃ r < q, ∃ M : ℕ, ∀ n : ℕ, n%q=r → a n ≤ M

def rich (N L q : ℕ) :=
  (range q).filter fun r => L ≤ (bucket (good N (3*N)) q r).card

theorem thin_cost {q N L : ℕ} (hq : 0 < q) :
    ((good N (3*N)).filter (fun x => x%q ∉ rich N L q)).card ≤ q*L := by
  let R := range q \ rich N L q
  have he : ((good N (3*N)).filter (fun x => x%q ∉ rich N L q)).card =
      ∑ r ∈ R, (bucket (good N (3*N)) q r).card := by
    unfold bucket
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_congr (fun x _ => by simp [R,Nat.mod_lt x hq])
  rw [he]
  have hl : ∀ r ∈ R, (bucket (good N (3*N)) q r).card ≤ L := by
    intro r hr
    obtain ⟨hr,h'⟩ := mem_sdiff.mp hr
    exact (lt_of_not_ge (fun h => h' (mem_filter.mpr ⟨hr,h⟩))).le
  have hh := sum_le_card_nsmul R (fun r => (bucket (good N (3*N)) q r).card) L hl
  rw [smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans_eq (card_range q)))

theorem half_rich {r q M N L : ℕ} (hr : r < q) (hm : ∀ n : ℕ, n%q=r → a n ≤ M)
    (hs : 12*N*M < L^2) : 2*(rich N L q).card ≤ q := by
  let R := rich N L q
  have h₁ : R ⊆ range q := filter_subset .. 
  have h₂ : R.image (back q r) ⊆ range q := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have hinj : Set.InjOn (back q r) R := by
    intro x hx y hy he
    have hh := congrArg (back q r) he
    rwa [back_back hr (mem_range.mp (h₁ hx)),back_back hr (mem_range.mp (h₁ hy))] at hh
  have hd : Disjoint R (R.image (back q r)) := by
    rw [disjoint_left]
    intro y hy hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    have hh := bucket_sum (b := N) (u := 3*N) (back_add hr (mem_range.mp (h₁ hx)))
    apply hs.not_ge
    calc
      _ ≤ _ := (show L^2 ≤ (bucket (good N (3*N)) q x).card *
          (bucket (good N (3*N)) q (back q r x)).card by
        rw [sq]; exact Nat.mul_le_mul (mem_filter.mp hx).2 (mem_filter.mp hy).2)
      _ ≤ _ := hh
      _ ≤ ∑ _i ∈ classSums N (3*N) q r, 2*M := by
        apply sum_le_sum
        exact fun n hn => Nat.mul_le_mul_left _ (hm n (mem_filter.mp hn).2)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        have ht : (classSums N (3*N) q r).card ≤ 6*N := by
          apply (card_filter_le ..).trans
          rw [Nat.card_Ioc]
          omega
        nlinarith
  have hc := card_le_card (union_subset h₁ h₂)
  rw [card_union_of_disjoint hd,Finset.card_image_of_injOn hinj,card_range,← two_mul] at hc
  exact hc

theorem bad_half {q : ℕ} (h : Bad q) :
    ∀ᶠ Y : ℕ in atTop, 2*(rich (Y^50) (Y^30) q).card ≤ q := by
  obtain ⟨r,hr,M,hM⟩ := h
  filter_upwards [eventually_gt_atTop (12*M)] with Y hY
  apply half_rich hr hM
  have h₀ : 0 < Y := by omega
  have ht : 12*M < Y^10 := hY.trans_le (Nat.le_self_pow (by decide) Y)
  calc
    _ = Y^50*(12*M) := by ring
    _ < Y^50*Y^10 := Nat.mul_lt_mul_of_pos_left ht (by positivity)
    _ = _ := by ring

def removed (N L : ℕ) (U : Finset ℕ) :=
  U.biUnion fun q => (good N (3*N)).filter (fun x => x%q ∉ rich N L q)

def clean (N L q : ℕ) (U : Finset ℕ) :=
  (enters N).filter fun x => ∀ j ∈ range (q+1), x+j ∉ removed N L U

theorem removed_bound {U : Finset ℕ} (N L : ℕ) (hu : ∀ q ∈ U, 0 < q) :
    (removed N L U).card ≤ (∑ q ∈ U, q)*L := by
  rw [sum_mul]
  exact card_biUnion_le.trans (sum_le_sum fun q h => thin_cost (hu q h))

theorem clean_bound {U : Finset ℕ} (N L q : ℕ) (hu : ∀ p ∈ U, 0 < p) :
    (enters N).card ≤ (clean N L q U).card + (q+1)*(∑ p ∈ U, p)*L := by
  let D := (range (q+1)).biUnion fun j => (removed N L U).image (· - j)
  have hs : enters N ⊆ clean N L q U ∪ D := by
    intro x hx
    by_cases hh : ∀ j ∈ range (q+1), x+j ∉ removed N L U
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hh⟩)
    push Not at hh
    obtain ⟨i,hi,he⟩ := hh
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨x+i,he,by omega⟩⟩)
  apply ((card_le_card hs).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _i ∈ range (q+1), (∑ p ∈ U, p)*L)
  · apply sum_le_sum
    intro i _
    exact card_image_le.trans (removed_bound N L hu)
  · rw [sum_const,smul_eq_mul,card_range,mul_assoc]

theorem in_rich {N L q p x j : ℕ} {U : Finset ℕ} (hx : x ∈ clean N L q U)
    (hp : p ∈ U) (hj : j ≤ q) (hg : x+j ∈ good N (3*N)) :
    (x+j)%p ∈ rich N L p := by
  by_contra hn
  exact (mem_filter.mp hx).2 j (mem_range.mpr (by omega))
    (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hg,hn⟩⟩)

theorem gate_exists {N L q x : ℕ} {U : Finset ℕ}
    (hN : q ≤ N) (hq : q ∈ U) (hq' : 0 < q)
    (hr : 2*(rich N L q).card ≤ q) (hx : x ∈ clean N L q U) :
    ∃ j ∈ Icc 1 q, ∃ b : Bool, gateAt j b x := by
  obtain ⟨hl,hu,hp,_⟩ := enter_info (by omega) (mem_filter.mp hx).1
  by_contra! h
  have he : ∀ j ≤ q, intervalCount (x+j) = intervalCount x := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have ha : ¬ (x+(j+1)).Prime := h _ (mem_Icc.mpr ⟨by omega,hj⟩) false
      have hb : ¬ (2*(x+(j+1))-1).Prime := h _ (mem_Icc.mpr ⟨by omega,hj⟩) true
      have hh := step_eq (x+j) (by omega)
      rw [show 2*(x+j)+1=2*(x+(j+1))-1 by omega,add_assoc,if_neg ha,if_neg hb] at hh
      exact hh.trans (ih (by omega))
  have hc : (range q).card ≤ (rich N L q).card := by
    apply card_le_card_of_injOn (fun j => (x+j)%q)
    · intro j hj
      have hh := mem_range.mp hj
      apply in_rich hx hq hh.le
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(he _ hh.le).symm ▸ hp⟩
    · intro i hi j hj he
      exact (Nat.ModEq.add_left_cancel' x (show x+i ≡ x+j [MOD q] from he)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  rw [card_range] at hc
  omega
end A239428.Sift
