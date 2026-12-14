import R4bt
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}
variable {c : ℕ × ℕ} {F G : ℕ → ℕ} {a : Input} {U : ℕ → ℕ}
variable {A B : Finset ℕ}
variable {l v : ℕ}

def pairsAt (n J k K b Y v : ℕ) :=
  (free n J k K b Y).filter (fun d => ∃ h : d.Nonempty, slot n J k (d.max' h) = v)

def lastPrimes (n J k Y v : ℕ) (a : Finset ℕ) :=
  (bucket (pool 3 Y) (slot n J k) v).filter fun p => ∀ x ∈ a, x < p

theorem last_mem : p ∈ lastPrimes n J k Y v A ↔
    p ∈ pool 3 Y ∧ slot n J k p = v ∧ ∀ x ∈ A, x < p := by
  simp only [lastPrimes,mem_filter,bucket_mem,and_assoc]

theorem last_max (hp : ∀ x ∈ A, x < p) :
    (insert p A).max' (insert_nonempty ..) = p :=
  (max'_eq_iff ..).mpr ⟨mem_insert_self ..,fun x hx =>
    (mem_insert.mp hx).elim (fun h => h.le) (fun h => (hp _ h).le)⟩

theorem make_pair (hv : v ≤ b) (ha : A ∈ free n J k K (b-v) Y)
    (hp : p ∈ lastPrimes n J k Y v A) : insert p A ∈ pairsAt n J k (K+1) b Y v := by
  obtain ⟨hs,hc,hl⟩ := free_mem.mp ha
  obtain ⟨he,hj,ht⟩ := last_mem.mp hp
  have hu : p ∉ A := fun h => (ht p h).false
  refine mem_filter.mpr ⟨free_mem.mpr ⟨insert_subset he hs,by rw [card_insert_of_notMem hu,hc],?_⟩,
    insert_nonempty ..,by rw [last_max ht,hj]⟩
  rw [bin,sum_insert hu,hj,← bin,hl,Nat.add_sub_of_le hv]

theorem pair_parts (hd : d ∈ pairsAt n J k (K+1) b Y v) :
    ∃ A ∈ free n J k K (b-v) Y, ∃ p ∈ lastPrimes n J k Y v A, insert p A = d := by
  obtain ⟨hd,hh,hv⟩ := mem_filter.mp hd
  obtain ⟨hs,hc,hl⟩ := free_mem.mp hd
  let p := d.max' hh
  have hp := max'_mem d hh
  refine ⟨d.erase p,free_mem.mpr ⟨(erase_subset ..).trans hs,?_,?_⟩,
    p,last_mem.mpr ⟨hs hp,hv,max_erase_lt hh⟩,insert_erase hp⟩
  · rw [card_erase_of_mem hp,hc,Nat.add_sub_cancel]
  · have he := sum_erase_add _ (slot n J k) hp
    change bin n J k (d.erase p) + slot n J k p = bin n J k d at he
    rw [hl,show slot n J k p = v from hv] at he
    omega


def primeError (n H r D p : ℕ) :=
  ∑ i ∈ range H, if D ∣ Sift.residual n (r+3*i) then
    rate n p - (if p ∣ Sift.residual n (r+3*i) then 1 else 0) else 0

def mixed (n H r J k K b Y v : ℕ) :=
  ∑ a ∈ free n J k K (b-v) Y, ∑ p ∈ lastPrimes n J k Y v a,
    primeError n H r (modulus a) p

theorem insert_inj {A' : Finset ℕ} (hp : ∀ x ∈ A, x < p) (hq : ∀ x ∈ A', x < q)
    (he : insert p A = insert q A') : A = A' ∧ p = q := by
  have h₁ := last_max hp
  simp only [he] at h₁
  have h₂ := h₁.symm.trans (last_max hq)
  subst q
  have he' := congrArg (fun x : Finset ℕ => x.erase p) he
  rw [erase_insert (fun h => (hp p h).false),erase_insert (fun h => (hq p h).false)] at he'
  exact ⟨he',rfl⟩

theorem sum_last (hy : Y ≤ 8*n+1) (hv : v ≤ b) (H r J k K : ℕ) :
    mixed n H r J k K b Y v =
      ∑ d ∈ pairsAt n J k (K+1) b Y v, pivot n H r d := by
  rw [mixed,sum_sigma' (σ:=fun _ => ℕ)]
  refine sum_bij (fun x _ => insert x.2 x.1)
    (fun x hx => make_pair hv (mem_sigma.mp hx).1 (mem_sigma.mp hx).2) ?_ ?_ ?_
  · rintro ⟨A,p⟩ hx ⟨B,q⟩ hy he
    have hh : A=B ∧ p=q := insert_inj (last_mem.mp (mem_sigma.mp hx).2).2.2
      (last_mem.mp (mem_sigma.mp hy).2).2.2 he
    obtain ⟨rfl,rfl⟩ := hh
    rfl
  · intro d hd
    obtain ⟨A,hA,p,hp,he⟩ := pair_parts hd
    exact ⟨⟨A,p⟩,mem_sigma.mpr ⟨hA,hp⟩,he⟩
  intro x hx
  obtain ⟨hA,hp⟩ := mem_sigma.mp hx
  have hs : x.1 ⊆ ground n := by
    intro p hh
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pool.mp ((free_mem.mp hA).1 hh)
    exact mem_pool.mpr ⟨h₁,h₂,h₃.trans hy,h₄⟩
  rw [pivot_insert (last_mem.mp hp).2.2,primeError]
  refine sum_congr rfl fun i _ => ?_
  rw [sample,seen_value hs]
  split <;> simp [seen]


def lastSlot (n J k : ℕ) (d : Finset ℕ) :=
  if h : d.Nonempty then slot n J k (d.max' h) else 0

theorem last_range (hy : Y ≤ 8*n+1) (hd : d ∈ free n J k (K+1) b Y) :
    lastSlot n J k d ∈ range (min (base n J) (b+1)) := by
  obtain ⟨hs,hc,he⟩ := free_mem.mp hd
  have hh := card_pos.mp (by omega : 0 < d.card)
  have hp := max'_mem d hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pool.mp (hs hp)
  rw [lastSlot,dif_pos hh,mem_range,lt_min_iff]
  refine ⟨Nat.lt_succ_of_le (slot_le (mem_pool.mpr ⟨h₁,h₂,h₃.trans hy,h₄⟩) J k),?_⟩
  rw [← he]
  exact Nat.lt_succ_of_le (single_le_sum (f:=slot n J k) (fun _ _ => Nat.zero_le _) hp)

theorem last_fiber (n J k K b Y v : ℕ) :
    (free n J k (K+1) b Y).filter (fun d => lastSlot n J k d = v) =
      pairsAt n J k (K+1) b Y v := by
  ext d
  rw [pairsAt,mem_filter,mem_filter]
  by_cases hd : d ∈ free n J k (K+1) b Y
  · have hh := card_pos.mp (show 0 < d.card by rw [(free_mem.mp hd).2.1]; omega)
    rw [lastSlot,dif_pos hh]
    exact ⟨fun h => ⟨h.1,hh,h.2⟩,fun h => ⟨h.1,h.2.choose_spec⟩⟩
  simp [hd]

theorem pulse_eq (hy : Y ≤ 8*n+1) (H r J k K b : ℕ) :
    pulse n H r J k (K+1) b Y =
      ∑ v ∈ range (min (base n J) (b+1)), (-1:ℝ)^k * mixed n H r J k K b Y v := by
  rw [pulse,← sum_fiberwise_of_maps_to (show ∀ d ∈ free n J k (K+1) b Y,
    lastSlot n J k d ∈ range (min (base n J) (b+1)) from fun _ hd => last_range hy hd),mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [last_fiber,sum_last hy (Nat.le_of_lt_succ (lt_min_iff.mp (mem_range.mp hv)).2)]

end
end Moments


end A262954
