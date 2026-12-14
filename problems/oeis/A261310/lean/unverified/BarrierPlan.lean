import GapPair
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M U W k a : ℕ} {F : Finset ℕ} {A : ℕ → Prop}

theorem skip_holes (hqt : q.Coprime t) (hk : k ≤ q) (hf : F.card < k) (a : ℕ) :
    ∃ i < k, (a+t*i)%q ∉ F := by
  let f := fun i => (a+t*i)%q
  have hin : Set.InjOn f ↑(range k) := by
    intro x hx y hy hxy
    have he : a+t*x ≡ a+t*y [MOD q] := hxy
    have ht : t*x ≡ t*y [MOD q] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he
    exact (ht.cancel_left_of_coprime hqt).eq_of_lt_of_lt ((mem_range.mp hx).trans_le hk)
      ((mem_range.mp hy).trans_le hk)
  by_contra! hn
  have hs : (range k).image f ⊆ F := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hn x (mem_range.mp hx)
  have := card_le_card hs
  rw [card_image_of_injOn hin,card_range] at this
  omega

structure BarrierPlan (A : ℕ → Prop) (q a U W k : ℕ) (F : Finset ℕ) : Prop where
  width : W ≤ 2*U
  size : F.card < k
  choices : k ≤ q
  bounded : ∀ {c l}, Word c l → (∀ r ∈ l, A r) → distance l ≤ W
  blocked : ∀ {c l z}, Word c l → (∀ r ∈ l, A r) →
    U < distance l → (z=0 ∨ z+1=distance l) → (c+10*z+a)%q ∈ F

theorem BarrierPlan.choose (f : BarrierPlan A q a U W k F) (hm : 0<M) (hp : M.Coprime 10)
    (hn : q.Coprime (10*M)) (c : ℕ) :
    ∃ z<k*M, M ∣ c+10*z ∧ (c+10*z+a)%q ∉ F := by
  obtain ⟨z,hz,hd⟩ := negative_residue hm hp c
  obtain ⟨i,hi,hb⟩ := skip_holes hn f.choices f.size (c+10*z+a)
  refine ⟨z+M*i,?_,?_,?_⟩
  · have := Nat.mul_le_mul_right M hi
    rw [Nat.succ_mul,mul_comm i] at this
    omega
  · rw [show c+10*(z+M*i)=(10*z+c)+M*(10*i) by ring]
    exact dvd_add hd (dvd_mul_right _ _)
  rwa [show c+10*(z+M*i)+a=(c+10*z+a)+10*M*i by ring]


theorem BarrierPlan.pay (f : BarrierPlan A q a U W k F) (h : Word c u)
    (hl : ∀ x ∈ u, A x) (hz : M ∣ c+10*z) (hb : (c+10*z+a)%q ∉ F)
    (hd : t ∣ c+10*distance u-10) (hp : t.Coprime 10) (ht : U≤t ∧ t ∣ M)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : U≤r ∧ r ∣ M) :
    distance u ≤ z := by
  have h₁ := Nat.dvd_sub (hr.2.trans hz) he
  rw [Nat.add_sub_cancel_left] at h₁
  have h₂ := hq.dvd_of_dvd_mul_left h₁
  have h₃ := Nat.dvd_sub hd (ht.2.trans hz)
  rw [show c+10*distance u-10-(c+10*z)=10*(distance u-z-1) by omega] at h₃
  have h₄ := hp.dvd_of_dvd_mul_left h₃
  have hv := (f.bounded h hl).trans f.width
  by_contra! hn
  have hw : z=0 ∨ U ≤ z := by
    by_cases h0 : z=0
    · exact .inl h0
    exact .inr (hr.1.trans (Nat.le_of_dvd (by omega) h₂))
  have hu : z+1=distance u ∨ U ≤ distance u-z-1 := by
    by_cases h0 : z+1=distance u
    · exact .inl h0
    exact .inr (ht.1.trans (Nat.le_of_dvd (by omega) h₄))
  have := h.not_one
  exact hb (f.blocked h hl (by omega) (by omega))

theorem plan_front (hl : ∀ r ∈ l, A r ∨ (U≤r ∧ r ∣ M)) :
    (∀ r ∈ l, A r) ∨ ∃ u r v, l=u++r::v ∧
        (∀ t ∈ u, A t) ∧ (U≤r ∧ r ∣ M) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases hl x (by simp) with hx|hx
    · rcases ih (fun t ht => hl t (by simp [ht])) with ha|⟨u,r,v,he,hu,hr⟩
      · left
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hx
        exact ha t ht
      right
      refine ⟨x::u,r,v,by rw [he];rfl,?_,hr⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hx
      exact hu t ht
    exact .inr ⟨[],x,l,rfl,by simp,hx⟩

theorem BarrierPlan.chain (f : BarrierPlan A q a U W k F) (h : Word c l) (hl : ∀ x ∈ l, A x ∨ (U≤x ∧ x ∣ M))
    (hz : M ∣ c+10*z) (hb : (c+10*z+a)%q ∉ F)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : (U≤r ∧ r ∣ M)) :
    distance l ≤ z+W := by
  induction len : l.length using Nat.strong_induction_on generalizing l c z r with
  | h len ih =>
    rcases plan_front hl with hs|⟨u,t,v,rfl,hu,ht⟩
    · have := f.bounded h hs;omega
    rw [List.length_append,List.length_cons] at len
    obtain ⟨h₁,h₂⟩ := h.split
    have hd' := h₂.previous_dvd
    cases h₂ with
    | link _ hc hd hp hv =>
      have ha := f.pay h₁ hu hz hb hd hp ht he hq hr
      have he₁ : c+10*distance u+10*(z-distance u)=c+10*z := by omega
      have hz₁ : M ∣ c+10*distance u+10*(z-distance u) := by rwa [he₁]
      obtain ⟨h₃,h₄⟩ := can_pay hz₁ hc hd hp ht.2
      have he₂ : c+10*distance u+10*(t-1)+10*(z-distance u-(t-1))=c+10*z := by omega
      have hh := ih v.length (by omega) hv (fun x hx => hl x (by simp [hx])) h₄
        (by rw [he₂];exact hb) hd' hp ht rfl
      rw [show distance (u++t::v)=distance u+(t-1)+distance v by simp [distance,add_assoc]]
      omega

theorem BarrierPlan.bound (f : BarrierPlan A q a U W k F) (h : Word c l) (hl : ∀ x ∈ l, A x ∨ (U≤x ∧ x ∣ M))
    (hm : 0<M) (hp : M.Coprime 10) (hn : q.Coprime (10*M)) :
    distance l < k*M+2*W := by
  rcases plan_front hl with hs|⟨u,t,v,rfl,hu,ht⟩
  · have := f.bounded h hs;have := Nat.mul_pos (Nat.zero_lt_of_lt f.size) hm;omega
  obtain ⟨h₁,h₂⟩ := h.split
  have hx := f.bounded h₁ hu
  obtain ⟨z,hz,hm',hb⟩ := f.choose hm hp hn (c+10*distance u)
  have hd' := h₂.previous_dvd
  cases h₂ with
  | link _ hc hd hp hv =>
    obtain ⟨h₃,h₄⟩ := can_pay hm' hc hd hp ht.2
    have hh := f.chain hv (fun x hx => hl x (by simp [hx])) h₄
      (by rwa [show c+10*distance u+10*(t-1)+10*(z-(t-1))=c+10*distance u+10*z by omega])
      hd' hp ht
    rw [show distance (u++t::v)=distance u+(t-1)+distance v by simp [distance,add_assoc]]
    omega



def pairTries (p : ℕ) := if p=3 then 3 else 5

theorem pair_plan (hp : 3≤p) (hq : p<q) (hq' : 5≤q)
    (hu : p≤U) (hw : q+2*p ≤ 2*U+3) :
    BarrierPlan (pairLetters p q) q (10*(p-2)) U (q+2*p-3) (pairTries p)
      (forbiddenPair p q) := by
  refine ⟨by omega,?_,?_,?_,?_⟩
  · have := forbidden_count p q
    unfold pairTries;split_ifs at * <;>omega
  · unfold pairTries;split <;> omega
  · intro c l h hl
    have := h.pair_bound (by omega : 1<p) hq hl;omega
  · intro c l z h hl hd hz
    exact h.pair_forbidden hp hq hl (hu.trans hd.le) hz

end ZeroSpacing.Word
