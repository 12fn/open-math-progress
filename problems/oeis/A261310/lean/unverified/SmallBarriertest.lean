import RateMass
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M : ℕ}

theorem can_pay (hz : M ∣ c+10*z) (hc : 10 ≤ c)
    (hd : t ∣ c-10) (hp : t.Coprime 10) (ht : t ∣ M) :
    t-1 ≤ z ∧ M ∣ (c+10*(t-1))+10*(z-(t-1)) := by
  have hh := Nat.dvd_sub (ht.trans hz) hd
  rw [show c+10*z-(c-10)=10*(z+1) by omega] at hh
  have := Nat.le_of_dvd (Nat.succ_pos z) (hp.dvd_of_dvd_mul_left hh)
  refine ⟨by omega,?_⟩
  rwa [show c+10*(t-1)+10*(z-(t-1))=c+10*z by omega]

theorem gap_pay (hz : M ∣ c+10*z)
    (hd : t ∣ c+10*d-10) (hp : t.Coprime 10) (ht : t ∣ M)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : r ∣ M)
    (hv : d < r) (hw : d < t) (hn : d ≠ 1) :
    d ≤ z ∧ M ∣ (c+10*d)+10*(z-d) := by
  have hl : d ≤ z := by
    by_contra! hh
    have h₁ := Nat.dvd_sub (hr.trans hz) he
    rw [Nat.add_sub_cancel_left] at h₁
    have h₀ : z=0 := by
      by_contra! h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (hq.dvd_of_dvd_mul_left h₁)
      omega
    rw [h₀,mul_zero,add_zero] at hz
    have h₂ := Nat.dvd_sub hd (ht.trans hz)
    rw [show c+10*d-10-c=10*(d-1) by omega] at h₂
    have := Nat.le_of_dvd (by omega : 0<d-1) (hp.dvd_of_dvd_mul_left h₂)
    omega
  refine ⟨hl,?_⟩
  rwa [show c+10*d+10*(z-d)=c+10*z by omega]


theorem gap_chain (h : Word c l)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t ∧ t ∣ M)
    (hr : r ∈ S) (hp : r.Coprime 10) (hd : r ∣ c) (hz : M ∣ c+10*z) :
    distance l < z+m := by
  induction len : l.length using Nat.strong_induction_on generalizing l c r z with
  | h len ih =>
    rcases h.first_large hs with hu | ⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
    · omega
    have hd' := hw.previous_dvd
    cases hw with
    | link ht hc' ht' hp' hv =>
      obtain ⟨ha,hb⟩ := hs' t h3
      obtain ⟨hu,hv'⟩ := hs' r hr
      obtain ⟨h₁,h₂⟩ := gap_pay hz ht' hp' hb hd hp hv' (h1.trans_le hu) (h1.trans_le ha) h2
      obtain ⟨h₃,h₄⟩ := can_pay h₂ hc' ht' hp' hb
      have := ih v.length (by omega) hv (hs.inside h6) h3 hp' hd' h₄ rfl
      omega

theorem barrier (h : Word c l) (hs : smallOffsets S m l)
    (hs' : ∀ t ∈ S, m ≤ t ∧ t ∣ M) (hm : 0 < M) (hp : M.Coprime 10) :
    distance l+2 < M+2*m := by
  rcases h.first_large hs with hu|⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
  · omega
  have hd' := hw.previous_dvd
  obtain ⟨z,hz,hdv⟩ := negative_residue hm hp (c+10*d)
  rw [add_comm] at hdv
  cases hw with
  | link ht hc ht' hp' hv =>
    obtain ⟨h₁,h₂⟩ := can_pay hdv hc ht' hp' (hs' t h3).2
    have := hv.gap_chain (hs.inside h6) hs' h3 hp' hd' h₂
    omega



theorem barrier_lcm (hs : ∀ t ∈ S, t.Coprime 10) : (S.lcm id).Coprime 10 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [Finset.lcm_insert]
    change (Nat.lcm t (S.lcm id)).Coprime 10
    exact ((hs t (by simp)).mul_left (ih (fun r hr => hs r (by simp [hr])))).of_dvd_left
      (Nat.lcm_dvd_mul _ _)

theorem barrier_reduced (h : Word c l) (hs : smallOffsets S m l)
    (hs' : ∀ t ∈ S, m ≤ t ∧ t ∣ M ∧ t.Coprime 10) (hm : 0 < M) :
    distance l+2 < M+2*m := by
  have hd : S.lcm id ∣ M := Finset.lcm_dvd (fun t ht => (hs' t ht).2.1)
  have hp := barrier_lcm (S:=S) (fun t ht => (hs' t ht).2.2)
  have hh := h.barrier hs (fun t ht => ⟨(hs' t ht).1,Finset.dvd_lcm (f:=id) ht⟩)
    (Nat.pos_of_dvd_of_pos hd hm) hp
  exact hh.trans_le (Nat.add_le_add_right (Nat.le_of_dvd hm hd) _)

theorem segment_word (h : Word c l) (hu : segmentOf u l) : ∃ d, Word d u := by
  obtain ⟨v,w,rfl⟩ := hu
  rw [List.append_assoc] at h
  exact ⟨_,h.split.2.split.1⟩

theorem letter_info (h : Word c l) (hr : r ∈ l) : 1<r ∧ r.Coprime 10 := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hr
  cases h.split.2 with
  | link ht _ _ hp _ => exact ⟨ht,hp⟩

end ZeroSpacing.Word

