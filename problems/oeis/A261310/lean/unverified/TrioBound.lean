import TrioHigh
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}

theorem centerOk.after (ha : centerOk S r c (u++w)) : centerOk S r (c+10*distance u) w := by
  refine ⟨fun x hx => ha.1 x (List.mem_append_right _ hx),?_⟩
  rintro a x b rfl hx
  have hh := ha.2 (u++a) x b (by simp) hx
  rwa [distance_cat,mul_add,←add_assoc] at hh

theorem Frame.recurrence (f : Frame S r) (h : Word c (x::(w++y::l)))
    (ha : centerOk S r c (x::(w++y::l))) (hx : H^2*r < x) (hy : H^2*r < y)
    (hc : ∀ a ∈ w, a ≤ H^2*r) (hw : w.length < L) : False := by
  have h₁ := ha.2 [] x _ rfl hx
  have h₂ := ha.2 (x::w) y l rfl hy
  have hu := ha.1 x (by simp)
  obtain rfl := f.large_unique hx hy hu (ha.1 y (by simp)) h₁.1 h₂.1
  simp only [distance_cons,distance_nil,mul_zero,add_zero] at h₁ h₂
  have hh := incoming h
  have hd := (incoming h.next.split.2).2.1
  have hr := Nat.dvd_sub h₂.2 h₁.2
  have hz := Nat.dvd_sub hd hh.2.1
  rw [show c+10*(x-1)+10*distance w-10-(c-10)=10*(x-1+distance w) by omega] at hz
  rw [Nat.add_sub_cancel_left] at hr
  have ho := f.top.coprime_iff_not_dvd.mpr
    (show ¬ r ∣ x by intro hv;have := hu.2.1 hv;unfold H at *;omega)
  have ht := h.first
  have hv := Nat.le_of_dvd (show 0 < 10*(x-1+distance w) by omega)
    (ho.mul_dvd_of_dvd_of_dvd hr hz)
  have hle : distance w ≤ (L-1)*x :=
    (Word.distance_size hc).trans (Nat.mul_le_mul (by omega) hx.le)
  have hl : (10*L)*x ≤ r*x :=
    Nat.mul_le_mul_right _ (le_trans (by decide : 10*L ≤ 2^153) f.big)
  unfold L at hle hl
  omega


theorem Frame.center_length (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : centerOk S r c l) : l.length < 2*L := by
  by_cases hb : ∃ x ∈ l, H^2*r < x
  · obtain ⟨u,x,w,rfl,hx,hu⟩ := first_cut hb
    have h₁ := f.capped h.split.1 (timely_part ht)
      (fun y hy => (ha.1 _ (List.mem_append_left _ hy)).1) (fun y hy => not_lt.mp (hu y hy))
    obtain ⟨t',ht'⟩ := timely_after ht
    have hh := h.split.2
    have hv := ha.after
    have ht'' := Word.clock_next ht'
    have hm : letters S r w := fun y hy => (hv.1 y (List.mem_cons_of_mem _ hy)).1
    have hu' : ∀ a ∈ w, a ≤ H^2*r := by
      by_contra! he
      obtain ⟨a,y,b,rfl,hy,hw⟩ := first_cut he
      have hc : ∀ z ∈ a, z ≤ H^2*r := fun z hz => not_lt.mp (hw z hz)
      exact f.recurrence hh hv hx hy hc (f.capped hh.next.split.1 (timely_part ht'')
        (fun z hz => hm z (List.mem_append_left _ hz)) hc)
    have h₂ := f.capped hh.next ht'' hm hu'
    rw [List.length_append,List.length_cons]
    omega
  · push Not at hb
    have := f.capped h ht (fun x hx => (ha.1 x hx).1) hb
    omega

theorem Frame.within_length (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : ∀ x ∈ l, within S r x) : l.length < 3*L := by
  cases l with
  | nil => decide
  | cons y l =>
    by_cases hl : l = []
    · rw [hl,List.length_singleton];decide
    obtain ⟨u,z,rfl⟩ := unsnoc hl
    have hh := f.center_length h.next.split.1 (timely_part (Word.clock_next ht)) (f.center h ha)
    simp only [List.length_cons,List.length_append,List.length_nil]
    unfold L at *
    omega

theorem Frame.within_runs {b n : ℕ} (f : Frame S r) (h : Cycle b n) :
    shortRuns b n (within S r) (3*L) := by
  intro u t hu hut ht hf
  obtain ⟨l,hl,he⟩ := h.record hu hut ht
  have hh := f.within_length (h.record_word hl hu ht) (h.passes_timing hl hu ht (one_dvd _))
    (by
      intro x hx
      obtain ⟨i,hi,hit,hg,rfl⟩ := hl.mem hx
      exact hf _ hi hit hg)
  omega

end ZeroSpacing.Trio
