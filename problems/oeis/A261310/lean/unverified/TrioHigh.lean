import TrioMark
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}

def within (S : Finset ℕ) (r x : ℕ) : Prop :=
  usesPrimes (insert r S) x ∧ (r ∣ x → x ≤ H^2*r) ∧ low S (H*r) x

theorem Frame.high_near (f : Frame S r) (hx : 1 < x) (hy : 1 < y)
    (hu : within S r x) (hv : within S r y) (hh : H^2*r < x)
    (hc : Nat.Coprime x y) : r ∣ y := by
  have hn : ¬r ∣ x := by intro hd;have := hu.2.1 hd;unfold H at *;omega
  by_contra hny
  obtain ⟨p,hp,i,he⟩ := f.pure hx hy (no_r hu.1 hn) (no_r hv.1 hny) hc
  have hh' : i ≤ Nat.log p (H*r) := by
    by_contra! hd
    exact hu.2.2 _ (mem_image_of_mem _ hp) (by rw [he];exact pow_dvd_pow _ hd)
  have ht : 0 < H*r := Nat.mul_pos (by decide) f.top.pos
  have hv' : x ≤ H*r := by
    rw [he]
    exact (Nat.pow_le_pow_right (f.good _ hp).1.pos hh').trans (Nat.pow_log_le_self _ ht.ne')
  unfold H at *
  omega

theorem Frame.large_aux (f : Frame S r) (hx : H^2*r < x)
    (hu : within S r x) (hd : r ∣ x-2) :
    ∃ i, 0 < i ∧ i < r ∧ periodMass S (fun _ => H*r) = x*i ∧
      2*i ≡ periodMass S (fun _ => H*r) [MOD r] := by
  have ht := f.big
  have hn : ¬r ∣ x := by intro hv;have := hu.2.1 hv;unfold H at *;omega
  have hh : 2 < x := by unfold H at hx;omega
  obtain ⟨i,he⟩ := f.limited_dvd (by omega) (no_r hu.1 hn) hu.2.2
  obtain ⟨h1,h2⟩ := f.mass_info (show 0 < H*r by unfold H;omega)
  change periodMass S (fun _ => H*r) = x*i at he
  rw [he] at h1 h2 ⊢
  refine ⟨i,Nat.pos_of_mul_pos_left h1,?_,rfl,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=x)
    apply h2.trans_lt
    rw [mul_pow,sq r,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hx f.top.pos
  exact Nat.ModEq.mul_right i ((Nat.modEq_iff_dvd' hh.le).mpr hd)


theorem Frame.large_unique (f : Frame S r) (hx : H^2*r < x) (hy : H^2*r < y)
    (hu : within S r x) (hv : within S r y) (hd : r ∣ x-2) (he : r ∣ y-2) : x = y := by
  obtain ⟨i,hi,hi',h₁,h₁'⟩ := f.large_aux hx hu hd
  obtain ⟨j,_,hj',h₂,h₂'⟩ := f.large_aux hy hv he
  have ht := f.big
  have hp := f.top.coprime_iff_not_dvd.mpr
    (show ¬r ∣ 2 by intro h;have := Nat.le_of_dvd (by decide : 0 < 2) h;omega)
  have hh := Nat.ModEq.cancel_left_of_coprime hp.gcd_eq_one (h₁'.trans h₂'.symm)
  obtain rfl := hh.eq_of_lt_of_lt hi' hj'
  exact Nat.eq_of_mul_eq_mul_right hi (h₁.symm.trans h₂)

theorem Frame.high_center (f : Frame S r) (h : Word c (y::x::z::l))
    (ha : ∀ a ∈ y::x::z::l, within S r a) (hx : H^2*r < x) :
    r ∣ x-2 ∧ r ∣ c+10*(y-1) := by
  have hu := f.high_near h.next.first h.first (ha x (by simp)) (ha y (by simp)) hx h.coprime.symm
  have hv := f.high_near h.next.first h.next.next.first (ha x (by simp))
    (ha z (by simp)) hx h.next.coprime
  exact ⟨h.congruent_two hu hv,hu.trans (incoming h).2.2.2⟩

theorem unsnoc (hu : u ≠ []) : ∃ a y, u = a ++ [y] := by
  obtain ⟨y,a,he⟩ := List.exists_cons_of_ne_nil (show u.reverse ≠ [] by simpa)
  exact ⟨a.reverse,y,by simpa using congrArg List.reverse he⟩

def centerOk (S : Finset ℕ) (r c : ℕ) (l : List ℕ) : Prop :=
  (∀ x ∈ l, within S r x) ∧ ∀ u x v, l=u++x::v → H^2*r < x →
    r ∣ x-2 ∧ r ∣ c+10*distance u

theorem Frame.center (f : Frame S r) (h : Word c (y::(l++[z])))
    (ha : ∀ a ∈ y::(l++[z]), within S r a) : centerOk S r (c+10*(y-1)) l := by
  refine ⟨fun x hx => ha x (by simp [hx]),?_⟩
  rintro u x v rfl hx
  obtain ⟨a,b,he⟩ := unsnoc (show y::u ≠ [] by simp)
  obtain ⟨d,w,hf⟩ := List.exists_cons_of_ne_nil (show v++[z] ≠ [] by simp)
  have hg : y::((u++x::v)++[z]) = a++b::x::d::w := by
    rw [←hf,show a++b::x::(v++[z]) = (a++[b])++x::(v++[z]) by simp,←he]
    simp
  rw [hg] at h ha
  have hv := f.high_center h.split.2 (fun j hj => ha j (List.mem_append_right _ hj)) hx
  have hh := congrArg distance he
  simp only [distance_cons,distance_cat,distance_nil] at hh
  exact ⟨hv.1,by rw [show c+10*(y-1)+10*distance u=c+10*distance a+10*(b-1) by omega]; exact hv.2⟩

end ZeroSpacing.Trio
