import Reflections

namespace OMA.S_oeis_a197988

lemma reversing_square_at {A : Type*} [Finite A] (p : Equiv.Perm A) (f : A → A)
    (h : ∀ a, f (p a)=p.symm (f a)) {a : A} (ha : p.SameCycle a (f a)) :
    f (f a)=a := by
  obtain ⟨j,hj⟩ := ha.exists_nat_pow_eq
  rw [← hj,map_perm_pow p p.symm f h]
  rw [← hj]
  change (p⁻¹^j) ((p^j) a)=a
  rw [← Equiv.Perm.mul_apply,inv_pow,inv_mul_cancel]
  rfl

lemma rim_reverse_square {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) (d : Fin M.size) : f.equiv (f.equiv d)=d := by
  have hr := reversing_square_at (face M) (fun a => M.flip (f.equiv a))
    (f.conjugates_face hM) f.root_cycle.symm
  have hroot : f.equiv (f.equiv M.root)=M.root := by
    simpa only [f.flip_eq,(hM.1 _).1] using hr
  have ht (a) : f.equiv (M.turn.symm a)=M.turn (f.equiv a) := by
    have hh := f.turn_eq (M.turn.symm a)
    rw [M.turn.apply_symm_apply] at hh
    simpa only [M.turn.apply_symm_apply] using (congrArg M.turn hh).symm
  have he := connected_maps_equal hM.2.2.2.1
    (fun a => f.equiv (f.equiv a)) (fun a => a)
    (fun a => by rw [f.turn_eq,ht]) (fun _ => rfl)
    (fun a => by rw [f.flip_eq,f.flip_eq]) (fun _ => rfl)
    M.root hroot
  exact congrFun he d

lemma exists_degree_three {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) : ∃ d : Fin M.size, degree M d=3 := by
  have hb : 3 ∈ boundary n := by
    cases n with
    | zero => omega
    | succ k => simp [boundary,side,List.replicate_succ]
  obtain ⟨d,_,hd⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.2
  have hh : 3 ∈ boundaryWord M d := by
    rcases hd with hd | hd
    · rw [hd]; exact hb
    · rw [hd]; exact List.mem_reverse.mpr hb
  obtain ⟨j,_,hj⟩ := List.mem_map.mp hh
  exact ⟨(face M^j) d,hj⟩

lemma rim_reverse_not_direct {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M) :
    ¬ (∀ d, f.equiv (M.turn d)=M.turn (f.equiv d)) := by
  intro hh
  obtain ⟨d,hd⟩ := exists_degree_three hn hM
  have hg := f.preserves_degree d
  have he := (hh d).symm.trans (f.turn_eq d)
  exact degree_three_inverse_ne (hg.symm.trans hd) he

end OMA.S_oeis_a197988
