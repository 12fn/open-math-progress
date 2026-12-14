import CornerJunctions
import CornerGeometry
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem face_apply_pow (M : MapData) (d : Fin M.size) (i : ℕ) :
    face M ((face M^i) d)=(face M^(i+1)) d := by
  rw [pow_succ' (face M) i,Equiv.Perm.mul_apply]

theorem outside_powers_injective_nat {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d∈outside M) {i j : ℕ} (hi : i<6*n+7) (hj : j<6*n+7)
    (he : (face M^i) d=(face M^j) d) : i=j := by
  have hh := (orbit_isCycleOn (face M) M.root).pow_apply_eq_pow_apply hd |>.mp he
  change i%(outside M).card=j%(outside M).card at hh
  rwa [outside_card_boundary h,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hh

theorem corner_outer_retained {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d∈outside M) {i : ℕ} (hi : 3 ≤ i) (hiL : i<6*n+7) :
    (face M^i) d∉cornerDeleted M d := by
  intro hh
  simp only [cornerDeleted,Finset.mem_toList,Finset.mem_union] at hh
  rcases hh with hh | hh
  · simp only [cornerBoundaryEdges,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with hh | hh | hh
    · have he := outside_powers_injective_nat h hd hiL (show 0<6*n+7 by omega) hh
      omega
    · have he := outside_powers_injective_nat h hd hiL (show 1<6*n+7 by omega) hh
      omega
    · have he := outside_powers_injective_nat h hd hiL (show 2<6*n+7 by omega) hh
      omega
  · obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hh
    exact outside_flip_not_outside h (corner_edges_outside hd he)
      (heq ▸ mem_orbit.mpr (mem_orbit.mp hd).pow_right)

theorem deleteCornerMap_root_embed {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d∈outside M) :
    trimDart M (cornerDeleted M d) (deleteCornerMap h hd).root=(face M^3) d := by
  simp only [deleteCornerMap,trimMap,trimDart,Equiv.symm_apply_apply]

theorem deleteCornerMap_outer_walk {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d∈outside M) : ∀ i : ℕ, i≤6*n+3 →
    trimDart M (cornerDeleted M d) ((face (deleteCornerMap h hd)^i) (deleteCornerMap h hd).root)=
      (face M^(i+3)) d := by
  intro i
  induction i with
  | zero => intro hi; exact deleteCornerMap_root_embed h hd
  | succ i ih =>
    intro hi
    have hp := ih (by omega)
    rw [pow_succ',Equiv.Perm.mul_apply]
    have hkeep : face M (trimDart M (cornerDeleted M d)
        ((face (deleteCornerMap h hd)^i) (deleteCornerMap h hd).root))∉cornerDeleted M d := by
      rw [hp]
      have heq : face M ((face M^(i+3)) d)=(face M^(i+4)) d := by rw [face_apply_pow,show i+3+1=i+4 by omega]
      rw [heq]
      exact corner_outer_retained h hd (by omega) (by omega)
    change trimDart M (cornerDeleted M d)
      (face (trimMap M (cornerDeleted M d) (corner_deleted_flip (fun e => (h.1 e).1) d) ⟨(face M^3) d,corner_deleted_root_retained h hd⟩) ((face (deleteCornerMap h hd)^i) (deleteCornerMap h hd).root))= _
    rw [trimDart_face_of_retained M (cornerDeleted M d) (corner_deleted_flip (fun e => (h.1 e).1) d) ⟨(face M^3) d,corner_deleted_root_retained h hd⟩ _ hkeep,hp]
    rw [face_apply_pow,show i+3+1=i+1+3 by omega]

theorem deleteCornerMap_pentagonal_walk {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (h0 : degree M d=3) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) (h3 : degree M ((face M^3) d)=3)
    (h5 : (orbit (face M) (M.turn d)).card=5) :
    trimDart M (cornerDeleted M d) ((face (deleteCornerMap h hd)^(6*n+4)) (deleteCornerMap h hd).root)=M.turn d ∧
    trimDart M (cornerDeleted M d) ((face (deleteCornerMap h hd)^(6*n+5)) (deleteCornerMap h hd).root)=M.flip (M.turn ((face M^3) d)) ∧
    (face (deleteCornerMap h hd)^(6*n+6)) (deleteCornerMap h hd).root=(deleteCornerMap h hd).root ∧
    (∀ j : ℕ, 0<j → j<6*n+6 →
      (face (deleteCornerMap h hd)^j) (deleteCornerMap h hd).root≠(deleteCornerMap h hd).root) := by
  let N := deleteCornerMap h hd
  let embed := trimDart M (cornerDeleted M d)
  let s := M.turn d
  let a := M.flip (M.turn ((face M^3) d))
  have hs : face M s=a := by
    rcases corner_face_shape h hd h1 h2 h3 with hc | hc
    · exact hc.2
    · omega
  have has : a∉cornerDeleted M d :=
    (corner_spokes_retained h hn hd (mem_orbit.mpr (mem_orbit.mp hd).pow_right) h3).2
  have hwalk : ∀ i, i≤6*n+3 → embed ((face N^i) N.root)=(face M^(i+3)) d :=
    deleteCornerMap_outer_walk h hd
  have hroot : embed N.root=(face M^3) d := deleteCornerMap_root_embed h hd
  have hlast : face M (embed ((face N^(6*n+3)) N.root))=d := by
    rw [hwalk _ (by omega)]
    have heq : face M ((face M^(6*n+3+3)) d)=(face M^(6*n+7)) d := by
      rw [face_apply_pow,show 6*n+3+3+1=6*n+7 by omega]
    rw [heq,← outside_card_boundary h]
    exact (orbit_isCycleOn (face M) M.root).pow_card_apply hd
  have hS : embed ((face N^(6*n+4)) N.root)=s := by
    rw [show 6*n+4=(6*n+3)+1 by omega,pow_succ',Equiv.Perm.mul_apply]
    exact deleteCornerMap_first_junction h hn hd h0 _ hlast
  have hA : embed ((face N^(6*n+5)) N.root)=a := by
    rw [show 6*n+5=(6*n+4)+1 by omega,pow_succ',Equiv.Perm.mul_apply]
    have hkeep : face M (embed ((face N^(6*n+4)) N.root))∉cornerDeleted M d := by rw [hS,hs]; exact has
    change trimDart M (cornerDeleted M d) (face (trimMap M (cornerDeleted M d) (corner_deleted_flip (fun e => (h.1 e).1) d) ⟨(face M^3) d,corner_deleted_root_retained h hd⟩) _)=a
    rw [trimDart_face_of_retained M (cornerDeleted M d) (corner_deleted_flip (fun e => (h.1 e).1) d) ⟨(face M^3) d,corner_deleted_root_retained h hd⟩ _ hkeep]
    change face M (embed ((face N^(6*n+4)) N.root))=a
    rw [hS,hs]
  refine ⟨hS,hA,?_,?_⟩
  · apply trimDart_injective M (cornerDeleted M d)
    rw [show 6*n+6=(6*n+5)+1 by omega,pow_succ',Equiv.Perm.mul_apply]
    exact (deleteCornerMap_second_junction h hd h3 _ hA).trans hroot.symm
  · intro j hj hjL hh
    have he := congrArg embed hh
    rw [hroot] at he
    by_cases hj0 : j≤6*n+3
    · rw [hwalk j hj0] at he
      have hh' := outside_powers_injective_nat h hd (by omega) (show 3<6*n+7 by omega) he
      omega
    · have horoot : (face M^3) d∈outside M := mem_orbit.mpr (mem_orbit.mp hd).pow_right
      have hcases : j=6*n+4 ∨ j=6*n+5 := by omega
      rcases hcases with rfl | rfl
      · rw [hS] at he
        have hso : s∈outside M := by rw [he]; exact horoot
        exact turn_outside_not_outside h hd hso
      · rw [hA] at he
        have hao : a∈outside M := by rw [he]; exact horoot
        exact patch_spoke_ends_interior h hn
          (mem_orbit.mpr (mem_orbit.mp hd).pow_right) h3 a hao (Equiv.Perm.SameCycle.refl _ _)

theorem deleteCornerMap_pentagonal_period {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (h0 : degree M d=3) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) (h3 : degree M ((face M^3) d)=3)
    (h5 : (orbit (face M) (M.turn d)).card=5) :
    (face (deleteCornerMap h hd)^(6*n+6)) (deleteCornerMap h hd).root=(deleteCornerMap h hd).root ∧
    (∀ j : ℕ, 0<j → j<6*n+6 →
      (face (deleteCornerMap h hd)^j) (deleteCornerMap h hd).root≠(deleteCornerMap h hd).root) :=
  (deleteCornerMap_pentagonal_walk h hn hd h0 h1 h2 h3 h5).2.2

theorem deleteCornerMap_pentagonal_outside_card {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (h0 : degree M d=3) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) (h3 : degree M ((face M^3) d)=3)
    (h5 : (orbit (face M) (M.turn d)).card=5) :
    (outside (deleteCornerMap h hd)).card=6*n+6 := by
  let N := deleteCornerMap h hd
  obtain ⟨hp,hnp⟩ := deleteCornerMap_pentagonal_period h hn hd h0 h1 h2 h3 h5
  have hpos : 0<(outside N).card := Finset.card_pos.mpr ⟨N.root,self_mem_orbit _ _⟩
  have hdiv := (orbit_isCycleOn (face N) N.root).pow_apply_eq (self_mem_orbit _ _) |>.mp hp
  change (outside N).card∣6*n+6 at hdiv
  have hle : (outside N).card≤6*n+6 := Nat.le_of_dvd (by omega) hdiv
  by_contra hh
  change (outside N).card≠6*n+6 at hh
  exact hnp (outside N).card hpos (by omega) (pow_orbit_card (face N) N.root)

end OMA.A198014Work
